import Target
import Mathlib

-- The Hamming-code construction and coloring follow Morrison, Noel, and Scott.
-- See Saturation in the Hypercube and Bootstrap Percolation, arXiv:1408.5488, Section 2.


def flip600 {d : ℕ} (u : V600 d) (i : Fin d) : V600 d :=
  Function.update u i (!u i)

theorem flip600_ne {d : ℕ} (u : V600 d) (i : Fin d) : flip600 u i ≠ u := by
  intro h
  have hi := congrFun h i
  cases hv : u i <;> simp [flip600, hv] at hi

theorem cube600_adj_iff_flip {d : ℕ} (u v : V600 d) :
    (Finset.univ.filter fun i => u i ≠ v i).card = 1 ↔
      ∃ i : Fin d, v = flip600 u i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      have hd : u i ≠ v i := by
        have hm : i ∈ (Finset.univ.filter fun j => u j ≠ v j) := by rw [hi]; simp
        exact (Finset.mem_filter.mp hm).2
      cases hu : u i <;> cases hv : v i <;> simp_all [flip600]
    · have he : u j = v j := by
        by_contra hn
        have hm : j ∈ (Finset.univ.filter fun i => u i ≠ v i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        rw [hi, Finset.mem_singleton] at hm
        exact hj hm
      simp [flip600, Function.update_of_ne hj, he]
  · rintro ⟨i,rfl⟩
    have he : (Finset.univ.filter fun j => u j ≠ flip600 u i j) = {i} := by
      ext j
      by_cases hj : j = i
      · subst j
        cases hu : u i <;> simp [flip600, hu]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hj]
        rw [flip600, Function.update_of_ne hj]
        simp
    simp [he]

theorem cube600_incident_flip {d : ℕ} {u : V600 d} {e : Finset (V600 d)}
    (he : e ∈ cube600 d) (hu : u ∈ e) :
    ∃ i : Fin d, e = {u, flip600 u i} := by
  obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp he
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hd := (Finset.mem_filter.mp hy).2
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hu :
    u = x ∨ u = y) with hux | huy
  · subst u
    obtain ⟨i, rfl⟩ := (cube600_adj_iff_flip x y).mp hd
    exact ⟨i, rfl⟩
  · subst u
    have heq : (Finset.univ.filter fun i => y i ≠ x i).card = 1 := by
      simpa only [ne_comm] using hd
    obtain ⟨i, rfl⟩ := (cube600_adj_iff_flip y x).mp heq
    exact ⟨i, by rw [Finset.pair_comm]⟩

theorem cube600_incident_card_le {d : ℕ} (u : V600 d) :
    ((cube600 d).filter fun e => u ∈ e).card ≤ d := by
  have hs : (cube600 d).filter (fun e => u ∈ e) ⊆
      (Finset.univ : Finset (Fin d)).image (fun i => {u, flip600 u i}) := by
    intro e he
    obtain ⟨he,hu⟩ := Finset.mem_filter.mp he
    obtain ⟨i, rfl⟩ := cube600_incident_flip he hu
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))


theorem cube600_edges_le_block_card {d : ℕ} (u : V600 d)
    (block : Finset (Fin d)) (isMarked : V600 d → Prop)
    [DecidablePred isMarked]
    (hu : isMarked u)
    (hdepends : ∀ v, (∀ j ∈ block, v j = u j) → isMarked v) :
    ((cube600 d).filter (fun e => u ∈ e ∧ ∃ v ∈ e, ¬isMarked v)).card ≤ block.card := by
  have hsub :
      (cube600 d).filter (fun e => u ∈ e ∧ ∃ v ∈ e, ¬isMarked v) ⊆
        block.image fun j => {u, flip600 u j} := by
    intro e he
    obtain ⟨he, huin, v, hvin, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨i, rfl⟩ := cube600_incident_flip he huin
    have hvflip : v = flip600 u i := by
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hvin :
        v = u ∨ v = flip600 u i) with h | h
      · exact False.elim (hv (h ▸ hu))
      · exact h
    subst v
    have hib : i ∈ block := by
      by_contra hnot
      apply hv (hdepends (flip600 u i) ?_)
      intro j hj
      have hji : j ≠ i := fun heq => hnot (by simpa only [heq] using hj)
      rw [flip600, Function.update_of_ne hji]
    exact Finset.mem_image_of_mem _ hib
  exact (Finset.card_le_card hsub).trans Finset.card_image_le


theorem flip600_same_coord {d : ℕ} (u : V600 d) (i : Fin d) :
    flip600 u i i = !u i := by simp [flip600]

theorem flip600_other_coord {d : ℕ} (u : V600 d) {i j : Fin d} (h : j ≠ i) :
    flip600 u i j = u j := Function.update_of_ne h _ _

theorem flip600_twice {d : ℕ} (u : V600 d) (i : Fin d) :
    flip600 (flip600 u i) i = u := by
  ext j
  by_cases hj : j = i
  · subst j
    simp only [flip600_same_coord, Bool.not_not]
  · rw [flip600_other_coord _ hj, flip600_other_coord _ hj]

theorem cube600_opposite_directions {d : ℕ} (u : V600 d) {i j k l : Fin d}
    (hij : i ≠ j)
    (hsquare : flip600 (flip600 u i) k = flip600 (flip600 u j) l)
    (hne : flip600 (flip600 u i) k ≠ u) :
    k = j ∧ l = i := by
  have opposite {a b c e : Fin d} (hab : a ≠ b)
      (heq : flip600 (flip600 u a) c = flip600 (flip600 u b) e)
      (hn : flip600 (flip600 u a) c ≠ u) : e = a := by
    have hac : a ≠ c := by
      intro he
      subst c
      exact hn (flip600_twice u a)
    by_contra hea
    have hx := congrFun heq a
    rw [flip600_other_coord _ hac, flip600_same_coord,
      flip600_other_coord _ (Ne.symm hea), flip600_other_coord _ hab] at hx
    cases hu : u a <;> simp [hu] at hx
  exact ⟨opposite hij.symm hsquare.symm (hsquare ▸ hne), opposite hij hsquare hne⟩


theorem cube600_incidence_sum_le {d : ℕ}
    (edges : G600 d) (hedges : edges ⊆ cube600 d) (marked : Finset (V600 d)) :
    ∑ e ∈ edges, (e ∩ marked).card ≤ d * marked.card := by
  classical
  have hswap :
      (∑ e ∈ edges, (e ∩ marked).card) =
        ∑ u ∈ marked, (edges.filter fun e => u ∈ e).card := by
    calc
      _ = ∑ e ∈ edges, ∑ u ∈ marked, if u ∈ e then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_filter]
        rw [Finset.card_eq_sum_ones]
        rw [show marked.filter (fun u => u ∈ e) = e ∩ marked from by ext u; simp [and_comm]]
      _ = ∑ u ∈ marked, ∑ e ∈ edges, if u ∈ e then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  rw [hswap, mul_comm]
  calc
    _ ≤ ∑ _u ∈ marked, d := by
      apply Finset.sum_le_sum
      intro u _
      apply le_trans _ (cube600_incident_card_le u)
      exact Finset.card_le_card (Finset.filter_subset_filter _ hedges)
    _ = _ := by simp


theorem flip600_direction_injective {d : ℕ} (u : V600 d) :
    Function.Injective (flip600 u) := by
  intro i j he
  by_contra hij
  have h := congrFun he i
  rw [flip600_same_coord, flip600_other_coord _ hij] at h
  cases hu : u i <;> simp [hu] at h

theorem flip600_commute {d : ℕ} (u : V600 d) (i j : Fin d) :
    flip600 (flip600 u i) j = flip600 (flip600 u j) i := by
  by_cases hij : i = j
  · subst j
    rfl
  · ext k
    by_cases hki : k = i
    · subst k
      rw [flip600_other_coord _ hij, flip600_same_coord, flip600_same_coord,
        flip600_other_coord _ hij]
    · by_cases hkj : k = j
      · subst k
        rw [flip600_same_coord, flip600_other_coord _ hki,
          flip600_other_coord _ hki, flip600_same_coord]
      · rw [flip600_other_coord _ hkj, flip600_other_coord _ hki,
          flip600_other_coord _ hki, flip600_other_coord _ hkj]

theorem cube600_edge_directions_constant_on_neighbors {m d : ℕ}
    (f : V600 m → V600 d) (hf : Function.Injective f)
    (dir : V600 m → Fin m → Fin d)
    (hdir : ∀ u i, f (flip600 u i) = flip600 (f u) (dir u i))
    (u : V600 m) (i j : Fin m) :
    dir (flip600 u j) i = dir u i := by
  by_cases hij : i = j
  · subst j
    have he := hdir (flip600 u i) i
    rw [flip600_twice, hdir u i] at he
    exact (flip600_direction_injective (flip600 (f u) (dir u i)))
      (he.symm.trans (flip600_twice (f u) (dir u i)).symm)
  · have htarget : dir u i ≠ dir u j := by
      intro he
      apply hij
      apply flip600_direction_injective u
      exact hf (by rw [hdir, hdir, he])
    have hsq := congrArg f (flip600_commute u i j)
    rw [hdir, hdir, hdir, hdir] at hsq
    have hne : flip600 (flip600 (f u) (dir u i)) (dir (flip600 u i) j) ≠ f u := by
      rw [← hdir u i, ← hdir (flip600 u i) j]
      intro heq
      have hu := congrFun (hf heq) i
      rw [flip600_other_coord _ hij, flip600_same_coord] at hu
      cases hv : u i <;> simp [hv] at hu
    exact (cube600_opposite_directions (f u) htarget hsq hne).2


theorem cube600_induction_by_flips {m : ℕ} (P : V600 m → Prop)
    (hzero : P (fun _ => false))
    (hflip : ∀ u i, P u → P (flip600 u i)) :
    ∀ u, P u := by
  classical
  have hset (s : Finset (Fin m)) : P (fun i => decide (i ∈ s)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert i s hi ih =>
      have he : (fun j => decide (j ∈ insert i s)) = flip600 (fun j => decide (j ∈ s)) i := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [flip600_same_coord,hi]
        · simp [flip600_other_coord _ hj, Finset.mem_insert, hj]
      rw [he]
      exact hflip _ _ ih
  intro u
  have he : (fun i => decide (i ∈ Finset.univ.filter fun j => u j = true)) = u := by
    funext i
    cases hu : u i <;> simp [hu]
  rw [← he]
  exact hset _

theorem cube600_copy_has_fixed_directions {m d : ℕ}
    (f : V600 m → V600 d) (hf : Function.Injective f)
    (hcopy : copy600 f ⊆ cube600 d) :
    ∃ g : Fin m ↪ Fin d, ∀ u i, f (flip600 u i) = flip600 (f u) (g i) := by
  classical
  have hdir_exists (u : V600 m) (i : Fin m) :
      ∃ j : Fin d, f (flip600 u i) = flip600 (f u) j := by
    let v := flip600 u i
    have hsource : {u,v} ∈ cube600 m := by
      apply Finset.mem_biUnion.mpr
      refine ⟨u,Finset.mem_univ _,Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(cube600_adj_iff_flip u v).mpr ⟨i,rfl⟩⟩,rfl⟩⟩
    have htarget : {f u,f v} ∈ cube600 d := by
      apply hcopy
      exact Finset.mem_image.mpr ⟨{u,v},hsource,by simp⟩
    obtain ⟨j,hj⟩ := cube600_incident_flip htarget (u := f u) (by simp)
    have hmem : f v ∈ ({f u, flip600 (f u) j} : Finset (V600 d)) := by rw [← hj]; simp
    refine ⟨j, ?_⟩
    exact (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem :
      f v = f u ∨ f v = flip600 (f u) j).resolve_left (fun he => flip600_ne u i (hf he))
  choose dir hdir using hdir_exists
  let z : V600 m := fun _ => false
  have hinj : Function.Injective (dir z) := by
    intro i j h
    apply flip600_direction_injective z
    exact hf (by rw [hdir, hdir, h])
  refine ⟨⟨dir z,hinj⟩, ?_⟩
  have heq : ∀ u, ∀ i, dir u i = dir z i := by
    apply cube600_induction_by_flips (P := fun u => ∀ i, dir u i = dir z i)
    · intro i
      rfl
    · intro u j hu i
      exact (cube600_edge_directions_constant_on_neighbors f hf dir hdir u i j).trans (hu i)
  intro u i
  change f (flip600 u i) = flip600 (f u) (dir z i)
  simpa only [heq u i] using hdir u i


theorem cube600_fixed_directions_range {m d : ℕ}
    (f : V600 m → V600 d) (g : Fin m ↪ Fin d)
    (hdir : ∀ u i, f (flip600 u i) = flip600 (f u) (g i)) :
    Set.range f = {v | ∀ j, j ∉ Set.range g → v j = f (fun _ => false) j} := by
  let base := f (fun _ => false)
  have hval : ∀ u, ∀ j,
      (j ∉ Set.range g → f u j = base j) ∧
        ∀ i, j = g i → f u j = Bool.xor (base j) (u i) := by
    apply cube600_induction_by_flips
    · intro j
      exact ⟨fun _ => rfl, fun _ _ => by change base j = Bool.xor (base j) false; cases base j <;> rfl⟩
    · intro u i hu j
      rw [hdir]
      constructor
      · intro hj
        rw [flip600_other_coord _ (fun he => hj ⟨i,he.symm⟩)]
        exact (hu j).1 hj
      · intro k hk
        subst j
        by_cases he : k = i
        · subst k
          rw [flip600_same_coord, flip600_same_coord, (hu (g i)).2 i rfl]
          cases base (g i) <;> cases u i <;> rfl
        · rw [flip600_other_coord _ (fun hj => he (g.injective hj)),
            flip600_other_coord _ he, (hu (g k)).2 k rfl]
  ext v
  constructor
  · rintro ⟨u,rfl⟩ j hj
    exact (hval u j).1 hj
  · intro hv
    let u : V600 m := fun i => Bool.xor (base (g i)) (v (g i))
    refine ⟨u,funext fun j => ?_⟩
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hj
      rw [(hval u (g i)).2 i rfl]
      change Bool.xor (base (g i)) (Bool.xor (base (g i)) (v (g i))) = _
      cases base (g i) <;> cases v (g i) <;> rfl
    · exact ((hval u j).1 hj).trans (hv j hj).symm


theorem cube600_copy_eq_induced_on_range {m d : ℕ}
    (f : V600 m → V600 d) (hf : Function.Injective f)
    (hcopy : copy600 f ⊆ cube600 d) :
    ∀ e, e ∈ copy600 f ↔ e ∈ cube600 d ∧ ∀ v ∈ e, v ∈ Set.range f := by
  obtain ⟨g,hg⟩ := cube600_copy_has_fixed_directions f hf hcopy
  have hrange := cube600_fixed_directions_range f g hg
  intro e
  constructor
  · intro he
    refine ⟨hcopy he, ?_⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    intro v hv
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u,rfl⟩
  · rintro ⟨he, hr⟩
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u,hu⟩ := hr a (by simp)
    have hab := (Finset.mem_filter.mp hb).2
    obtain ⟨j,hj⟩ := (cube600_adj_iff_flip a b).mp hab
    have hgj : j ∈ Set.range g := by
      by_contra hn
      have haR := hr a (by simp)
      have hbR := hr b (by simp)
      rw [hrange] at haR hbR
      have heq := (haR j hn).trans (hbR j hn).symm
      rw [hj, flip600_same_coord] at heq
      cases a j <;> simp at heq
    obtain ⟨i,rfl⟩ := hgj
    have hsource : {u,flip600 u i} ∈ cube600 m := by
      apply Finset.mem_biUnion.mpr
      refine ⟨u,Finset.mem_univ _, Finset.mem_image.mpr
        ⟨flip600 u i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(cube600_adj_iff_flip u _).mpr ⟨i,rfl⟩⟩, rfl⟩⟩
    apply Finset.mem_image.mpr
    exact ⟨_,hsource, by simp [hg,hu,hj]⟩


open scoped BigOperators

abbrev BinarySyndrome (t : ℕ) := Fin t → ZMod 2
abbrev HammingCoordinate (t : ℕ) := {v : BinarySyndrome t // v ≠ 0}
abbrev HammingWord (t : ℕ) := HammingCoordinate t → Bool

def hammingTerm {t : ℕ} (word : HammingWord t) (i : HammingCoordinate t) :
    BinarySyndrome t := if word i then i.val else 0

def hammingSyndrome {t : ℕ} (word : HammingWord t) : BinarySyndrome t :=
  ∑ i, hammingTerm word i

def hammingFlip {t : ℕ} (word : HammingWord t) (i : HammingCoordinate t) : HammingWord t :=
  Function.update word i (!word i)

theorem binary_syndrome_add_self {t : ℕ} (v : BinarySyndrome t) : v + v = 0 := by
  funext j
  change v j + v j = 0
  calc
    v j + v j = (2 : ZMod 2) * v j := by ring
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem hammingSyndrome_flip {t : ℕ} (word : HammingWord t) (i : HammingCoordinate t) :
    hammingSyndrome (hammingFlip word i) = hammingSyndrome word + i.val := by
  classical
  have hrest :
      ∑ j ∈ Finset.univ.erase i, hammingTerm (hammingFlip word i) j =
        ∑ j ∈ Finset.univ.erase i, hammingTerm word j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hammingTerm, hammingFlip, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rfl
  have hbefore : hammingSyndrome word =
      (∑ j ∈ Finset.univ.erase i, hammingTerm word j) + hammingTerm word i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hafter : hammingSyndrome (hammingFlip word i) =
      (∑ j ∈ Finset.univ.erase i, hammingTerm word j) + hammingTerm (hammingFlip word i) i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm.trans (by rw [hrest])
  rw [hbefore, hafter]
  cases hi : word i
  · simp only [hammingTerm, hammingFlip, Function.update_self, hi, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, add_zero]
  · simp only [hammingTerm, hammingFlip, Function.update_self, hi, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, add_zero, add_assoc, binary_syndrome_add_self]

theorem hamming_code_independent {t : ℕ} (word : HammingWord t)
    (h : hammingSyndrome word = 0) (i : HammingCoordinate t) :
    hammingSyndrome (hammingFlip word i) ≠ 0 := by
  rw [hammingSyndrome_flip, h, zero_add]
  exact i.property

theorem hamming_code_unique_neighbor {t : ℕ} (word : HammingWord t)
    (h : hammingSyndrome word ≠ 0) :
    ∃! i : HammingCoordinate t, hammingSyndrome (hammingFlip word i) = 0 := by
  refine ⟨⟨hammingSyndrome word,h⟩, ?_, ?_⟩
  · simpa only [hammingSyndrome_flip] using binary_syndrome_add_self (hammingSyndrome word)
  · intro i hi
    apply Subtype.ext
    have he := hammingSyndrome_flip word i
    rw [hi] at he
    have hex := congrArg (fun v => hammingSyndrome word + v) he.symm
    simpa only [← add_assoc, binary_syndrome_add_self, zero_add, add_zero] using hex


theorem hammingFlip_twice {t : ℕ} (word : HammingWord t) (i : HammingCoordinate t) :
    hammingFlip (hammingFlip word i) i = word := by
  funext j
  by_cases he : j = i
  · subst j
    simp [hammingFlip]
  · simp [hammingFlip, Function.update_of_ne he]

noncomputable def hammingBallEquiv (t : ℕ) :
    ({w : HammingWord t // hammingSyndrome w = 0} × Option (HammingCoordinate t)) ≃ HammingWord t where
  toFun p := match p.2 with
    | none => p.1.val
    | some i => hammingFlip p.1.val i
  invFun w :=
    if h : hammingSyndrome w = 0 then (⟨w,h⟩,none)
    else
      let i : HammingCoordinate t := ⟨hammingSyndrome w,h⟩
      (⟨hammingFlip w i, by rw [hammingSyndrome_flip]; exact binary_syndrome_add_self _⟩, some i)
  left_inv := by
    rintro ⟨⟨w,hw⟩, _ | i⟩
    · simp [hw]
    · have he : hammingSyndrome (hammingFlip w i) = i.val := by
        rw [hammingSyndrome_flip,hw,zero_add]
      have hn : hammingSyndrome (hammingFlip w i) ≠ 0 := he ▸ i.property
      dsimp
      rw [dite_eq_right hn]
      have hh : (⟨hammingSyndrome (hammingFlip w i), hn⟩ : HammingCoordinate t) = i :=
        Subtype.ext he
      apply Prod.ext
      · apply Subtype.ext
        change hammingFlip (hammingFlip w i) ⟨_,hn⟩ = w
        rw [hh,hammingFlip_twice]
      · exact congrArg some hh
  right_inv := by
    intro w
    dsimp
    by_cases hw : hammingSyndrome w = 0
    · rw [dite_eq_left hw]
    · rw [dite_eq_right hw]
      exact hammingFlip_twice w _

theorem hamming_code_card_mul (t : ℕ) :
    Fintype.card {w : HammingWord t // hammingSyndrome w = 0} * 2^t =
      2^(2^t-1) := by
  have hopt : Fintype.card (Option (HammingCoordinate t)) = 2^t := by
    rw [Fintype.card_congr (Equiv.optionSubtypeNe (0 : BinarySyndrome t))]
    simp [BinarySyndrome, ZMod.card]
  have hcoord : Fintype.card (HammingCoordinate t) = 2^t - 1 := by
    rw [Fintype.card_option] at hopt
    omega
  have hcard := Fintype.card_congr (hammingBallEquiv t)
  rw [Fintype.card_prod, hopt] at hcard
  simpa [HammingWord, hcoord] using hcard


open scoped BigOperators

def signedCubeColor {d : ℕ} (u : V600 d) (i : Fin d) : ZMod 3 :=
  ∑ j, if j < i then (if u j then 1 else 0)
    else if i < j then (if u j then -1 else 0) else 0

theorem signedCubeColor_flip_self {d : ℕ} (u : V600 d) (i : Fin d) :
    signedCubeColor (flip600 u i) i = signedCubeColor u i := by
  unfold signedCubeColor
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp
  · simp [flip600_other_coord _ hj]

theorem signedCubeColor_flip_other {d : ℕ} (u : V600 d) {i j : Fin d} (h : j ≠ i) :
    signedCubeColor (flip600 u j) i ≠ signedCubeColor u i := by
  let term (w : V600 d) (k : Fin d) : ZMod 3 :=
    if k < i then (if w k then 1 else 0)
    else if i < k then (if w k then -1 else 0) else 0
  have hrest : ∑ k ∈ Finset.univ.erase j, term (flip600 u j) k =
      ∑ k ∈ Finset.univ.erase j, term u k := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [term]
    rw [flip600_other_coord _ (Finset.mem_erase.mp hk).1]
  intro he
  change (∑ k,term (flip600 u j) k) = ∑ k,term u k at he
  have hex := (Finset.sum_erase_add Finset.univ (term (flip600 u j)) (Finset.mem_univ j)).trans
    (he.trans (Finset.sum_erase_add Finset.univ (term u) (Finset.mem_univ j)).symm)
  rw [hrest] at hex
  have hk := add_left_cancel hex
  dsimp [term] at hk
  rw [flip600_same_coord] at hk
  rcases lt_or_gt_of_ne h with hj | hj
  · rw [ite_eq_left hj, ite_eq_left hj] at hk
    cases hu : u j <;> simp [hu] at hk
  · rw [ite_eq_right (not_lt_of_gt hj), ite_eq_right (not_lt_of_gt hj),
      ite_eq_left hj, ite_eq_left hj] at hk
    cases hu : u j <;> simp [hu] at hk


theorem signedCubeColor_nonsquare {d : ℕ} (u : V600 d) {i j : Fin d} (h : j ≠ i) :
    signedCubeColor u i ≠ signedCubeColor (flip600 u j) i :=
  Ne.symm (signedCubeColor_flip_other u h)

def signedColorTerm {d : ℕ} (u : V600 d) (i j : Fin d) : ZMod 3 :=
  if j < i then (if u j then 1 else 0)
  else if i < j then (if u j then -1 else 0) else 0

theorem signedCubeColor_eq_iff_active_sum {d : ℕ} (u v : V600 d)
    (i : Fin d) (active : Finset (Fin d))
    (hfixed : ∀ j, j ∉ active → u j = v j) :
    signedCubeColor u i = signedCubeColor v i ↔
      (∑ j ∈ active, signedColorTerm u i j) = ∑ j ∈ active, signedColorTerm v i j := by
  classical
  have hsplit (w : V600 d) :
      signedCubeColor w i = (∑ j ∈ active, signedColorTerm w i j) +
        ∑ j ∈ Finset.univ \ active, signedColorTerm w i j := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    rfl
  have hrest :
      (∑ j ∈ Finset.univ \ active, signedColorTerm u i j) =
        ∑ j ∈ Finset.univ \ active, signedColorTerm v i j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold signedColorTerm
    rw [hfixed j (Finset.mem_sdiff.mp hj).2]
  rw [hsplit u, hsplit v, hrest, add_left_inj]


def shortCubePath {d : ℕ} (u : V600 d) (dirs : List (Fin d)) : List (V600 d) :=
  dirs.scanl flip600 u

def shortCubeProper {d : ℕ} (u : V600 d) (dirs : List (Fin d)) : Prop :=
  (shortCubePath u dirs).dropLast.Nodup ∧ (shortCubePath u dirs).getLast? = some u

def shortCubeHasDistinctRepeatedColors {d : ℕ} (u : V600 d) (dirs : List (Fin d)) : Prop :=
  ∃ i : Fin dirs.length, ∃ j : Fin dirs.length,
    dirs[i.val] = dirs[j.val] ∧
      signedCubeColor ((shortCubePath u dirs).getD i.val u) dirs[i.val] ≠
        signedCubeColor ((shortCubePath u dirs).getD j.val u) dirs[j.val]

@[instance_reducible] def decidingShortCubeProper {d : ℕ} (u : V600 d) (dirs : List (Fin d)) :
    Decidable (shortCubeProper u dirs) := by
  unfold shortCubeProper
  infer_instance

@[instance_reducible] def decidingDistinctRepeatedColors {d : ℕ} (u : V600 d) (dirs : List (Fin d)) :
    Decidable (shortCubeHasDistinctRepeatedColors u dirs) := by
  unfold shortCubeHasDistinctRepeatedColors
  infer_instance

local instance (u : V600 d) (dirs : List (Fin d)) :
    Decidable (shortCubeProper u dirs) := decidingShortCubeProper u dirs

local instance (u : V600 d) (dirs : List (Fin d)) :
    Decidable (shortCubeHasDistinctRepeatedColors u dirs) := decidingDistinctRepeatedColors u dirs

theorem short_hexagon_has_distinct_repeated_colors :
    ∀ (u : V600 3) (a b c : Fin 3),
      shortCubeProper u [a,b,c,a,b,c] →
        shortCubeHasDistinctRepeatedColors u [a,b,c,a,b,c] := by
  decide +kernel


def restrictCubeWord {m d : ℕ} (g : Fin m ↪o Fin d) (u : V600 d) : V600 m :=
  fun i => u (g i)

theorem restrictCubeWord_flip {m d : ℕ} (g : Fin m ↪o Fin d)
    (u : V600 d) (i : Fin m) :
    restrictCubeWord g (flip600 u (g i)) = flip600 (restrictCubeWord g u) i := by
  funext j
  change flip600 u (g i) (g j) = flip600 (restrictCubeWord g u) i j
  by_cases hj : j = i
  · subst j
    rw [flip600_same_coord, flip600_same_coord]
    rfl
  · rw [flip600_other_coord _ (fun h => hj (g.injective h)),
      flip600_other_coord _ hj]
    rfl

theorem signedCubeColor_compare_restrict {m d : ℕ} (g : Fin m ↪o Fin d)
    (u v : V600 d) (i : Fin m)
    (hfixed : ∀ j, j ∉ Set.range g → u j = v j) :
    signedCubeColor u (g i) = signedCubeColor v (g i) ↔
      signedCubeColor (restrictCubeWord g u) i = signedCubeColor (restrictCubeWord g v) i := by
  classical
  let active : Finset (Fin d) := Finset.univ.image g
  have hm (j : Fin d) (hj : j ∉ active) : j ∉ Set.range g := by
    rintro ⟨k,rfl⟩
    exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  rw [signedCubeColor_eq_iff_active_sum u v (g i) active (fun j hj => hfixed j (hm j hj))]
  have hsum (w : V600 d) :
      (∑ j ∈ active, signedColorTerm w (g i) j) = signedCubeColor (restrictCubeWord g w) i := by
    dsimp [active]
    rw [Finset.sum_image (fun _ _ _ _ h => g.injective h)]
    apply Finset.sum_congr rfl
    intro j _
    simp [signedColorTerm, restrictCubeWord]; rfl
  rw [hsum u, hsum v]


theorem restrict_shortCubePath {m d : ℕ} (g : Fin m ↪o Fin d)
    (u : V600 d) (dirs : List (Fin m)) :
    (shortCubePath u (dirs.map g)).map (restrictCubeWord g) =
      shortCubePath (restrictCubeWord g u) dirs := by
  induction dirs generalizing u with
  | nil => rfl
  | cons i dirs ih =>
    simp only [shortCubePath, List.map_cons, List.scanl_cons]
    change restrictCubeWord g u :: (shortCubePath (flip600 u (g i)) (dirs.map g)).map (restrictCubeWord g) = _
    rw [ih, restrictCubeWord_flip]
    rfl

theorem shortCubePath_constant_outside {m d : ℕ} (g : Fin m ↪o Fin d)
    (u : V600 d) (dirs : List (Fin m)) {w : V600 d}
    (hw : w ∈ shortCubePath u (dirs.map g)) {j : Fin d} (hj : j ∉ Set.range g) :
    w j = u j := by
  induction dirs generalizing u with
  | nil =>
    have he : w = u := by simpa [shortCubePath] using hw
    rw [he]
  | cons i dirs ih =>
    simp only [shortCubePath, List.map_cons, List.scanl_cons, List.mem_cons] at hw
    rcases hw with rfl | h
    · rfl
    · exact (ih _ h).trans (flip600_other_coord _ (fun he => hj ⟨i,he.symm⟩))


theorem repeated_colors_lift_from_restriction {m d : ℕ} (g : Fin m ↪o Fin d)
    (u : V600 d) (dirs : List (Fin m))
    (h : shortCubeHasDistinctRepeatedColors (restrictCubeWord g u) dirs) :
    shortCubeHasDistinctRepeatedColors u (dirs.map g) := by
  obtain ⟨i,j,hij,hcolors⟩ := h
  have hi : i.val < (shortCubePath u (dirs.map g)).length := by
    simp [shortCubePath, List.length_scanl]
  have hj : j.val < (shortCubePath u (dirs.map g)).length := by
    simp [shortCubePath, List.length_scanl]
  let a := (shortCubePath u (dirs.map g)).getD i.val u
  let b := (shortCubePath u (dirs.map g)).getD j.val u
  have ha : a ∈ shortCubePath u (dirs.map g) := by
    dsimp [a]
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hb : b ∈ shortCubePath u (dirs.map g) := by
    dsimp [b]
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have hab : ∀ k, k ∉ Set.range g → a k = b k :=
    fun k hk => (shortCubePath_constant_outside g u dirs ha hk).trans
      (shortCubePath_constant_outside g u dirs hb hk).symm
  have hcol : signedCubeColor (restrictCubeWord g a) dirs[i.val] ≠
      signedCubeColor (restrictCubeWord g b) dirs[i.val] := by
    dsimp [a,b]
    rw [← List.getD_map _ _ (restrictCubeWord g), ← List.getD_map _ _ (restrictCubeWord g),
      restrict_shortCubePath]
    rwa [← hij] at hcolors
  refine ⟨⟨i.val,by simp⟩,⟨j.val,by simp⟩, ?_, ?_⟩
  · simpa only [List.getElem_map] using congrArg g hij
  · simp only [List.getElem_map]
    rw [← hij]
    exact fun he => hcol ((signedCubeColor_compare_restrict g a b dirs[i.val] hab).mp he)


theorem shortCubeProper_restrict {m d : ℕ} (g : Fin m ↪o Fin d)
    (u : V600 d) (dirs : List (Fin m))
    (h : shortCubeProper u (dirs.map g)) :
    shortCubeProper (restrictCubeWord g u) dirs := by
  unfold shortCubeProper at h ⊢
  rw [← restrict_shortCubePath]
  constructor
  · rw [← List.map_dropLast]
    apply List.Nodup.map_on _ h.1
    intro a ha b hb hab
    have ha' := List.mem_of_mem_dropLast ha
    have hb' := List.mem_of_mem_dropLast hb
    funext j
    by_cases hmem : j ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hmem
      exact congrFun hab i
    · exact (shortCubePath_constant_outside g u dirs ha' hmem).trans
        (shortCubePath_constant_outside g u dirs hb' hmem).symm
  · rw [List.getLast?_map, h.2]
    rfl

theorem ordered_embedded_hexagon_has_distinct_repeated_colors {d : ℕ}
    (g : Fin 3 ↪o Fin d) (u : V600 d) (a b c : Fin 3)
    (h : shortCubeProper u ([a,b,c,a,b,c].map g)) :
    shortCubeHasDistinctRepeatedColors u ([a,b,c,a,b,c].map g) := by
  apply repeated_colors_lift_from_restriction g
  exact short_hexagon_has_distinct_repeated_colors _ a b c
    (shortCubeProper_restrict g u _ h)


abbrev CodeBlock600 (m : ℕ) := Fin m × Bool × ZMod 3

structure CodeGeometry600 (m d : ℕ) where
  group : Fin d → Option (Fin m)
  marked : V600 d → CodeBlock600 m → Prop
  weight : V600 d → ℕ
  groupWeight : V600 d → Option (Fin m) → ℕ
  color : V600 d → Fin d → ZMod 3

open scoped Classical in
noncomputable def active600 {m d : ℕ} (data : CodeGeometry600 m d) (u : V600 d) :
    Finset (CodeBlock600 m) :=
  Finset.univ.filter (data.marked u)

def good600 {m d : ℕ} (data : CodeGeometry600 m d) (u : V600 d) : Prop :=
  Set.InjOn Prod.fst (↑(active600 data u) : Set (CodeBlock600 m))

def stepOne600 {m d : ℕ} (data : CodeGeometry600 m d) (u v : V600 d) : Prop :=
  good600 data u ∧ good600 data v ∧
    ((active600 data u).card + 1 = (active600 data v).card ∨
     (active600 data v).card + 1 = (active600 data u).card) ∧
    (active600 data u).card < m ∧ (active600 data v).card < m

def stepTwo600 {m d : ℕ} (data : CodeGeometry600 m d)
    (u : V600 d) (i : Fin d) : Prop :=
  let v := flip600 u i
  let k := data.group i
  let j := (active600 data u).card
  good600 data u ∧ good600 data v ∧
  (active600 data v).card = j ∧ 0 < j ∧ j < m ∧
  (∀ block ∈ active600 data u, some block.1 ≠ k) ∧
  ∀ block ∈ active600 data u,
    block.2.2 = data.color u i ∧
    (data.weight u + data.groupWeight u k + data.groupWeight u (some block.1) + j - 1) % 2 =
      (if block.2.1 then 1 else 0)

open scoped Classical in
noncomputable def constructed600 {m d : ℕ} (data : CodeGeometry600 m d) : G600 d :=
  (cube600 d).filter fun e =>
    ∃ u ∈ e, ∃ i : Fin d, e = {u,flip600 u i} ∧
      (stepOne600 data u (flip600 u i) ∨ stepTwo600 data u i)

theorem constructed600_subset_cube600 {m d : ℕ} (data : CodeGeometry600 m d) :
    constructed600 data ⊆ cube600 d := by
  classical
  unfold constructed600
  exact Finset.filter_subset _ _

theorem constructed600_has_no_edge_between_zero_marks {m d : ℕ}
    (data : CodeGeometry600 m d) {u v : V600 d}
    (hu : (active600 data u).card = 0) (hv : (active600 data v).card = 0) :
    {u,v} ∉ constructed600 data := by
  classical
  intro he
  unfold constructed600 at he
  obtain ⟨_, a, ha, i, hei, hstep⟩ := Finset.mem_filter.mp he
  have hb : flip600 a i ∈ ({u,v} : Finset (V600 d)) := by rw [hei]; simp
  have hcard (w : V600 d) (hw : w ∈ ({u,v} : Finset (V600 d))) :
      (active600 data w).card = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have h0 := hcard a ha
  have h1 := hcard (flip600 a i) hb
  rcases hstep with h | h
  · rcases h.2.2.1 with hh | hh <;> omega
  · have hh : 0 < (active600 data a).card := h.2.2.2.1
    omega


theorem constructed600_vertices_good_below_top {m d : ℕ}
    (data : CodeGeometry600 m d) {e : Finset (V600 d)} (he : e ∈ constructed600 data) :
    ∀ u ∈ e, good600 data u ∧ (active600 data u).card < m := by
  classical
  unfold constructed600 at he
  obtain ⟨_, a, _, i, rfl, hstep⟩ := Finset.mem_filter.mp he
  have hboth : (good600 data a ∧ (active600 data a).card < m) ∧
      (good600 data (flip600 a i) ∧ (active600 data (flip600 a i)).card < m) := by
    rcases hstep with h | h
    · exact ⟨⟨h.1,h.2.2.2.1⟩,⟨h.2.1,h.2.2.2.2⟩⟩
    · exact ⟨⟨h.1,h.2.2.2.2.1⟩,⟨h.2.1,h.2.2.1 ▸ h.2.2.2.2.1⟩⟩
  intro u hu
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hu :
    u = a ∨ u = flip600 a i) with rfl | h
  · exact hboth.1
  · rw [h]
    exact hboth.2


theorem active600_mem {m d : ℕ} (data : CodeGeometry600 m d)
    (u : V600 d) (b : CodeBlock600 m) :
    b ∈ active600 data u ↔ data.marked u b := by
  classical
  simp [active600]

theorem allowedFlip600_cannot_touch_common_mark {m d : ℕ}
    (data : CodeGeometry600 m d)
    (locality : ∀ u i b, some b.1 ≠ data.group i →
      (data.marked u b ↔ data.marked (flip600 u i) b))
    (u : V600 d) (i : Fin d) (b : CodeBlock600 m)
    (hu : data.marked u b) (hv : data.marked (flip600 u i) b)
    (ha : stepOne600 data u (flip600 u i) ∨ stepTwo600 data u i) :
    some b.1 ≠ data.group i := by
  classical
  by_contra he
  have hbu := (active600_mem data u b).mpr hu
  have hbv := (active600_mem data (flip600 u i) b).mpr hv
  rcases ha with h | h
  · have hEq : active600 data u = active600 data (flip600 u i) := by
      ext c
      by_cases hg : some c.1 ≠ data.group i
      · simpa only [active600_mem] using locality u i c hg
      · have hbc : c.1 = b.1 := Option.some.inj ((not_not.mp hg).trans he.symm)
        constructor
        · intro hcu
          have heq : c = b := h.1 hcu hbu hbc
          simp [heq,hbv]
        · intro hcv
          have heq : c = b := h.2.1 hcv hbv hbc
          simp [heq,hbu]
    have hcardEq := congrArg Finset.card hEq
    rcases h.2.2.1 with hcard | hcard <;> omega
  · exact h.2.2.2.2.2.1 b hbu he


abbrev BlockCoordinate600 (m t s : ℕ) :=
  Sum (CodeBlock600 m × HammingCoordinate t) (Fin s)

def readBlock600 {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (b : CodeBlock600 m) : HammingWord t :=
  fun j => u (layout.symm (Sum.inl (b,j)))

def layoutGroup600 {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (i : Fin d) : Option (Fin m) :=
  match layout i with
  | .inl (b,_) => some b.1
  | .inr _ => none

theorem readBlock600_flip_inside {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (b : CodeBlock600 m) (i : HammingCoordinate t) :
    readBlock600 layout (flip600 u (layout.symm (Sum.inl (b,i)))) b =
      hammingFlip (readBlock600 layout u b) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [readBlock600, flip600_same_coord, hammingFlip]
  · have hd : layout.symm (Sum.inl (b,j)) ≠ layout.symm (Sum.inl (b,i)) := by
      intro he
      exact h (congrArg Prod.snd (Sum.inl.inj (layout.symm.injective he)))
    simp [readBlock600, flip600_other_coord _ hd, hammingFlip, Function.update_of_ne h]

theorem readBlock600_flip_outside {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (i : Fin d) (b : CodeBlock600 m)
    (h : ∀ j : HammingCoordinate t, layout i ≠ Sum.inl (b,j)) :
    readBlock600 layout (flip600 u i) b = readBlock600 layout u b := by
  funext j
  apply flip600_other_coord
  intro he
  exact h j ((congrArg layout he).symm.trans (layout.apply_symm_apply _))

theorem layoutGroup600_outside_block {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (i : Fin d) (b : CodeBlock600 m) (h : some b.1 ≠ layoutGroup600 layout i) :
    ∀ j : HammingCoordinate t, layout i ≠ Sum.inl (b,j) := by
  intro j he
  exact h (by simp [layoutGroup600, he])

theorem layoutMarked600_locality {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (i : Fin d) (b : CodeBlock600 m)
    (h : some b.1 ≠ layoutGroup600 layout i) :
    hammingSyndrome (readBlock600 layout u b) = 0 ↔
      hammingSyndrome (readBlock600 layout (flip600 u i) b) = 0 := by
  rw [readBlock600_flip_outside layout u i b (layoutGroup600_outside_block layout i b h)]


theorem hammingCoordinate_card600 (t : ℕ) :
    Fintype.card (HammingCoordinate t) = 2^t - 1 := by
  have h : Fintype.card (Option (HammingCoordinate t)) = 2^t := by
    rw [Fintype.card_congr (Equiv.optionSubtypeNe (0 : BinarySyndrome t))]
    simp [BinarySyndrome, ZMod.card]
  rw [Fintype.card_option] at h
  omega

theorem blockCoordinate_card600 (m t s : ℕ) :
    Fintype.card (BlockCoordinate600 m t s) = 6*m*(2^t-1)+s := by
  simp only [BlockCoordinate600, CodeBlock600, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, ZMod.card, hammingCoordinate_card600]
  ring

noncomputable def standardLayout600 (m t s : ℕ) :
    Fin (6*m*(2^t-1)+s) ≃ BlockCoordinate600 m t s :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,blockCoordinate_card600])

def groupMaskedWord600 {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (k : Option (Fin m)) : V600 d :=
  fun j => if layoutGroup600 layout j = k then u j else false

def blockColor600 {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (i : Fin d) : ZMod 3 :=
  ∑ j, if j < i then (if groupMaskedWord600 layout u (layoutGroup600 layout i) j then 1 else 0)
    else if i < j then (if groupMaskedWord600 layout u (layoutGroup600 layout i) j then -1 else 0)
    else 0

def blockGeometry600 {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s) :
    CodeGeometry600 m d where
  group := layoutGroup600 layout
  marked := fun u b => hammingSyndrome (readBlock600 layout u b) = 0
  weight := fun u => (Finset.univ.filter fun j => u j = true).card
  groupWeight := fun u k =>
    (Finset.univ.filter fun j => groupMaskedWord600 layout u k j = true).card
  color := blockColor600 layout

theorem blockGeometry600_locality {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (i : Fin d) (b : CodeBlock600 m)
    (h : some b.1 ≠ (blockGeometry600 layout).group i) :
    (blockGeometry600 layout).marked u b ↔
      (blockGeometry600 layout).marked (flip600 u i) b :=
  layoutMarked600_locality layout u i b h


theorem blockGeometry600_flip_changes_at_most_one_block {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d) :
    ∃ b : Option (CodeBlock600 m),
      ∀ c : CodeBlock600 m, some c ≠ b →
        ((blockGeometry600 layout).marked u c ↔
          (blockGeometry600 layout).marked (flip600 u i) c) := by
  cases hi : layout i with
  | inr j =>
    refine ⟨none, fun c _ => ?_⟩
    apply blockGeometry600_locality
    simp [blockGeometry600, layoutGroup600, hi]
  | inl p =>
    refine ⟨some p.1, fun c h => ?_⟩
    have hc (j : HammingCoordinate t) : layout i ≠ Sum.inl (c,j) := by
      rw [hi]
      intro he
      have hp := congrArg Prod.fst (Sum.inl.inj he)
      exact h (congrArg some hp.symm)
    change hammingSyndrome (readBlock600 layout u c) = 0 ↔
      hammingSyndrome (readBlock600 layout (flip600 u i) c) = 0
    rw [readBlock600_flip_outside layout u i c hc]

theorem unmarked_readBlock600_flip_to_marked {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (b : CodeBlock600 m)
    (hu : ¬(blockGeometry600 layout).marked u b) :
    ∃! j : HammingCoordinate t,
      (blockGeometry600 layout).marked (flip600 u (layout.symm (Sum.inl (b,j)))) b := by
  change hammingSyndrome (readBlock600 layout u b) ≠ 0 at hu
  obtain ⟨j,hj,huniq⟩ := hamming_code_unique_neighbor (readBlock600 layout u b) hu
  refine ⟨j, ?_, ?_⟩
  · change hammingSyndrome (readBlock600 layout (flip600 u (layout.symm (Sum.inl (b,j)))) b) = 0
    rw [readBlock600_flip_inside]
    exact hj
  · intro k hk
    apply huniq
    change hammingSyndrome (readBlock600 layout (flip600 u (layout.symm (Sum.inl (b,k)))) b) = 0 at hk
    rwa [readBlock600_flip_inside] at hk


noncomputable def independentBlockWords600 {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) :
    V600 d ≃ ((CodeBlock600 m → HammingWord t) × (Fin s → Bool)) :=
  (Equiv.arrowCongr layout (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      (Equiv.curry _ _ _).prodCongr (Equiv.refl _)

theorem independentBlockWords600_read {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (b : CodeBlock600 m) :
    (independentBlockWords600 layout u).1 b = readBlock600 layout u b := rfl

noncomputable def splitBlockWord600 {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (b : CodeBlock600 m) :
    V600 d ≃
      HammingWord t × (({c : CodeBlock600 m // c ≠ b} → HammingWord t) × (Fin s → Bool)) :=
  (independentBlockWords600 layout).trans <|
    ((Equiv.funSplitAt b (HammingWord t)).prodCongr (Equiv.refl _)).trans <|
      Equiv.prodAssoc _ _ _

theorem splitBlockWord600_read {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (b : CodeBlock600 m)
    (u : V600 d) :
    (splitBlockWord600 layout b u).1 = readBlock600 layout u b := rfl

open scoped Classical in
theorem markedBlock600_card_mul {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (b : CodeBlock600 m) :
    (Finset.univ.filter (fun u : V600 d => (blockGeometry600 layout).marked u b)).card * 2^t = 2^d := by
  classical
  let rest := ({c : CodeBlock600 m // c ≠ b} → HammingWord t) × (Fin s → Bool)
  let e : V600 d ≃ HammingWord t × rest := splitBlockWord600 layout b
  let mark (u : V600 d) := (blockGeometry600 layout).marked u b
  let C := {w : HammingWord t // hammingSyndrome w = 0}
  let eMarked : {u : V600 d // mark u} ≃ C × rest :=
    (e.subtypeEquiv (q := fun p => hammingSyndrome p.1 = 0) (fun _ => Iff.rfl)).trans
      { toFun := fun p => (⟨p.val.1, p.property⟩, p.val.2)
        invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hMarked : (Finset.univ.filter mark).card =
      Fintype.card C * Fintype.card rest := by
    rw [← Fintype.card_subtype, Fintype.card_congr eMarked, Fintype.card_prod]
  have hFull : (2 : ℕ)^d = Fintype.card (HammingWord t) * Fintype.card rest := by
    simpa [V600, Fintype.card_prod] using Fintype.card_congr e
  have ht : Fintype.card (HammingWord t) = 2^(2^t-1) := by
    simp [HammingWord]
  change (Finset.univ.filter mark).card * 2^t = 2^d
  rw [hMarked, hFull, ht, ← hamming_code_card_mul t]
  change Fintype.card C * Fintype.card rest * 2^t = (Fintype.card C * 2^t) * Fintype.card rest
  ring


noncomputable def splitTwoBlockWords600 {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (b c : CodeBlock600 m) (h : c ≠ b) :
    V600 d ≃ (HammingWord t × HammingWord t) ×
      (({a : {k : CodeBlock600 m // k ≠ b} // a ≠ ⟨c,h⟩} → HammingWord t) ×
        (Fin s → Bool)) :=
  let e := (Equiv.funSplitAt (⟨c,h⟩ : {k : CodeBlock600 m // k ≠ b}) (HammingWord t))
  (splitBlockWord600 layout b).trans <|
    ((Equiv.refl _).prodCongr ((e.prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))).trans <| (Equiv.prodAssoc _ _ _).symm

open scoped Classical in
theorem markedPair600_card_mul {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (b c : CodeBlock600 m) (h : c ≠ b) :
    (Finset.univ.filter (fun u : V600 d =>
      (blockGeometry600 layout).marked u b ∧ (blockGeometry600 layout).marked u c)).card *
      (2^t)^2 = 2^d := by
  classical
  let rest := ({a : {k : CodeBlock600 m // k ≠ b} // a ≠ ⟨c,h⟩} → HammingWord t) ×
    (Fin s → Bool)
  let : Fintype rest := by
    dsimp only [rest]
    exact Fintype.ofFinite _
  let e : V600 d ≃ (HammingWord t × HammingWord t) × rest :=
    splitTwoBlockWords600 layout b c h
  let mark (u : V600 d) := (blockGeometry600 layout).marked u b ∧
    (blockGeometry600 layout).marked u c
  let C := {w : HammingWord t // hammingSyndrome w = 0}
  let markedWords := {p : HammingWord t × HammingWord t //
    hammingSyndrome p.1 = 0 ∧ hammingSyndrome p.2 = 0}
  let eMarked : {u : V600 d // mark u} ≃ markedWords × rest :=
    (e.subtypeEquiv
      (q := fun p => hammingSyndrome p.1.1 = 0 ∧ hammingSyndrome p.1.2 = 0)
      (fun _ => Iff.rfl)).trans
      { toFun := fun p => (⟨p.val.1, p.property⟩, p.val.2)
        invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hMarked : (Finset.univ.filter mark).card =
      Fintype.card C * Fintype.card C * Fintype.card rest := by
    rw [← Fintype.card_subtype, Fintype.card_congr eMarked, Fintype.card_prod]
    congr 1
    let pairEquiv : markedWords ≃ C × C :=
      { toFun := fun p => (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
        invFun := fun p => ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr pairEquiv).trans (Fintype.card_prod C C)
  have hFull : (2 : ℕ)^d = (Fintype.card (HammingWord t))^2 * Fintype.card rest := by
    simpa [V600, Fintype.card_prod, pow_two] using Fintype.card_congr e
  have ht : Fintype.card (HammingWord t) = 2^(2^t-1) := by
    simp [HammingWord]
  change (Finset.univ.filter mark).card * (2^t)^2 = 2^d
  rw [hMarked, hFull, ht, ← hamming_code_card_mul t]
  change Fintype.card C * Fintype.card C * Fintype.card rest * (2^t)^2 =
    (Fintype.card C * 2^t)^2 * Fintype.card rest
  ring


theorem codeBlock600_card (m : ℕ) : Fintype.card (CodeBlock600 m) = 6*m := by
  simp only [CodeBlock600, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
  ring

open scoped Classical in
theorem positiveMarks600_card_bound {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) :
    (Finset.univ.filter (fun u : V600 d =>
      0 < (active600 (blockGeometry600 layout) u).card)).card * 2^t ≤ 6*m*2^d := by
  classical
  let data := blockGeometry600 layout
  let fibers (b : CodeBlock600 m) := Finset.univ.filter (fun u : V600 d => data.marked u b)
  have hcover : (Finset.univ.filter (fun u : V600 d => 0 < (active600 data u).card)) ⊆
      Finset.univ.biUnion fibers := by
    intro u hu
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (active600_mem data u b).mp hb⟩⟩
  calc
    _ ≤ (∑ b : CodeBlock600 m, (fibers b).card) * 2^t :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = 6*m*2^d := by
      rw [Finset.sum_mul]
      calc
        _ = ∑ _b : CodeBlock600 m, 2^d := Finset.sum_congr rfl (fun b _ =>
          markedBlock600_card_mul layout b)
        _ = _ := by
          calc
            _ = Fintype.card (CodeBlock600 m) * 2^d := by
              simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
            _ = _ := by rw [codeBlock600_card]

open scoped Classical in
theorem multipleMarks600_card_bound {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) :
    (Finset.univ.filter (fun u : V600 d =>
      1 < (active600 (blockGeometry600 layout) u).card)).card * (2^t)^2 ≤ (6*m)^2*2^d := by
  classical
  let data := blockGeometry600 layout
  let pairs := (Finset.univ : Finset (CodeBlock600 m × CodeBlock600 m)).filter
    fun p => p.2 ≠ p.1
  let fibers (p : CodeBlock600 m × CodeBlock600 m) :=
    Finset.univ.filter (fun u : V600 d => data.marked u p.1 ∧ data.marked u p.2)
  have hcover : (Finset.univ.filter (fun u : V600 d => 1 < (active600 data u).card)) ⊆
      pairs.biUnion fibers := by
    intro u hu
    obtain ⟨b,c,hb,hc,hbc⟩ := Finset.one_lt_card_iff.mp (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨(b,c), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbc.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (active600_mem data u b).mp hb,
        (active600_mem data u c).mp hc⟩⟩
  calc
    _ ≤ (∑ p ∈ pairs, (fibers p).card) * (2^t)^2 :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = pairs.card * 2^d := by
      rw [Finset.sum_mul]
      calc
        _ = ∑ _p ∈ pairs, 2^d := Finset.sum_congr rfl (fun p hp =>
          markedPair600_card_mul layout p.1 p.2 (Finset.mem_filter.mp hp).2)
        _ = _ := by simp
    _ ≤ (6*m)^2*2^d := by
      apply Nat.mul_le_mul_right
      simpa [pairs, Fintype.card_prod, pow_two, Nat.mul_comm] using
        (Finset.card_filter_le (Finset.univ : Finset (CodeBlock600 m × CodeBlock600 m))
          (fun p => p.2 ≠ p.1))


open scoped BigOperators

theorem saturate_within_allowed {α : Type} [DecidableEq α]
    (E A F : Finset α) (C : Finset (Finset α))
    (hAE : A ⊆ E) (hFA : F ⊆ A) (hF : ∀ c ∈ C, ¬c ⊆ F)
    (hblocked : ∀ e ∈ E, e ∉ A → ∃ c ∈ C, c ⊆ insert e F) :
    ∃ G, sat600 E C G ∧ G ⊆ A := by
  classical
  let choices := A.powerset.filter fun G => F ⊆ G ∧ ∀ c ∈ C, ¬c ⊆ G
  have hchoices : choices.Nonempty := ⟨F, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hFA, Finset.Subset.refl F, hF⟩⟩
  obtain ⟨G, hG, hmax⟩ := choices.exists_max_image Finset.card hchoices
  obtain ⟨hGA, hFG, hfree⟩ := Finset.mem_filter.mp hG
  refine ⟨G, ⟨(Finset.mem_powerset.mp hGA).trans hAE, hfree, ?_⟩, Finset.mem_powerset.mp hGA⟩
  intro e he hn
  by_cases hallowed : e ∈ A
  · by_contra! havoid
    have hmem : insert e G ∈ choices := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hallowed (Finset.mem_powerset.mp hGA)),
        hFG.trans (Finset.subset_insert e G), havoid⟩
    have hle := hmax _ hmem
    rw [Finset.card_insert_of_notMem hn] at hle
    omega
  · obtain ⟨c,hc,hsub⟩ := hblocked e he hallowed
    exact ⟨c, hc, hsub.trans (Finset.insert_subset (Finset.mem_insert_self e G)
      (hFG.trans (Finset.subset_insert e G)))⟩

theorem split_incident_edge_count {α : Type} [DecidableEq α]
    (edges : Finset (Finset α)) (marked : Finset α)
    (internal frontier exceptional : Finset (Finset α))
    (hcover : edges ⊆ internal ∪ frontier ∪ exceptional)
    (hinternal : internal ⊆ edges) (hfrontier : frontier ⊆ edges)
    (hdisjoint : Disjoint internal frontier)
    (hi : ∀ e ∈ internal, 2 ≤ (e ∩ marked).card)
    (hf : ∀ e ∈ frontier, 1 ≤ (e ∩ marked).card)
    (D W : ℕ)
    (hinc : ∑ e ∈ edges, (e ∩ marked).card ≤ D)
    (hfront : frontier.card ≤ W) :
    2 * edges.card ≤ D + W + 2 * exceptional.card := by
  have hb : 2 * internal.card + frontier.card ≤ D := by
    calc
      _ = (∑ _e ∈ internal, 2) + (∑ _e ∈ frontier, 1) := by simp [Nat.mul_comm]
      _ ≤ (∑ e ∈ internal, (e ∩ marked).card) + (∑ e ∈ frontier, (e ∩ marked).card) :=
        Nat.add_le_add (Finset.sum_le_sum hi) (Finset.sum_le_sum hf)
      _ ≤ D := by
        rw [← Finset.sum_union hdisjoint]
        exact (Finset.sum_le_sum_of_subset (Finset.union_subset hinternal hfrontier)).trans hinc
  have hcard := Finset.card_le_card hcover
  have hu := Finset.card_union_le (internal ∪ frontier) exceptional
  rw [Finset.card_union_of_disjoint hdisjoint] at hu
  omega

theorem strict_upper_of_refined_count
    (h : ∀ m : ℕ, 2 ≤ m → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      ∃ F, sat600 (cube600 d) (subs600 d m) F ∧
        (F.card : ℝ) ≤ (36 * (m : ℝ)^2 + 3 * m + 1) * 2^d) :
    wishpool_target_prop := by
  intro m hm
  obtain ⟨D,hD⟩ := h m hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let δ := 36 * (m : ℝ)^2 - 3 * m - 1
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith [sq_nonneg ((m : ℝ) - 2)]
  refine ⟨δ, hδ, D, fun d hd => ?_⟩
  obtain ⟨F,hF,hbound⟩ := hD d hd
  refine ⟨F,hF,?_⟩
  convert hbound using 1
  dsimp [δ]
  ring


theorem refined_density_of_block_bounds
    (m d q vertices marked edges : ℝ)
    (hm : 0 ≤ m) (hq : 1 ≤ q) (ha0 : 0 ≤ marked)
    (hD : d ≤ 12 * m * q)
    (ha : marked ≤ (6 * m / q) * vertices)
    (hcount : edges ≤ (d + (q - 1)) * marked / 2 + vertices) :
    edges ≤ (36 * m^2 + 3 * m + 1) * vertices := by
  have hqpos : 0 < q := by linarith
  have hstep : d + (q - 1) ≤ (12 * m + 1) * q := by nlinarith
  have hprod := mul_le_mul hstep ha ha0 (by positivity : 0 ≤ (12 * m + 1) * q)
  calc
    edges ≤ ((12 * m + 1) * q) * ((6 * m / q) * vertices) / 2 + vertices := by
      linarith
    _ = (36 * m^2 + 3 * m + 1) * vertices := by
      field_simp
      ring


theorem choose_saturation_block_sizes (m d tmin : ℕ) (hm : 0 < m)
    (hd : 6*m*(2^tmin-1) ≤ d) :
    ∃ t s : ℕ, tmin ≤ t ∧ d = 6*m*(2^t-1)+s ∧ s < 6*m*2^t := by
  let P : ℕ → Prop := fun t => d < 6*m*(2^t-1)
  have he : ∃ t, P t := by
    refine ⟨d+2, ?_⟩
    have hp (n : ℕ) : n+1 ≤ 2^n := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        omega
    unfold P
    have h1 : 1 ≤ 6*m := by omega
    have h2 := Nat.mul_le_mul_right (2^(d+2)-1) h1
    simp only [one_mul] at h2
    have h3 := hp (d+2)
    omega
  let a := Nat.find he
  have ha : P a := Nat.find_spec he
  have haz : 0 < a := by
    by_contra! h
    have heq : a = 0 := by omega
    simp [P, heq] at ha
  let t := a-1
  have ht : t + 1 = a := by dsimp [t]; omega
  have htbelow : 6*m*(2^t-1) ≤ d := by
    apply le_of_not_gt
    intro hp
    exact (Nat.find_min he (show t < a by omega)) hp
  have htmin : tmin ≤ t := by
    by_contra! h
    have hpow : (2 : ℕ)^a ≤ 2^tmin := Nat.pow_le_pow_right (by decide) (by omega)
    have hs : 6*m*(2^a-1) ≤ 6*m*(2^tmin-1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hpow 1)
    exact (not_le_of_gt ha) (hs.trans hd)
  refine ⟨t,d-6*m*(2^t-1),htmin,by omega,?_⟩
  change d < 6*m*(2^a-1) at ha
  rw [← ht,pow_succ] at ha
  have hpt : 0 < (2 : ℕ)^t := by positivity
  have hidentity : 6*m*(2^t*2-1) = 6*m*(2^t-1) + 6*m*2^t := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [hidentity] at ha
  omega


open scoped Classical in
theorem refined_bound_of_mark_counts600 {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (hd : d ≤ 12*m*2^t) (hq : 12*m*(6*m)^2 ≤ 2^t)
    (edges : G600 d)
    (hedges : 2 * edges.card ≤
      (d + (2^t-1)) * (Finset.univ.filter (fun u : V600 d =>
        0 < (active600 (blockGeometry600 layout) u).card)).card +
      2 * (d * (Finset.univ.filter (fun u : V600 d =>
        1 < (active600 (blockGeometry600 layout) u).card)).card)) :
    (edges.card : ℝ) ≤ (36 * (m : ℝ)^2 + 3*m + 1) * 2^d := by
  classical
  let q : ℕ := 2^t
  let a := (Finset.univ.filter (fun u : V600 d =>
    0 < (active600 (blockGeometry600 layout) u).card)).card
  let b := (Finset.univ.filter (fun u : V600 d =>
    1 < (active600 (blockGeometry600 layout) u).card)).card
  have ha : a * q ≤ 6*m*2^d := positiveMarks600_card_bound layout
  have hb : b * q^2 ≤ (6*m)^2 * 2^d := multipleMarks600_card_bound layout
  change d ≤ 12*m*q at hd
  change 12*m*(6*m)^2 ≤ q at hq
  change 2 * edges.card ≤ (d + (q-1)) * a + 2 * (d*b) at hedges
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hdR : (d : ℝ) ≤ 12*m*q := by exact_mod_cast hd
  have haR : (a : ℝ) * q ≤ 6*m*2^d := by exact_mod_cast ha
  have hbR : (b : ℝ) * q^2 ≤ (6*m)^2 * 2^d := by exact_mod_cast hb
  have hqbound : (12 : ℝ)*m*(6*m)^2 ≤ q := by exact_mod_cast hq
  have heR : (2 : ℝ) * edges.card ≤ (d + ((q : ℝ)-1)) * a + 2 * (d*b) := by
    have h := (show (2 : ℝ) * edges.card ≤
        (d + ((q-1 : ℕ) : ℝ)) * a + 2 * (d*b) by exact_mod_cast hedges)
    simpa only [Nat.cast_sub hqpos, Nat.cast_one] using h
  have hbcount : (d : ℝ)*b ≤ 2^d := by
    have hqposR : (0 : ℝ) < q := by linarith
    apply (mul_le_mul_iff_of_pos_right hqposR).mp
    calc
      (d : ℝ)*b*q = (b*q)*d := by ring
      _ ≤ (b*q)*(12*m*q) := mul_le_mul_of_nonneg_left hdR (by positivity)
      _ = (12*m)*(b*q^2) := by ring
      _ ≤ (12*m)*((6*m)^2*2^d) := mul_le_mul_of_nonneg_left hbR (by positivity)
      _ = (12*m*(6*m)^2)*2^d := by ring
      _ ≤ q*2^d := mul_le_mul_of_nonneg_right hqbound (by positivity)
      _ = 2^d*q := by ring
  apply refined_density_of_block_bounds (m : ℝ) (d : ℝ) (q : ℝ) (2^d) (a : ℝ)
    (edges.card : ℝ) (by positivity) hqR (by positivity) hdR
  · have h : (a : ℝ) ≤ (6*m*2^d)/q :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < q)).mpr haR
    convert h using 1
    ring
  · linarith


open scoped Classical in
theorem refined_incidence600 {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (edges : G600 d)
    (hsub : edges ⊆ cube600 d)
    (hzero : ∀ e ∈ edges, ∃ u ∈ e, 0 < (active600 (blockGeometry600 layout) u).card) :
    2 * edges.card ≤ (d + (2^t-1)) *
      (Finset.univ.filter (fun u : V600 d =>
        0 < (active600 (blockGeometry600 layout) u).card)).card := by
  classical
  let data := blockGeometry600 layout
  let marked := Finset.univ.filter (fun u : V600 d => 0 < (active600 data u).card)
  let internal := edges.filter fun e => ∀ u ∈ e, u ∈ marked
  let frontier := edges.filter fun e => ∃ v ∈ e, v ∉ marked
  let incident (u : V600 d) := frontier.filter fun e => u ∈ e
  have hfrontCover : frontier ⊆ marked.biUnion incident := by
    intro e he
    obtain ⟨u,hu,hmark⟩ := hzero e (Finset.mem_filter.mp he).1
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmark⟩,
      Finset.mem_filter.mpr ⟨he,hu⟩⟩
  have hincident (u : V600 d) (hu : u ∈ marked) : (incident u).card ≤ 2^t-1 := by
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hu).2
    let block := (Finset.univ : Finset (HammingCoordinate t)).map
      ⟨fun j => layout.symm (Sum.inl (b,j)), fun i j h =>
        congrArg Prod.snd (Sum.inl.inj (layout.symm.injective h))⟩
    have hdepends (v : V600 d) (hv : ∀ j ∈ block, v j = u j) : data.marked v b := by
      have hread : readBlock600 layout v b = readBlock600 layout u b := by
        funext i
        exact hv _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      change hammingSyndrome (readBlock600 layout v b) = 0
      rw [hread]
      exact (active600_mem data u b).mp hb
    have hIncl : incident u ⊆ (cube600 d).filter (fun e =>
        u ∈ e ∧ ∃ v ∈ e, ¬data.marked v b) := by
      intro e he
      obtain ⟨he,hu⟩ := Finset.mem_filter.mp he
      obtain ⟨hes,v,hv,hv0⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨hsub hes, hu, v, hv, fun hvb => hv0 ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mpr ⟨b,(active600_mem data v b).mpr hvb⟩⟩
    have hbnd := cube600_edges_le_block_card u block (fun v => data.marked v b)
      ((active600_mem data u b).mp hb) hdepends
    exact (Finset.card_le_card hIncl).trans (hbnd.trans (by
      simp [block]))
  have hfront : frontier.card ≤ (2^t-1)*marked.card := by
    calc
      _ ≤ ∑ u ∈ marked, (incident u).card :=
        (Finset.card_le_card hfrontCover).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ marked, (2^t-1) := Finset.sum_le_sum hincident
      _ = _ := by simp [Nat.mul_comm]
  have hcover : edges ⊆ internal ∪ frontier ∪ ∅ := by
    intro e he
    by_cases h : ∀ u ∈ e, u ∈ marked
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,h⟩))
    · push Not at h
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,h⟩))
  have hdisjoint : Disjoint internal frontier := by
    apply Finset.disjoint_left.mpr
    intro e hi hf
    obtain ⟨_,v,hv,hv0⟩ := Finset.mem_filter.mp hf
    exact hv0 ((Finset.mem_filter.mp hi).2 v hv)
  have hi (e : Finset (V600 d)) (he : e ∈ internal) : 2 ≤ (e ∩ marked).card := by
    obtain ⟨he,hall⟩ := Finset.mem_filter.mp he
    rw [Finset.inter_eq_left.mpr hall]
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp (hsub he)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i,rfl⟩ := (cube600_adj_iff_flip u v).mp (Finset.mem_filter.mp hv).2
    simp [Finset.card_insert_of_notMem, Ne.symm (flip600_ne u i)]
  have hf (e : Finset (V600 d)) (he : e ∈ frontier) : 1 ≤ (e ∩ marked).card := by
    obtain ⟨u,hu,hp⟩ := hzero e (Finset.mem_filter.mp he).1
    exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hp⟩⟩⟩
  have hcount := split_incident_edge_count edges marked internal frontier ∅ hcover
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjoint hi hf
    (d*marked.card) ((2^t-1)*marked.card) (cube600_incidence_sum_le edges hsub marked) hfront
  simpa [marked, data, Nat.add_mul] using hcount


theorem saturation_upper_of_construction600
    (hfree : ∀ m d t s (layout : Fin d ≃ BlockCoordinate600 m t s), 2 ≤ m →
      ∀ c ∈ subs600 d m, ¬c ⊆ constructed600 (blockGeometry600 layout))
    (hblocked : ∀ m d t s (layout : Fin d ≃ BlockCoordinate600 m t s), 2 ≤ m →
      ∀ e ∈ cube600 d, (∀ u ∈ e, (active600 (blockGeometry600 layout) u).card = 0) →
      ∃ c ∈ subs600 d m, c ⊆ insert e (constructed600 (blockGeometry600 layout))) :
    wishpool_target_prop := by
  classical
  apply strict_upper_of_refined_count
  intro m hm
  let tmin := 12*m*(6*m)^2
  refine ⟨6*m*(2^tmin-1), fun d hd => ?_⟩
  obtain ⟨t,s,ht,hs,hslt⟩ := choose_saturation_block_sizes m d tmin (by omega) hd
  let layout : Fin d ≃ BlockCoordinate600 m t s :=
    (finCongr hs).trans (standardLayout600 m t s)
  let data := blockGeometry600 layout
  let F := constructed600 data
  let allowed := (cube600 d).filter fun e => ∃ u ∈ e, 0 < (active600 data u).card
  have hFa : F ⊆ allowed := by
    intro e he
    have hc := constructed600_subset_cube600 data he
    refine Finset.mem_filter.mpr ⟨hc, ?_⟩
    by_contra! hz
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    exact constructed600_has_no_edge_between_zero_marks data
      (by have := hz u (by simp); omega) (by have := hz v (by simp); omega) he
  obtain ⟨G,hG,hGa⟩ := saturate_within_allowed (cube600 d) allowed F (subs600 d m)
    (Finset.filter_subset _ _) hFa (hfree m d t s layout hm) (by
      intro e he hea
      apply hblocked m d t s layout hm e he
      intro u hu
      by_contra hpos
      exact hea (Finset.mem_filter.mpr ⟨he, u, hu, Nat.pos_of_ne_zero hpos⟩))
  refine ⟨G,hG,?_⟩
  have hD : d ≤ 12*m*2^t := by
    have h1 := Nat.mul_le_mul_left (6*m) (Nat.sub_le (2^t) 1)
    rw [hs]
    calc
      _ ≤ 6*m*2^t + 6*m*2^t := Nat.add_le_add h1 (Nat.le_of_lt hslt)
      _ = _ := by ring
  have hq : 12*m*(6*m)^2 ≤ 2^t := by
    have h := Nat.lt_two_pow_self (n := t)
    dsimp [tmin] at ht
    omega
  apply refined_bound_of_mark_counts600 layout hD hq G
  exact (refined_incidence600 layout G hG.1
    (fun _ he => (Finset.mem_filter.mp (hGa he)).2)).trans (Nat.le_add_right _ _)


theorem cube600_pair_flip {d : ℕ} (u : V600 d) (i : Fin d) :
    {u, flip600 u i} ∈ cube600 d := by
  apply Finset.mem_biUnion.mpr
  refine ⟨u,Finset.mem_univ _,Finset.mem_image.mpr ⟨flip600 u i,?_,rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cube600_adj_iff_flip u _).mpr ⟨i,rfl⟩⟩

theorem constructed600_flip_of_step {m d : ℕ} (data : CodeGeometry600 m d)
    (u : V600 d) (i : Fin d)
    (h : stepOne600 data u (flip600 u i) ∨ stepTwo600 data u i) :
    {u,flip600 u i} ∈ constructed600 data := by
  classical
  exact Finset.mem_filter.mpr ⟨cube600_pair_flip u i,u,by simp,i,rfl,h⟩

theorem marked600_flip_not_marked {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d)
    (b : CodeBlock600 m) (j : HammingCoordinate t)
    (hu : (blockGeometry600 layout).marked u b) :
    ¬(blockGeometry600 layout).marked (flip600 u (layout.symm (Sum.inl (b,j)))) b := by
  intro hv
  change hammingSyndrome (readBlock600 layout u b) = 0 at hu
  change hammingSyndrome (readBlock600 layout (flip600 u (layout.symm (Sum.inl (b,j)))) b) = 0 at hv
  rw [readBlock600_flip_inside] at hv
  exact hamming_code_independent (readBlock600 layout u b) hu j hv

open scoped Classical in
theorem active600_flip_eq_insert_or_erase {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d)
    (b : CodeBlock600 m) (j : HammingCoordinate t) :
    let data := blockGeometry600 layout
    let v := flip600 u (layout.symm (Sum.inl (b,j)))
    active600 data v = if data.marked v b then insert b (active600 data u)
      else (active600 data u).erase b := by
  classical
  dsimp only
  let data := blockGeometry600 layout
  let i := layout.symm (Sum.inl (b,j))
  let v := flip600 u i
  change active600 data v = if data.marked v b then insert b (active600 data u)
    else (active600 data u).erase b
  have hlocal (c : CodeBlock600 m) (hcb : c ≠ b) : c ∈ active600 data v ↔ c ∈ active600 data u := by
    rw [active600_mem, active600_mem]
    change hammingSyndrome (readBlock600 layout v c) = 0 ↔
      hammingSyndrome (readBlock600 layout u c) = 0
    rw [readBlock600_flip_outside layout u i c]
    intro k he
    have he' : Sum.inl (b,j) = Sum.inl (c,k) := (layout.apply_symm_apply _).symm.trans he
    exact hcb (congrArg Prod.fst (Sum.inl.inj he')).symm
  ext c
  by_cases hcb : c = b
  · subst c
    by_cases h : data.marked v b <;> simp [h, active600_mem]
  · by_cases h : data.marked v b <;> simp [h, hcb, hlocal c hcb]


theorem groupMaskedWord600_flip_same {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d)
    (k : Option (Fin m)) (i : Fin d) (hi : layoutGroup600 layout i = k) :
    groupMaskedWord600 layout (flip600 u i) k = flip600 (groupMaskedWord600 layout u k) i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [groupMaskedWord600, hi, ite_true, flip600_same_coord]
  · simp only [groupMaskedWord600, flip600_other_coord _ hj]

theorem groupMaskedWord600_flip_other {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d)
    (k : Option (Fin m)) (i : Fin d) (hi : layoutGroup600 layout i ≠ k) :
    groupMaskedWord600 layout (flip600 u i) k = groupMaskedWord600 layout u k := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [groupMaskedWord600, hi]
  · simp [groupMaskedWord600, flip600_other_coord _ hj]

theorem blockColor600_flip_self {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d) :
    blockColor600 layout (flip600 u i) i = blockColor600 layout u i := by
  change signedCubeColor (groupMaskedWord600 layout (flip600 u i) (layoutGroup600 layout i)) i = _
  rw [groupMaskedWord600_flip_same layout u _ i rfl, signedCubeColor_flip_self]
  rfl

theorem blockColor600_flip_other_same_group {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) {i j : Fin d}
    (hij : j ≠ i) (hg : layoutGroup600 layout j = layoutGroup600 layout i) :
    blockColor600 layout (flip600 u j) i ≠ blockColor600 layout u i := by
  change signedCubeColor (groupMaskedWord600 layout (flip600 u j) (layoutGroup600 layout i)) i ≠ _
  rw [groupMaskedWord600_flip_same layout u _ j hg]
  exact signedCubeColor_flip_other _ hij

theorem blockColor600_flip_other_group {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) {i j : Fin d}
    (hg : layoutGroup600 layout j ≠ layoutGroup600 layout i) :
    blockColor600 layout (flip600 u j) i = blockColor600 layout u i := by
  change signedCubeColor (groupMaskedWord600 layout (flip600 u j) (layoutGroup600 layout i)) i = _
  rw [groupMaskedWord600_flip_other layout u _ j hg]
  rfl


noncomputable def coordinateFace600 {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d)
    (u : V600 m) : V600 d :=
  fun j => if h : ∃ i : Fin m, dirs i = j then
    if u (Classical.choose h) then !base j else base j
  else base j

theorem coordinateFace600_apply_dir {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d)
    (u : V600 m) (i : Fin m) :
    coordinateFace600 dirs base u (dirs i) = if u i then !base (dirs i) else base (dirs i) := by
  unfold coordinateFace600
  rw [dite_eq_left (show ∃ j, dirs j = dirs i from ⟨i,rfl⟩)]
  rw [dirs.injective (Classical.choose_spec (show ∃ j, dirs j = dirs i from ⟨i,rfl⟩))]

theorem coordinateFace600_injective {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d) :
    Function.Injective (coordinateFace600 dirs base) := by
  intro u v h
  funext i
  have hi := congrFun h (dirs i)
  rw [coordinateFace600_apply_dir, coordinateFace600_apply_dir] at hi
  cases hu : u i <;> cases hv : v i <;> cases hb : base (dirs i) <;> simp_all

theorem coordinateFace600_flip {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d)
    (u : V600 m) (i : Fin m) :
    coordinateFace600 dirs base (flip600 u i) = flip600 (coordinateFace600 dirs base u) (dirs i) := by
  funext j
  by_cases hj : j = dirs i
  · subst j
    rw [flip600_same_coord, coordinateFace600_apply_dir, coordinateFace600_apply_dir,
      flip600_same_coord]
    cases u i <;> simp
  · rw [flip600_other_coord _ hj]
    unfold coordinateFace600
    split
    · rename_i h
      rw [flip600_other_coord _ (fun he => hj ((Classical.choose_spec h).symm.trans (congrArg dirs he)))]
    · rfl

theorem coordinateFace600_copy {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d) (edges : G600 d)
    (hsub : edges ⊆ cube600 d)
    (hall : ∀ u i, {coordinateFace600 dirs base u, flip600 (coordinateFace600 dirs base u) (dirs i)} ∈ edges) :
    ∃ c ∈ subs600 d m, c ⊆ edges := by
  let f := coordinateFace600 dirs base
  have hcopy : copy600 f ⊆ edges := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i,rfl⟩ := (cube600_adj_iff_flip u v).mp (Finset.mem_filter.mp hv).2
    simpa [f, coordinateFace600_flip] using hall u i
  refine ⟨copy600 f, Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, coordinateFace600_injective dirs base, hcopy.trans hsub⟩,rfl⟩,hcopy⟩


theorem coordinateFace600_apply_outside {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d)
    (u : V600 m) (j : Fin d) (hj : j ∉ Set.range dirs) :
    coordinateFace600 dirs base u j = base j := by
  unfold coordinateFace600
  exact dite_eq_right hj

theorem coordinateFace600_readBlock {m n d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (dirs : Fin n ↪ Fin d)
    (base : V600 d) (u : V600 n) (b : CodeBlock600 m)
    (source : Option (Fin n))
    (hsource : ∀ a j, dirs a = layout.symm (Sum.inl (b,j)) → some a = source) :
    readBlock600 layout (coordinateFace600 dirs base u) b =
      readBlock600 layout
        (source.elim base fun a => if u a then flip600 base (dirs a) else base) b := by
  funext j
  let k := layout.symm (Sum.inl (b,j))
  change coordinateFace600 dirs base u k = _
  by_cases hin : k ∈ Set.range dirs
  · obtain ⟨a,ha⟩ := hin
    have hs := hsource a j ha
    rw [← hs]
    change coordinateFace600 dirs base u k = (if u a then flip600 base (dirs a) else base) k
    rw [← ha, coordinateFace600_apply_dir]
    cases hu : u a <;> simp [flip600_same_coord]
  · rw [coordinateFace600_apply_outside dirs base u k hin]
    cases source with
    | none => rfl
    | some a =>
      change base k = (if u a then flip600 base (dirs a) else base) k
      have hka : k ≠ dirs a := fun he => hin ⟨a,he.symm⟩
      cases hu : u a <;> simp [flip600_other_coord _ hka]

theorem coordinateFace600_zero {m d : ℕ} (dirs : Fin m ↪ Fin d) (base : V600 d) :
    coordinateFace600 dirs base (fun _ => false) = base := by
  funext j
  unfold coordinateFace600
  split <;> simp


theorem coordinateFace600_marked_iff {m n d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (dirs : Fin n ↪ Fin d)
    (base : V600 d) (u : V600 n) (b : CodeBlock600 m) (source : Option (Fin n))
    (hzero : ¬(blockGeometry600 layout).marked base b)
    (hsource : ∀ a j, dirs a = layout.symm (Sum.inl (b,j)) → some a = source)
    (hmark : ∀ a, source = some a →
      (blockGeometry600 layout).marked (flip600 base (dirs a)) b) :
    (blockGeometry600 layout).marked (coordinateFace600 dirs base u) b ↔
      ∃ a, source = some a ∧ u a = true := by
  have hread := coordinateFace600_readBlock layout dirs base u b source hsource
  change hammingSyndrome (readBlock600 layout (coordinateFace600 dirs base u) b) = 0 ↔ _
  rw [hread]
  cases source with
  | none =>
    change (blockGeometry600 layout).marked base b ↔ _
    simp [hzero]
  | some a =>
    have hw := hmark a rfl
    cases hu : u a with
    | false =>
      have hz : hammingSyndrome (readBlock600 layout base b) ≠ 0 := hzero
      simp [Option.elim, hu, hz]
    | true =>
      change hammingSyndrome (readBlock600 layout (if u a then flip600 base (dirs a) else base) b) = 0 ↔ _
      have hw' : hammingSyndrome (readBlock600 layout (flip600 base (dirs a)) b) = 0 := hw
      simp [hu, hw']


open scoped Classical in
theorem coordinateWeight600_flip {d : ℕ} (u : V600 d) (i : Fin d)
    (S : Finset (Fin d)) :
    (S.filter (fun j => flip600 u i j = true)).card + (if i ∈ S ∧ u i = true then 1 else 0) =
      (S.filter (fun j => u j = true)).card + (if i ∈ S ∧ u i = false then 1 else 0) := by
  classical
  have hrest : ((S.erase i).filter (fun j => flip600 u i j = true)) =
      (S.erase i).filter (fun j => u j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases h : j = i
    · simp [h]
    · simp [h,flip600_other_coord _ h]
  have hcard (p : Fin d → Prop) [DecidablePred p] :
      (S.filter p).card = ((S.erase i).filter p).card + (if i ∈ S ∧ p i then 1 else 0) := by
    rw [Finset.filter_erase]
    by_cases h : i ∈ S ∧ p i
    · have hi : i ∈ S.filter p := Finset.mem_filter.mpr h
      have hc := Finset.card_erase_of_mem hi
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      simp only [ite_eq_left h]
      omega
    · have hn : i ∉ S.filter p := fun hi => h (Finset.mem_filter.mp hi)
      rw [Finset.erase_eq_of_notMem hn, ite_eq_right h, add_zero]
  rw [hcard (fun j => flip600 u i j = true), hcard (fun j => u j = true),
    hrest, flip600_same_coord]
  cases u i <;> simp [Nat.add_comm]


def excludedGroupWeight600 {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (k l : Option (Fin m)) : ℕ :=
  (blockGeometry600 layout).weight u + (blockGeometry600 layout).groupWeight u k +
    (blockGeometry600 layout).groupWeight u l

theorem excludedGroupWeight600_flip_parity {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d)
    (k l : Option (Fin m)) (hkl : k ≠ l) (i : Fin d) :
    excludedGroupWeight600 layout (flip600 u i) k l % 2 =
      (excludedGroupWeight600 layout u k l +
        if layoutGroup600 layout i = k ∨ layoutGroup600 layout i = l then 0 else 1) % 2 := by
  classical
  let S (g : Option (Fin m)) := (Finset.univ : Finset (Fin d)).filter
    (fun j => layoutGroup600 layout j = g)
  have hGroup (v : V600 d) (g : Option (Fin m)) :
      (blockGeometry600 layout).groupWeight v g = ((S g).filter (fun j => v j = true)).card := by
    change (Finset.univ.filter (fun j => groupMaskedWord600 layout v g j = true)).card = _
    apply congrArg Finset.card
    ext j
    by_cases h : layoutGroup600 layout j = g <;> simp [S, groupMaskedWord600, h]
  unfold excludedGroupWeight600
  rw [hGroup, hGroup, hGroup, hGroup]
  have h₁ := coordinateWeight600_flip u i Finset.univ
  have h₂ := coordinateWeight600_flip u i (S k)
  have h₃ := coordinateWeight600_flip u i (S l)
  change (((Finset.univ.filter fun j => flip600 u i j = true).card +
    ((S k).filter fun j => flip600 u i j = true).card) +
    ((S l).filter fun j => flip600 u i j = true).card) % 2 =
    (((Finset.univ.filter fun j => u j = true).card +
    ((S k).filter fun j => u j = true).card) +
    ((S l).filter fun j => u j = true).card +
    if layoutGroup600 layout i = k ∨ layoutGroup600 layout i = l then 0 else 1) % 2
  by_cases hk : layoutGroup600 layout i = k
  · cases hu : u i <;> simp [S, hk, hkl, hu] at h₁ h₂ h₃ ⊢ <;> omega
  · by_cases hl : layoutGroup600 layout i = l <;>
      cases hu : u i <;> simp [S, hk, hl, Ne.symm hkl, hu] at h₁ h₂ h₃ ⊢ <;> omega


theorem stepTwo600_flip_reverse {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (i : Fin d)
    (h : stepTwo600 (blockGeometry600 layout) u i) :
    stepTwo600 (blockGeometry600 layout) (flip600 u i) i := by
  let data := blockGeometry600 layout
  let v := flip600 u i
  have hv : flip600 v i = u := flip600_twice _ _
  change stepTwo600 data v i
  change stepTwo600 data u i at h
  obtain ⟨hgu,hgv,hcard,hpos,hbelow,hgroups,hcolors⟩ := h
  have hactive : active600 data v = active600 data u := by
    have hsub : active600 data u ⊆ active600 data v := by
      intro b hb
      exact (active600_mem data v b).mpr ((blockGeometry600_locality layout u i b
        (hgroups b hb)).mp ((active600_mem data u b).mp hb))
    exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  unfold stepTwo600
  dsimp only
  rw [hv, hactive]
  refine ⟨hgv,hgu,rfl,hpos,hbelow,hgroups,?_⟩
  intro b hb
  obtain ⟨hcolor,hparity⟩ := hcolors b hb
  have hp := excludedGroupWeight600_flip_parity layout u (data.group i) (some b.1)
    (Ne.symm (hgroups b hb)) i
  have heq : excludedGroupWeight600 layout v (data.group i) (some b.1) % 2 =
      excludedGroupWeight600 layout u (data.group i) (some b.1) % 2 := by
    simp only [show layoutGroup600 layout i = data.group i from rfl, true_or, ite_true, Nat.add_zero] at hp
    exact hp
  refine ⟨hcolor.trans (blockColor600_flip_self layout u i).symm,?_⟩
  change (excludedGroupWeight600 layout v (data.group i) (some b.1) +
    (active600 data u).card - 1) % 2 = _
  change (excludedGroupWeight600 layout u (data.group i) (some b.1) +
    (active600 data u).card - 1) % 2 = _ at hparity
  omega


theorem constructed600_step_at_flip {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (he : {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout)) :
    stepOne600 (blockGeometry600 layout) u (flip600 u i) ∨
    stepTwo600 (blockGeometry600 layout) u i := by
  classical
  unfold constructed600 at he
  obtain ⟨_,a,ha,j,hpair,hstep⟩ := Finset.mem_filter.mp he
  have hen : flip600 a j ∈ ({u,flip600 u i} : Finset (V600 d)) := by rw [hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hen
  rcases ha with ha | ha
  · subst a
    have hij : j = i := flip600_direction_injective u
      (hen.resolve_left (flip600_ne u j))
    simpa [hij] using hstep
  · subst a
    have hej : flip600 (flip600 u i) j = u :=
      hen.resolve_right (flip600_ne (flip600 u i) j)
    have hij : j = i := flip600_direction_injective (flip600 u i)
      (hej.trans (flip600_twice u i).symm)
    subst j
    rcases hstep with h | h
    · rw [flip600_twice] at h
      exact Or.inl ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩
    · exact Or.inr (by simpa only [flip600_twice] using
        stepTwo600_flip_reverse layout (flip600 u i) i h)

theorem stepTwo600_active_eq {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (h : stepTwo600 (blockGeometry600 layout) u i) :
    active600 (blockGeometry600 layout) (flip600 u i) =
      active600 (blockGeometry600 layout) u := by
  have hsub : active600 (blockGeometry600 layout) u ⊆
      active600 (blockGeometry600 layout) (flip600 u i) := by
    intro b hb
    exact (active600_mem _ _ b).mpr ((blockGeometry600_locality layout u i b
      (h.2.2.2.2.2.1 b hb)).mp ((active600_mem _ _ b).mp hb))
  exact (Finset.eq_of_subset_of_card_le hsub h.2.2.1.le).symm

theorem stepTwo600_cross_square {m d t s : ℕ} (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (i j : Fin d)
    (hij : layoutGroup600 layout i ≠ layoutGroup600 layout j)
    (hi : stepTwo600 (blockGeometry600 layout) u i)
    (hj : stepTwo600 (blockGeometry600 layout) u j) :
    ¬stepTwo600 (blockGeometry600 layout) (flip600 u j) i := by
  intro h
  let data := blockGeometry600 layout
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hi.2.2.2.1
  have hb' : b ∈ active600 data (flip600 u j) := by
    rw [stepTwo600_active_eq layout u j hj]
    exact hb
  have h0 := (hi.2.2.2.2.2.2 b hb).2
  have h1 := (h.2.2.2.2.2.2 b hb').2
  have hp := excludedGroupWeight600_flip_parity layout u (data.group i) (some b.1)
    (Ne.symm (hi.2.2.2.2.2.1 b hb)) j
  have hp' : excludedGroupWeight600 layout (flip600 u j) (data.group i) (some b.1) % 2 =
      (excludedGroupWeight600 layout u (data.group i) (some b.1) + 1) % 2 := by
    have hji : layoutGroup600 layout j ≠ data.group i := Ne.symm hij
    have hjb : layoutGroup600 layout j ≠ some b.1 := Ne.symm (hj.2.2.2.2.2.1 b hb)
    simpa only [hji,hjb,false_or,ite_false] using hp
  change (excludedGroupWeight600 layout u (data.group i) (some b.1) +
    (active600 data u).card - 1) % 2 = _ at h0
  change (excludedGroupWeight600 layout (flip600 u j) (data.group i) (some b.1) +
    (active600 data (flip600 u j)).card - 1) % 2 = _ at h1
  rw [stepTwo600_active_eq layout u j hj] at h1
  change (_ + (active600 data u).card - 1) % 2 = _ at h1
  have hpos : 0 < (active600 data u).card := hi.2.2.2.1
  by_cases hr : b.2.1 = true <;> simp [hr] at h0 h1 <;> omega


theorem active600_flip_eq_on_parallel_group {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i j : Fin d)
    (hij : layoutGroup600 layout i ≠ layoutGroup600 layout j)
    (hi : active600 (blockGeometry600 layout) (flip600 u i) =
      active600 (blockGeometry600 layout) u) :
    active600 (blockGeometry600 layout) (flip600 (flip600 u j) i) =
      active600 (blockGeometry600 layout) (flip600 u j) := by
  let data := blockGeometry600 layout
  ext b
  simp only [active600_mem]
  by_cases hbi : some b.1 = data.group i
  · have hbj : some b.1 ≠ data.group j := hbi ▸ hij
    rw [flip600_commute u j i]
    have he (v : V600 d) := blockGeometry600_locality layout v j b hbj
    have hm : data.marked (flip600 u i) b ↔ data.marked u b := by
      rw [← active600_mem, ← active600_mem, hi]
    exact (he (flip600 u i)).symm.trans (hm.trans (he u))
  · exact (blockGeometry600_locality layout (flip600 u j) i b hbi).symm

theorem stepTwo600_of_constructed_flip_of_card_eq {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (he : {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (hcard : (active600 (blockGeometry600 layout) (flip600 u i)).card =
      (active600 (blockGeometry600 layout) u).card) :
    stepTwo600 (blockGeometry600 layout) u i := by
  rcases constructed600_step_at_flip layout u i he with h | h
  · rcases h.2.2.1 with h | h <;> omega
  · exact h

theorem constructed600_cross_square_card_obstruction {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i j : Fin d)
    (hij : layoutGroup600 layout i ≠ layoutGroup600 layout j)
    (hi : {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (hj : {u,flip600 u j} ∈ constructed600 (blockGeometry600 layout))
    (hci : (active600 (blockGeometry600 layout) (flip600 u i)).card =
      (active600 (blockGeometry600 layout) u).card)
    (hcj : (active600 (blockGeometry600 layout) (flip600 u j)).card =
      (active600 (blockGeometry600 layout) u).card) :
    {flip600 u j,flip600 (flip600 u j) i} ∉ constructed600 (blockGeometry600 layout) := by
  intro he
  have hs₁ := stepTwo600_of_constructed_flip_of_card_eq layout u i hi hci
  have hs₂ := stepTwo600_of_constructed_flip_of_card_eq layout u j hj hcj
  have hparallel := active600_flip_eq_on_parallel_group layout u i j hij
    (stepTwo600_active_eq layout u i hs₁)
  exact stepTwo600_cross_square layout u i j hij hs₁ hs₂
    (stepTwo600_of_constructed_flip_of_card_eq layout (flip600 u j) i he
      (congrArg Finset.card hparallel))


theorem stepTwo600_same_group_parallel_obstruction {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i j : Fin d)
    (hij : j ≠ i) (hg : layoutGroup600 layout j = layoutGroup600 layout i)
    (hi : stepTwo600 (blockGeometry600 layout) u i)
    (hj : stepTwo600 (blockGeometry600 layout) u j) :
    ¬stepTwo600 (blockGeometry600 layout) (flip600 u j) i := by
  intro h
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hi.2.2.2.1
  have hb' : b ∈ active600 (blockGeometry600 layout) (flip600 u j) := by
    rw [stepTwo600_active_eq layout u j hj]
    exact hb
  exact blockColor600_flip_other_same_group layout u hij hg
    (((h.2.2.2.2.2.2 b hb').1).symm.trans ((hi.2.2.2.2.2.2 b hb).1))

theorem stepTwo600_square_obstruction {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i j : Fin d)
    (hij : i ≠ j)
    (hi : stepTwo600 (blockGeometry600 layout) u i)
    (hj : stepTwo600 (blockGeometry600 layout) u j) :
    ¬stepTwo600 (blockGeometry600 layout) (flip600 u j) i := by
  by_cases hg : layoutGroup600 layout j = layoutGroup600 layout i
  · exact stepTwo600_same_group_parallel_obstruction layout u i j hij.symm hg hi hj
  · exact stepTwo600_cross_square layout u i j (Ne.symm hg) hi hj

theorem stepOne600_mark_insert {m d : ℕ} (data : CodeGeometry600 m d)
    (u v : V600 d) (b : CodeBlock600 m)
    (hact : active600 data v = insert b (active600 data u))
    (hu : good600 data u)
    (hnew : ∀ c ∈ active600 data u, c.1 ≠ b.1)
    (hbelow : (active600 data u).card + 1 < m) :
    stepOne600 data u v := by
  classical
  have hnot : b ∉ active600 data u := fun hb => hnew b hb rfl
  have hc : (active600 data v).card = (active600 data u).card + 1 := by
    rw [hact, Finset.card_insert_of_notMem hnot]
  refine ⟨hu,?_,Or.inl hc.symm,by omega,by omega⟩
  intro a ha c hc' hac
  change a ∈ active600 data v at ha
  change c ∈ active600 data v at hc'
  rw [hact, Finset.mem_insert] at ha hc'
  rcases ha with rfl | hain <;> rcases hc' with rfl | hcin
  · rfl
  · exact False.elim (hnew c hcin hac.symm)
  · exact False.elim (hnew a hain hac)
  · exact hu hain hcin hac


open scoped Classical in
theorem coordinateFace600_weight_parity {m n d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (dirs : Fin n ↪ Fin d)
    (base : V600 d) (k l : Option (Fin m)) (hkl : k ≠ l) (u : V600 n) :
    excludedGroupWeight600 layout (coordinateFace600 dirs base u) k l % 2 =
      (excludedGroupWeight600 layout base k l +
        (Finset.univ.filter fun a : Fin n =>
          (layoutGroup600 layout (dirs a) ≠ k ∧ layoutGroup600 layout (dirs a) ≠ l) ∧
            u a = true).card) % 2 := by
  classical
  let S := (Finset.univ : Finset (Fin n)).filter fun a =>
    layoutGroup600 layout (dirs a) ≠ k ∧ layoutGroup600 layout (dirs a) ≠ l
  rw [← Finset.filter_filter]
  change excludedGroupWeight600 layout (coordinateFace600 dirs base u) k l % 2 =
    (excludedGroupWeight600 layout base k l + (S.filter fun a => u a = true).card) % 2
  induction u using cube600_induction_by_flips with
  | hzero =>
    rw [coordinateFace600_zero]
    simp
  | hflip u i ih =>
    rw [coordinateFace600_flip]
    have hp := excludedGroupWeight600_flip_parity layout (coordinateFace600 dirs base u) k l hkl (dirs i)
    have hc := coordinateWeight600_flip u i S
    by_cases hi : i ∈ S
    · have hh := (Finset.mem_filter.mp hi).2
      have hn : ¬(layoutGroup600 layout (dirs i) = k ∨
          layoutGroup600 layout (dirs i) = l) := fun h => h.elim hh.1 hh.2
      rw [ite_eq_right hn] at hp
      cases hu : u i <;> simp [hi,hu] at hc <;> omega
    · have hh : layoutGroup600 layout (dirs i) = k ∨ layoutGroup600 layout (dirs i) = l := by
        by_contra hn
        push Not at hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      rw [ite_eq_left hh,Nat.add_zero] at hp
      simp [hi] at hc
      rw [hc, hp, ih]

theorem coordinateFace600_color_fixed {m n d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (dirs : Fin n ↪ Fin d)
    (base : V600 d) (a : Fin n)
    (hgroup : ∀ b, b ≠ a → layoutGroup600 layout (dirs b) ≠ layoutGroup600 layout (dirs a))
    (u : V600 n) :
    blockColor600 layout (coordinateFace600 dirs base u) (dirs a) =
      blockColor600 layout base (dirs a) := by
  induction u using cube600_induction_by_flips with
  | hzero => rw [coordinateFace600_zero]
  | hflip u b ih =>
    rw [coordinateFace600_flip]
    by_cases h : b = a
    · subst b
      rwa [blockColor600_flip_self]
    · rwa [blockColor600_flip_other_group layout _ (hgroup b h)]


open scoped Classical in
theorem coordinateFace600_active_image {m n d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (dirs : Fin n ↪ Fin d)
    (base : V600 d) (a : Fin n) (blocks : Fin n → CodeBlock600 m)
    (hg : Function.Injective (fun i => layoutGroup600 layout (dirs i)))
    (hzero : ∀ b, ¬(blockGeometry600 layout).marked base b)
    (hother : ∀ b, ¬(blockGeometry600 layout).marked (flip600 base (dirs a)) b)
    (hblock : ∀ i, i ≠ a → ∃ j, dirs i = layout.symm (Sum.inl (blocks i,j)))
    (hmark : ∀ i, i ≠ a → (blockGeometry600 layout).marked (flip600 base (dirs i)) (blocks i))
    (u : V600 n) :
    active600 (blockGeometry600 layout) (coordinateFace600 dirs base u) =
      (Finset.univ.filter fun i => i ≠ a ∧ u i = true).image blocks := by
  classical
  let data := blockGeometry600 layout
  have hgroup (i : Fin n) (b : CodeBlock600 m) (j : HammingCoordinate t)
      (hh : dirs i = layout.symm (Sum.inl (b,j))) :
      layoutGroup600 layout (dirs i) = some b.1 := by
    simp [layoutGroup600, hh]
  ext b
  simp only [active600_mem, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hhit : ∃ i j, dirs i = layout.symm (Sum.inl (b,j))
  · obtain ⟨i,j,hi⟩ := hhit
    have hi' (p : Fin n) (q : HammingCoordinate t)
        (hp : dirs p = layout.symm (Sum.inl (b,q))) : some p = some i :=
      congrArg some (hg ((hgroup p b q hp).trans (hgroup i b j hi).symm))
    have hread := coordinateFace600_readBlock layout dirs base u b (some i) hi'
    have hidx (p : Fin n) (hp : p ≠ a) (hb : blocks p = b) : p = i := by
      obtain ⟨q,hq⟩ := hblock p hp
      exact Option.some.inj (hi' p q (hb ▸ hq))
    change hammingSyndrome (readBlock600 layout (coordinateFace600 dirs base u) b) = 0 ↔ _
    rw [hread]
    change hammingSyndrome
      (readBlock600 layout (if u i then flip600 base (dirs i) else base) b) = 0 ↔ _
    by_cases ha : i = a
    · subst i
      constructor
      · intro hm
        cases hu : u a
        · exact (hzero b (by simpa [blockGeometry600, hu] using hm)).elim
        · exact (hother b (by simpa [blockGeometry600, hu] using hm)).elim
      · rintro ⟨p,⟨hp,_⟩,hb⟩
        exact (hp (hidx p hp hb)).elim
    · have hb : blocks i = b := by
        obtain ⟨q,hq⟩ := hblock i ha
        exact congrArg Prod.fst (Sum.inl.inj (layout.symm.injective (hq.symm.trans hi)))
      have hm : hammingSyndrome (readBlock600 layout (flip600 base (dirs i)) b) = 0 :=
        hb ▸ hmark i ha
      have hz : hammingSyndrome (readBlock600 layout base b) ≠ 0 := hzero b
      constructor
      · intro ht
        cases hu : u i
        · simp [hu,hz] at ht
        · exact ⟨i,⟨ha,hu⟩,hb⟩
      · rintro ⟨p,⟨hp,hu⟩,hb'⟩
        have he := hidx p hp hb'
        simpa [he ▸ hu] using hm
  · have hr (i : Fin n) (j : HammingCoordinate t)
        (hi : dirs i = layout.symm (Sum.inl (b,j))) : some i = none :=
      (hhit ⟨i,j,hi⟩).elim
    have hread := coordinateFace600_readBlock layout dirs base u b none hr
    change hammingSyndrome (readBlock600 layout (coordinateFace600 dirs base u) b) = 0 ↔ _
    rw [hread]
    constructor
    · exact fun hm => (hzero b hm).elim
    · rintro ⟨p,⟨hp,_⟩,hb⟩
      obtain ⟨q,hq⟩ := hblock p hp
      exact (hhit ⟨p,q,hb ▸ hq⟩).elim


theorem zeroMarkEdge600_of_face {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (dirs : Fin m ↪ Fin d)
    (base : V600 d) (a : Fin m) (blocks : Fin m → CodeBlock600 m)
    (hg : Function.Injective (fun i => layoutGroup600 layout (dirs i)))
    (hzero : ∀ b, ¬(blockGeometry600 layout).marked base b)
    (hother : ∀ b, ¬(blockGeometry600 layout).marked (flip600 base (dirs a)) b)
    (hblock : ∀ i, i ≠ a → ∃ j, dirs i = layout.symm (Sum.inl (blocks i,j)))
    (hmark : ∀ i, i ≠ a → (blockGeometry600 layout).marked (flip600 base (dirs i)) (blocks i))
    (hcolor : ∀ i, i ≠ a → (blocks i).2.2 = blockColor600 layout base (dirs a))
    (hpar : ∀ i, i ≠ a →
      excludedGroupWeight600 layout base (layoutGroup600 layout (dirs a)) (some (blocks i).1) % 2 =
        (if (blocks i).2.1 then 1 else 0)) :
    ∃ c ∈ subs600 d m, c ⊆ insert {base,flip600 base (dirs a)}
      (constructed600 (blockGeometry600 layout)) := by
  classical
  let data := blockGeometry600 layout
  let F := constructed600 data
  let f := coordinateFace600 dirs base
  let enabled (u : V600 m) := Finset.univ.filter fun i => i ≠ a ∧ u i = true
  have hact (u : V600 m) : active600 data (f u) = (enabled u).image blocks :=
    coordinateFace600_active_image layout dirs base a blocks hg hzero hother hblock hmark u
  have hgblock (i : Fin m) (hi : i ≠ a) :
      layoutGroup600 layout (dirs i) = some (blocks i).1 := by
    obtain ⟨j,hj⟩ := hblock i hi
    simp [layoutGroup600,hj]
  have hginj {i j : Fin m} (hi : i ≠ a) (hj : j ≠ a)
      (hij : (blocks i).1 = (blocks j).1) : i = j :=
    hg ((hgblock i hi).trans ((congrArg some hij).trans (hgblock j hj).symm))
  have hgood (u : V600 m) : good600 data (f u) := by
    intro b hb c hc hbc
    change b ∈ active600 data (f u) at hb
    change c ∈ active600 data (f u) at hc
    rw [hact] at hb hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    rw [hginj (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1 hbc]
  have hcard (u : V600 m) : (active600 data (f u)).card = (enabled u).card := by
    rw [hact, Finset.card_image_of_injOn]
    intro i hi j hj h
    exact hginj (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1
      (congrArg Prod.fst h)
  have hbelow (u : V600 m) : (enabled u).card < m := by
    have hlt : enabled u ⊂ Finset.univ := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.subset_univ _, fun h => ?_⟩
      have ha : a ∈ enabled u := h ▸ Finset.mem_univ a
      exact (Finset.mem_filter.mp ha).2.1 rfl
    simpa using Finset.card_lt_card hlt
  apply coordinateFace600_copy dirs base (insert {base,flip600 base (dirs a)} F)
    (Finset.insert_subset (cube600_pair_flip base (dirs a)) (constructed600_subset_cube600 data))
  intro u i
  change {f u,flip600 (f u) (dirs i)} ∈ insert {base,flip600 base (dirs a)} F
  have hflip : f (flip600 u i) = flip600 (f u) (dirs i) := coordinateFace600_flip dirs base u i
  by_cases hi : i = a
  · subst i
    have hsame : enabled (flip600 u a) = enabled u := by
      ext j
      by_cases hj : j = a <;> simp [enabled,hj,flip600_other_coord]
    by_cases hpos : 0 < (enabled u).card
    · apply Finset.mem_insert_of_mem
      apply constructed600_flip_of_step
      right
      unfold stepTwo600
      dsimp only
      rw [← hflip]
      refine ⟨hgood u,hgood _,by rw [hcard,hcard,hsame],by rwa [hcard],
        by rw [hcard]; exact hbelow u,?_,?_⟩
      · intro b hb
        rw [hact] at hb
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
        have hja := (Finset.mem_filter.mp hj).2.1
        exact fun h => hja (hg ((hgblock j hja).trans h))
      · intro b hb
        rw [hact] at hb
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
        have hja := (Finset.mem_filter.mp hj).2.1
        have hneq : layoutGroup600 layout (dirs a) ≠ some (blocks j).1 :=
          fun h => hja (hg ((hgblock j hja).trans h.symm))
        have hp := coordinateFace600_weight_parity layout dirs base
          (layoutGroup600 layout (dirs a)) (some (blocks j).1) hneq u
        have hset : (Finset.univ.filter fun b : Fin m =>
            (layoutGroup600 layout (dirs b) ≠ layoutGroup600 layout (dirs a) ∧
              layoutGroup600 layout (dirs b) ≠ some (blocks j).1) ∧ u b = true) =
            (enabled u).erase j := by
          ext b
          simp only [enabled, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          rw [← hgblock j hja]
          change ((layoutGroup600 layout (dirs b) = layoutGroup600 layout (dirs a) → False) ∧
            (layoutGroup600 layout (dirs b) = layoutGroup600 layout (dirs j) → False)) ∧
            u b = true ↔ _
          rw [hg.eq_iff, hg.eq_iff]
          tauto
        rw [hset, Finset.card_erase_of_mem hj] at hp
        refine ⟨(hcolor j hja).trans (coordinateFace600_color_fixed layout dirs base a
          (fun b hb => fun he => hb (hg he)) u).symm,?_⟩
        change (excludedGroupWeight600 layout (f u) (layoutGroup600 layout (dirs a))
          (some (blocks j).1) + (active600 data (f u)).card - 1) % 2 = _
        rw [hcard]
        have hr := hpar j hja
        change excludedGroupWeight600 layout (f u) _ _ % 2 = _ at hp
        omega
    · have hz : ∀ j, j ≠ a → u j = false := by
        intro j hj
        cases hu : u j
        · rfl
        · exact (hpos (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,hj,hu⟩⟩)).elim
      have hs (v : V600 m) (hv : ∀ j, j ≠ a → v j = false) :
          f v = (if v a then flip600 base (dirs a) else base) := by
        have he : v = if v a then flip600 (fun _ => false) a else (fun _ => false) := by
          funext j
          by_cases hja : j = a
          · subst j
            cases v a <;> simp [flip600_same_coord]
          · rw [hv j hja]
            cases v a <;> simp [flip600_other_coord _ hja]
        cases hv' : v a
        · have he' : v = fun _ => false := by simpa [hv'] using he
          rw [he']
          exact coordinateFace600_zero dirs base
        · have he' : v = flip600 (fun _ => false) a := by simpa [hv'] using he
          rw [he']
          simp [f,coordinateFace600_flip,coordinateFace600_zero]
      rw [hs u hz]
      cases hu : u a
      · simp
      · simp [flip600_twice,Finset.pair_comm]
  · have hcase (v : V600 m) (hv : v i = false) :
        {f v,flip600 (f v) (dirs i)} ∈ F := by
      have hins : enabled (flip600 v i) = insert i (enabled v) := by
        ext j
        by_cases h : j = i
        · subst j
          simp [enabled,hi,hv,flip600_same_coord]
        · simp [enabled,h,flip600_other_coord _ h]
      have hn : i ∉ enabled v := by simp [enabled,hv]
      have hadd : (enabled (flip600 v i)).card = (enabled v).card + 1 := by
        rw [hins,Finset.card_insert_of_notMem hn]
      apply constructed600_flip_of_step
      left
      rw [← coordinateFace600_flip dirs base v i]
      apply stepOne600_mark_insert data _ _ (blocks i)
      · rw [hact,hact,hins,Finset.image_insert]
      · exact hgood v
      · intro b hb he
        rw [hact] at hb
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
        exact hn ((hginj (Finset.mem_filter.mp hj).2.1 hi he) ▸ hj)
      · rw [hcard,← hadd]
        exact hbelow _
    apply Finset.mem_insert_of_mem
    cases hu : u i
    · exact hcase u hu
    · have he := hcase (flip600 u i) (by simp [flip600_same_coord,hu])
      rw [hflip,flip600_twice,Finset.pair_comm] at he
      exact he


theorem constructed600_zero_edge_blocked {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (hm : 2 ≤ m)
    (e : Finset (V600 d)) (he : e ∈ cube600 d)
    (hz : ∀ u ∈ e, (active600 (blockGeometry600 layout) u).card = 0) :
    ∃ c ∈ subs600 d m, c ⊆ insert e (constructed600 (blockGeometry600 layout)) := by
  classical
  obtain ⟨base,_,he'⟩ := Finset.mem_biUnion.mp he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he'
  obtain ⟨i,rfl⟩ := (cube600_adj_iff_flip base v).mp (Finset.mem_filter.mp hv).2
  let data := blockGeometry600 layout
  let k := layoutGroup600 layout i
  let a : Fin m := k.getD ⟨0,by omega⟩
  let blocks (p : Fin m) : CodeBlock600 m :=
    (p, decide (excludedGroupWeight600 layout base k (some p) % 2 = 1),
      blockColor600 layout base i)
  have hzero (b : CodeBlock600 m) : ¬data.marked base b := by
    intro h
    have hc := hz base (by simp)
    change (active600 data base).card = 0 at hc
    have hp := Finset.card_pos.mpr ⟨b,(active600_mem data base b).mpr h⟩
    omega
  have hother (b : CodeBlock600 m) : ¬data.marked (flip600 base i) b := by
    intro h
    have hc := hz (flip600 base i) (by simp)
    change (active600 data (flip600 base i)).card = 0 at hc
    have hp := Finset.card_pos.mpr ⟨b,(active600_mem data (flip600 base i) b).mpr h⟩
    omega
  have hchoose (p : Fin m) : ∃ j : HammingCoordinate t,
      data.marked (flip600 base (layout.symm (Sum.inl (blocks p,j)))) (blocks p) :=
    (unmarked_readBlock600_flip_to_marked layout base (blocks p) (hzero (blocks p))).exists
  let dir (p : Fin m) := if p = a then i else
    layout.symm (Sum.inl (blocks p,Classical.choose (hchoose p)))
  have hdir (p : Fin m) (hp : p ≠ a) :
      dir p = layout.symm (Sum.inl (blocks p,Classical.choose (hchoose p))) := by
    simp [dir,hp]
  have hgroup (p : Fin m) (hp : p ≠ a) : layoutGroup600 layout (dir p) = some p := by
    simp [hdir p hp, layoutGroup600, blocks]
  have hka (p : Fin m) (hp : p ≠ a) : some p ≠ k := by
    intro h
    apply hp
    unfold a
    rw [← h]
    rfl
  have hg : Function.Injective (fun p => layoutGroup600 layout (dir p)) := by
    intro p q hpq
    change layoutGroup600 layout (dir p) = layoutGroup600 layout (dir q) at hpq
    by_cases hp : p = a
    · subst p
      by_contra h
      have hq : q ≠ a := Ne.symm h
      rw [hgroup q hq] at hpq
      have hk : layoutGroup600 layout (dir a) = k := by simp [dir,k]
      rw [hk] at hpq
      exact hka q hq hpq.symm
    · by_cases hq : q = a
      · subst q
        have hk : layoutGroup600 layout (dir a) = k := by simp [dir,k]
        rw [hgroup p hp,hk] at hpq
        exact (hka p hp hpq).elim
      · rw [hgroup p hp,hgroup q hq] at hpq
        exact Option.some.inj hpq
  let dirs : Fin m ↪ Fin d := ⟨dir, fun _ _ hpq => hg (congrArg (layoutGroup600 layout) hpq)⟩
  have hia : dirs a = i := by change dir a = i; simp [dir]
  obtain ⟨c,hc,hsub⟩ := zeroMarkEdge600_of_face layout dirs base a blocks hg hzero
    (by simpa only [hia] using hother)
    (fun p hp => ⟨Classical.choose (hchoose p),hdir p hp⟩)
    (fun p hp => by
      change data.marked (flip600 base (dir p)) (blocks p)
      rw [hdir p hp]
      exact Classical.choose_spec (hchoose p))
    (fun p _ => by simp [blocks,hia])
    (fun p _ => by
      rw [hia]
      change excludedGroupWeight600 layout base k (some p) % 2 =
        (if decide (excludedGroupWeight600 layout base k (some p) % 2 = 1) then 1 else 0)
      simp only [decide_eq_true_eq]
      split <;> omega)
  exact ⟨c,hc,by simpa only [hia] using hsub⟩


theorem constructed600_common_mark_group_fixed {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (b : CodeBlock600 m)
    (he : {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (hu : (blockGeometry600 layout).marked u b)
    (hv : (blockGeometry600 layout).marked (flip600 u i) b) :
    some b.1 ≠ layoutGroup600 layout i :=
  allowedFlip600_cannot_touch_common_mark _ (blockGeometry600_locality layout)
    u i b hu hv (constructed600_step_at_flip layout u i he)

theorem constructed600_square_not_constant_card {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i j : Fin d)
    (hij : i ≠ j)
    (hi : {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (hj : {u,flip600 u j} ∈ constructed600 (blockGeometry600 layout))
    (hp : {flip600 u j,flip600 (flip600 u j) i} ∈ constructed600 (blockGeometry600 layout)) :
    let card := fun v => (active600 (blockGeometry600 layout) v).card
    card (flip600 u i) = card u → card (flip600 u j) = card u →
    card (flip600 (flip600 u j) i) = card (flip600 u j) → False := by
  intro card hci hcj hcp
  exact stepTwo600_square_obstruction layout u i j hij
    (stepTwo600_of_constructed_flip_of_card_eq layout u i hi hci)
    (stepTwo600_of_constructed_flip_of_card_eq layout u j hj hcj)
    (stepTwo600_of_constructed_flip_of_card_eq layout (flip600 u j) i hp hcp)

open scoped Classical in
theorem active600_eq_of_unmarked_flip {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (h : ∀ b j, layout i = Sum.inl (b,j) →
      ¬(blockGeometry600 layout).marked u b ∧
      ¬(blockGeometry600 layout).marked (flip600 u i) b) :
    active600 (blockGeometry600 layout) (flip600 u i) =
      active600 (blockGeometry600 layout) u := by
  classical
  ext b
  simp only [active600_mem]
  by_cases hin : ∃ j, layout i = Sum.inl (b,j)
  · obtain ⟨j,hj⟩ := hin
    exact iff_of_false (h b j hj).2 (h b j hj).1
  · change hammingSyndrome (readBlock600 layout (flip600 u i) b) = 0 ↔ _
    rw [readBlock600_flip_outside layout u i b (fun j hj => hin ⟨j,hj⟩)]
    rfl

theorem constructed600_no_two_free_blocks_same_group {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (V : V600 d → Prop) (S : Set (Fin d)) (base : V600 d) (hb : V base)
    (hflip : ∀ u, V u → ∀ i ∈ S, V (flip600 u i))
    (hedge : ∀ u, V u → ∀ i ∈ S, {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (b c : CodeBlock600 m) (i j : HammingCoordinate t)
    (hi : layout.symm (Sum.inl (b,i)) ∈ S) (hj : layout.symm (Sum.inl (c,j)) ∈ S)
    (hbc : b.1 = c.1) : b = c := by
  by_contra hne
  let x := layout.symm (Sum.inl (b,i))
  let y := layout.symm (Sum.inl (c,j))
  have hxy : x ≠ y := fun h => hne (congrArg Prod.fst (Sum.inl.inj (layout.symm.injective h)))
  have hnot (p q : CodeBlock600 m) (i j : HammingCoordinate t)
      (hpq : p ≠ q) (hgrp : p.1 = q.1)
      (hj : layout.symm (Sum.inl (q,j)) ∈ S) (v : V600 d) (hv : V v) :
      ¬(blockGeometry600 layout).marked v p := by
    intro hp
    let z := layout.symm (Sum.inl (q,j))
    have he := hedge v hv z hj
    have hm : (blockGeometry600 layout).marked (flip600 v z) p := by
      change hammingSyndrome (readBlock600 layout (flip600 v z) p) = 0
      rw [readBlock600_flip_outside layout v z p]
      · exact hp
      · intro k hk
        have hq : Sum.inl (q,j) = Sum.inl (p,k) := (layout.apply_symm_apply _).symm.trans hk
        exact hpq (congrArg Prod.fst (Sum.inl.inj hq)).symm
    exact constructed600_common_mark_group_fixed layout v z p he hp hm
      (by simp [z, layoutGroup600, hgrp])
  have hnb (v : V600 d) (hv : V v) := hnot b c i j hne hbc hj v hv
  have hnc (v : V600 d) (hv : V v) := hnot c b j i (Ne.symm hne) hbc.symm hi v hv
  have hsame (v : V600 d) (hv : V v) (p : CodeBlock600 m) (q : HammingCoordinate t)
      (hq : layout.symm (Sum.inl (p,q)) ∈ S)
      (hn : ∀ w, V w → ¬(blockGeometry600 layout).marked w p) :
      active600 (blockGeometry600 layout) (flip600 v (layout.symm (Sum.inl (p,q)))) =
        active600 (blockGeometry600 layout) v := by
    apply active600_eq_of_unmarked_flip
    intro b j he
    have hp : p = b := congrArg Prod.fst
      (Sum.inl.inj ((layout.apply_symm_apply _).symm.trans he))
    subst b
    exact ⟨hn v hv,hn _ (hflip v hv _ hq)⟩
  exact constructed600_square_not_constant_card layout base x y hxy
    (hedge base hb x hi) (hedge base hb y hj) (hedge _ (hflip base hb y hj) x hi)
    (congrArg Finset.card (hsame base hb b i hi hnb))
    (congrArg Finset.card (hsame base hb c j hj hnc))
    (congrArg Finset.card (hsame _ (hflip base hb y hj) b i hi hnb))


theorem active600_eq_when_block_unmarked {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d)
    (b : CodeBlock600 m) (i : HammingCoordinate t)
    (hu : ¬(blockGeometry600 layout).marked u b)
    (hv : ¬(blockGeometry600 layout).marked (flip600 u (layout.symm (Sum.inl (b,i)))) b) :
    active600 (blockGeometry600 layout) (flip600 u (layout.symm (Sum.inl (b,i)))) =
      active600 (blockGeometry600 layout) u := by
  rw [active600_flip_eq_insert_or_erase, ite_eq_right hv]
  exact Finset.erase_eq_of_notMem (fun hb => hu ((active600_mem _ _ b).mp hb))

theorem constructed600_square_has_mark {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (b : CodeBlock600 m) (i j : HammingCoordinate t) (hij : i ≠ j)
    (h₁ : {u,flip600 u (layout.symm (Sum.inl (b,i)))} ∈ constructed600 (blockGeometry600 layout))
    (h₂ : {u,flip600 u (layout.symm (Sum.inl (b,j)))} ∈ constructed600 (blockGeometry600 layout))
    (h₃ : {flip600 u (layout.symm (Sum.inl (b,j))),
      flip600 (flip600 u (layout.symm (Sum.inl (b,j)))) (layout.symm (Sum.inl (b,i)))} ∈
        constructed600 (blockGeometry600 layout)) :
    let x := layout.symm (Sum.inl (b,i))
    let y := layout.symm (Sum.inl (b,j))
    let mark := fun w => (blockGeometry600 layout).marked w b
    mark u ∨ mark (flip600 u x) ∨ mark (flip600 u y) ∨ mark (flip600 (flip600 u y) x) := by
  dsimp only
  by_contra h
  push Not at h
  obtain ⟨hu,hi,hj,hp⟩ := h
  have hne : layout.symm (Sum.inl (b,i)) ≠ layout.symm (Sum.inl (b,j)) := fun he =>
    hij (congrArg Prod.snd (Sum.inl.inj (layout.symm.injective he)))
  exact constructed600_square_not_constant_card layout u _ _ hne h₁ h₂ h₃
    (congrArg Finset.card (active600_eq_when_block_unmarked layout u b i hu hi))
    (congrArg Finset.card (active600_eq_when_block_unmarked layout u b j hu hj))
    (congrArg Finset.card (active600_eq_when_block_unmarked layout _ b i hj hp))

theorem marked600_double_flip_not_marked {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (b : CodeBlock600 m)
    (i j : HammingCoordinate t) (hij : i ≠ j)
    (hu : (blockGeometry600 layout).marked u b) :
    ¬(blockGeometry600 layout).marked
      (flip600 (flip600 u (layout.symm (Sum.inl (b,i)))) (layout.symm (Sum.inl (b,j)))) b := by
  change hammingSyndrome (readBlock600 layout u b) = 0 at hu
  change hammingSyndrome (readBlock600 layout
    (flip600 (flip600 u (layout.symm (Sum.inl (b,i)))) (layout.symm (Sum.inl (b,j)))) b) ≠ 0
  rw [readBlock600_flip_inside, readBlock600_flip_inside, hammingSyndrome_flip,
    hammingSyndrome_flip, hu, zero_add]
  intro h
  have h' := congrArg (fun w : BinarySyndrome t => i.val + w) h
  rw [← add_assoc, binary_syndrome_add_self, zero_add, add_zero] at h'
  exact hij (Subtype.ext h'.symm)


theorem finite_distinct_hexagon_proper600 :
    ∀ (u : V600 3) (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      shortCubeProper u [a,b,c,a,b,c] := by
  unfold shortCubeProper
  decide +kernel

theorem embedded_hexagon_repeated_colors600 {d : ℕ}
    (u : V600 d) (a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    shortCubeHasDistinctRepeatedColors u [a,b,c,a,b,c] := by
  let S : Finset (Fin d) := {a,b,c}
  have hs : S.card = 3 := by
    have h₁ : a ∉ ({b,c} : Finset (Fin d)) := by simp [hab,hac]
    have h₂ : b ∉ ({c} : Finset (Fin d)) := by simp [hbc]
    simp only [S, Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂, Finset.card_singleton]
  let g := S.orderEmbOfFin hs
  have hr : Set.range g = (S : Set (Fin d)) := Finset.range_orderEmbOfFin S hs
  obtain ⟨i,hi⟩ : a ∈ Set.range g := by rw [hr]; simp [S]
  obtain ⟨j,hj⟩ : b ∈ Set.range g := by rw [hr]; simp [S]
  obtain ⟨k,hk⟩ : c ∈ Set.range g := by rw [hr]; simp [S]
  have hij : i ≠ j := fun h => hab (hi.symm.trans ((congrArg g h).trans hj))
  have hik : i ≠ k := fun h => hac (hi.symm.trans ((congrArg g h).trans hk))
  have hjk : j ≠ k := fun h => hbc (hj.symm.trans ((congrArg g h).trans hk))
  have hp := finite_distinct_hexagon_proper600 (restrictCubeWord g u) i j k hij hik hjk
  have hcol := repeated_colors_lift_from_restriction g u _
    (short_hexagon_has_distinct_repeated_colors _ i j k hp)
  simpa only [List.map_cons,List.map_nil,hi,hj,hk] using hcol

theorem stepTwo600_same_group_path_color {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (u : V600 d) (dirs : List (Fin d)) (k : Option (Fin m))
    (hgroups : ∀ i ∈ dirs, layoutGroup600 layout i = k)
    (b : CodeBlock600 m) (hb : b ∈ active600 (blockGeometry600 layout) u)
    (hstep : ∀ p : Fin dirs.length,
      stepTwo600 (blockGeometry600 layout) ((shortCubePath u dirs).getD p.val u) dirs[p.val]) :
    ∀ p : Fin dirs.length, signedCubeColor
      (groupMaskedWord600 layout ((shortCubePath u dirs).getD p.val u) k) dirs[p.val] = b.2.2 := by
  induction dirs generalizing u with
  | nil => exact fun p => Fin.elim0 p
  | cons i dirs ih =>
    have hi := hstep ⟨0,by simp⟩
    simp only [shortCubePath, List.scanl_cons, List.getD_cons_zero, List.getElem_cons_zero] at hi
    have hnext : b ∈ active600 (blockGeometry600 layout) (flip600 u i) := by
      rw [stepTwo600_active_eq layout u i hi]
      exact hb
    have hs (p : Fin dirs.length) :
        (shortCubePath (flip600 u i) dirs).getD p.val u =
          (shortCubePath (flip600 u i) dirs).getD p.val (flip600 u i) := by
      have hp : p.val < (shortCubePath (flip600 u i) dirs).length := by
        simp [shortCubePath,List.length_scanl]
      rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hp]
    have hstep' (p : Fin dirs.length) :=
      hstep p.succ
    have hc := ih (flip600 u i) (fun q hq => hgroups q (List.mem_cons_of_mem _ hq))
      hnext (fun p => by
        have he := hstep' p
        simp only [Fin.val_succ, shortCubePath, List.scanl_cons,
          List.getD_cons_succ, List.getElem_cons_succ] at he
        change stepTwo600 (blockGeometry600 layout)
          ((shortCubePath (flip600 u i) dirs).getD p.val u) dirs[p.val] at he
        rwa [hs p] at he)
    intro p
    refine Fin.cases ?_ (fun q => ?_) p
    · simp only [Fin.val_zero, shortCubePath, List.scanl_cons, List.getD_cons_zero,
        List.getElem_cons_zero]
      rw [← hgroups i (by simp)]
      exact (hi.2.2.2.2.2.2 b hb).1.symm
    · simp only [Fin.val_succ, shortCubePath, List.scanl_cons,
        List.getD_cons_succ, List.getElem_cons_succ]
      change signedCubeColor
        (groupMaskedWord600 layout ((shortCubePath (flip600 u i) dirs).getD q.val u) k) dirs[q.val] = b.2.2
      rw [hs q]
      exact hc q


theorem cubeHexagon600_steps {d : ℕ} (u : V600 d) (x y z : Fin d)
    (P : V600 d → Fin d → Prop)
    (h₀ : P (flip600 u x) y)
    (h₁ : P (flip600 (flip600 u x) y) x)
    (h₂ : P (flip600 u y) z)
    (h₃ : P (flip600 (flip600 u y) z) y)
    (h₄ : P (flip600 u z) x)
    (h₅ : P (flip600 (flip600 u z) x) z)
    (p : Fin ([y,x,z,y,x,z] : List (Fin d)).length) :
    P ((shortCubePath (flip600 u x) [y,x,z,y,x,z]).getD p.val (flip600 u x))
      [y,x,z,y,x,z][p.val] := by
  have hback (a c : Fin d) : flip600 (flip600 (flip600 u a) c) a = flip600 u c := by
    rw [flip600_commute (flip600 u a) c a, flip600_twice]
  change Fin 6 at p
  fin_cases p <;>
    simp only [shortCubePath, List.scanl_cons, List.scanl_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.getElem_cons_zero, List.getElem_cons_succ, hback]
  all_goals first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅

theorem constructed600_no_three_free_coords_in_block {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (V : V600 d → Prop) (S : Set (Fin d)) (base : V600 d) (hb : V base)
    (hflip : ∀ u, V u → ∀ i ∈ S, V (flip600 u i))
    (hedge : ∀ u, V u → ∀ i ∈ S, {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (b : CodeBlock600 m) (i j k : HammingCoordinate t)
    (hi : layout.symm (Sum.inl (b,i)) ∈ S) (hj : layout.symm (Sum.inl (b,j)) ∈ S)
    (hk : layout.symm (Sum.inl (b,k)) ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    False := by
  let x := layout.symm (Sum.inl (b,i))
  let y := layout.symm (Sum.inl (b,j))
  let z := layout.symm (Sum.inl (b,k))
  let data := blockGeometry600 layout
  have ⟨u,hu,hm⟩ : ∃ u, V u ∧ data.marked u b := by
    have h := constructed600_square_has_mark layout base b i j hij
      (hedge base hb x hi) (hedge base hb y hj) (hedge _ (hflip base hb y hj) x hi)
    dsimp only at h
    rcases h with h | h | h | h
    · exact ⟨base,hb,h⟩
    · exact ⟨_,hflip base hb x hi,h⟩
    · exact ⟨_,hflip base hb y hj,h⟩
    · exact ⟨_,hflip _ (hflip base hb y hj) x hi,h⟩
  have hVx := hflip u hu x hi
  have hVy := hflip u hu y hj
  have hVz := hflip u hu z hk
  have hVxy := hflip _ hVx y hj
  have hVyz := hflip _ hVy z hk
  have hVzx := hflip _ hVz x hi
  have hMx := marked600_flip_not_marked layout u b i hm
  have hMy := marked600_flip_not_marked layout u b j hm
  have hMz := marked600_flip_not_marked layout u b k hm
  have hMxy := marked600_double_flip_not_marked layout u b i j hij hm
  have hMyz := marked600_double_flip_not_marked layout u b j k hjk hm
  have hMzx := marked600_double_flip_not_marked layout u b k i hik.symm hm
  have hback (a c : Fin d) : flip600 (flip600 (flip600 u a) c) a = flip600 u c := by
    rw [flip600_commute (flip600 u a) c a, flip600_twice]
  have hs (v : V600 d) (hv : V v) (a : HammingCoordinate t)
      (ha : layout.symm (Sum.inl (b,a)) ∈ S) (hm₁ : ¬data.marked v b)
      (hm₂ : ¬data.marked (flip600 v (layout.symm (Sum.inl (b,a)))) b) :
      stepTwo600 data v (layout.symm (Sum.inl (b,a))) :=
    stepTwo600_of_constructed_flip_of_card_eq layout v _ (hedge v hv _ ha)
      (congrArg Finset.card (active600_eq_when_block_unmarked layout v b a hm₁ hm₂))
  have e₀ : stepTwo600 data (flip600 u x) y := hs _ hVx j hj hMx hMxy
  have e₁ : stepTwo600 data (flip600 (flip600 u x) y) x :=
    hs _ hVxy i hi hMxy (by change ¬data.marked (flip600 (flip600 (flip600 u x) y) x) b; rw [hback]; exact hMy)
  have e₂ : stepTwo600 data (flip600 u y) z := hs _ hVy k hk hMy hMyz
  have e₃ : stepTwo600 data (flip600 (flip600 u y) z) y :=
    hs _ hVyz j hj hMyz (by change ¬data.marked (flip600 (flip600 (flip600 u y) z) y) b; rw [hback]; exact hMz)
  have e₄ : stepTwo600 data (flip600 u z) x := hs _ hVz i hi hMz hMzx
  have e₅ : stepTwo600 data (flip600 (flip600 u z) x) z :=
    hs _ hVzx k hk hMzx (by change ¬data.marked (flip600 (flip600 (flip600 u z) x) z) b; rw [hback]; exact hMx)
  let dirs := [y,x,z,y,x,z]
  have hsteps (p : Fin dirs.length) :
      stepTwo600 data ((shortCubePath (flip600 u x) dirs).getD p.val (flip600 u x)) dirs[p.val] := by
    exact cubeHexagon600_steps u x y z (stepTwo600 data) e₀ e₁ e₂ e₃ e₄ e₅ p
  obtain ⟨block,hblock⟩ := Finset.card_pos.mp e₀.2.2.2.1
  have hgroups (w : Fin d) (hw : w ∈ dirs) : layoutGroup600 layout w = some b.1 := by
    have h : w = x ∨ w = y ∨ w = z := by
      dsimp only [dirs] at hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      tauto
    rcases h with rfl | rfl | rfl <;> simp [x,y,z,layoutGroup600]
  have hmasked (v : V600 d) (w : Fin d) (hw : w ∈ dirs) :
      groupMaskedWord600 layout (flip600 v w) (some b.1) =
        flip600 (groupMaskedWord600 layout v (some b.1)) w :=
    groupMaskedWord600_flip_same layout v _ w (hgroups w hw)
  let mask (v : V600 d) := groupMaskedWord600 layout v (some b.1)
  have hmap (v : V600 d) (ds : List (Fin d)) (hds : ∀ w ∈ ds, w ∈ dirs) :
      (shortCubePath v ds).map mask = shortCubePath (mask v) ds := by
    induction ds generalizing v with
    | nil => rfl
    | cons w ds ih =>
      simp only [shortCubePath, List.scanl_cons, List.map_cons]
      change mask v :: (shortCubePath (flip600 v w) ds).map mask =
        mask v :: shortCubePath (flip600 (mask v) w) ds
      rw [ih _ (fun j hj => hds j (List.mem_cons_of_mem _ hj))]
      rw [show mask (flip600 v w) = flip600 (mask v) w from hmasked v w (hds _ (by simp))]
  have hxyz {a c : HammingCoordinate t} (hn : a ≠ c) :
      layout.symm (Sum.inl (b,a)) ≠ layout.symm (Sum.inl (b,c)) := fun he =>
    hn (congrArg Prod.snd (Sum.inl.inj (layout.symm.injective he)))
  obtain ⟨p,q,_,hne⟩ := embedded_hexagon_repeated_colors600 (mask (flip600 u x)) y x z
    (hxyz hij.symm) (hxyz hjk) (hxyz hik)
  have hp := stepTwo600_same_group_path_color layout (flip600 u x) dirs (some b.1)
    hgroups block hblock hsteps p
  have hq := stepTwo600_same_group_path_color layout (flip600 u x) dirs (some b.1)
    hgroups block hblock hsteps q
  have hp' : signedCubeColor ((shortCubePath (mask (flip600 u x)) dirs).getD p.val
      (mask (flip600 u x))) dirs[p.val] = block.2.2 := by
    rw [← hmap (flip600 u x) dirs (fun _ hh => hh),List.getD_map]
    exact hp
  have hq' : signedCubeColor ((shortCubePath (mask (flip600 u x)) dirs).getD q.val
      (mask (flip600 u x))) dirs[q.val] = block.2.2 := by
    rw [← hmap (flip600 u x) dirs (fun _ hh => hh),List.getD_map]
    exact hq
  exact hne (hp'.trans hq'.symm)


theorem block600_mark_of_card_increase {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (h : (active600 (blockGeometry600 layout) u).card <
      (active600 (blockGeometry600 layout) (flip600 u i)).card) :
    ∃ b j, layout i = Sum.inl (b,j) ∧
      (blockGeometry600 layout).marked (flip600 u i) b := by
  by_contra hn
  push Not at hn
  have hsub : active600 (blockGeometry600 layout) (flip600 u i) ⊆
      active600 (blockGeometry600 layout) u := by
    intro b hb
    rw [active600_mem] at hb ⊢
    by_cases he : ∃ j, layout i = Sum.inl (b,j)
    · obtain ⟨j,hj⟩ := he
      exact (hn b j hj hb).elim
    · change hammingSyndrome (readBlock600 layout (flip600 u i) b) = 0 at hb
      rw [readBlock600_flip_outside layout u i b (fun j hj => he ⟨j,hj⟩)] at hb
      exact hb
  exact (not_le_of_gt h) (Finset.card_le_card hsub)

theorem block600_increasing_direction_unique {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (V : V600 d → Prop) (S : Set (Fin d)) (u : V600 d) (hu : V u)
    (hflip : ∀ u, V u → ∀ i ∈ S, V (flip600 u i))
    (hedge : ∀ u, V u → ∀ i ∈ S, {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (hg : layoutGroup600 layout i = layoutGroup600 layout j)
    (hci : (active600 (blockGeometry600 layout) u).card <
      (active600 (blockGeometry600 layout) (flip600 u i)).card)
    (hcj : (active600 (blockGeometry600 layout) u).card <
      (active600 (blockGeometry600 layout) (flip600 u j)).card) : i = j := by
  obtain ⟨b,k,hik,hb⟩ := block600_mark_of_card_increase layout u i hci
  obtain ⟨c,l,hjl,hc⟩ := block600_mark_of_card_increase layout u j hcj
  have hij : i = layout.symm (Sum.inl (b,k)) := layout.injective (hik.trans (layout.apply_symm_apply _).symm)
  have hjj : j = layout.symm (Sum.inl (c,l)) := layout.injective (hjl.trans (layout.apply_symm_apply _).symm)
  have hbc : b.1 = c.1 := by simpa [layoutGroup600,hik,hjl] using hg
  subst i j
  have e := constructed600_no_two_free_blocks_same_group layout V S u hu hflip hedge b c k l hi hj hbc
  subst c
  have hnone : ¬(blockGeometry600 layout).marked u b := fun h =>
    marked600_flip_not_marked layout u b k h hb
  obtain ⟨p,_,huniq⟩ := unmarked_readBlock600_flip_to_marked layout u b hnone
  rw [huniq k hb,huniq l hc]

theorem block600_one_none_direction {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (V : V600 d → Prop) (S : Set (Fin d)) (u : V600 d) (hu : V u)
    (hflip : ∀ u, V u → ∀ i ∈ S, V (flip600 u i))
    (hedge : ∀ u, V u → ∀ i ∈ S, {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (i j : Fin d) (hi : i ∈ S) (hj : j ∈ S)
    (hgi : layoutGroup600 layout i = none) (hgj : layoutGroup600 layout j = none) : i = j := by
  have hunch (v : V600 d) (k : Fin d) (hk : layoutGroup600 layout k = none) :
      active600 (blockGeometry600 layout) (flip600 v k) =
        active600 (blockGeometry600 layout) v := by
    ext b
    simp only [active600_mem]
    exact (blockGeometry600_locality layout v k b (by
      change some b.1 ≠ layoutGroup600 layout k
      rw [hk]
      exact Option.some_ne_none _)).symm
  by_contra hne
  exact constructed600_square_not_constant_card layout u i j hne
    (hedge u hu i hi) (hedge u hu j hj) (hedge _ (hflip u hu j hj) i hi)
    (congrArg Finset.card (hunch u i hgi)) (congrArg Finset.card (hunch u j hgj))
    (congrArg Finset.card (hunch (flip600 u j) i hgi))


theorem minimal600_mark_avoids_free_group {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (u : V600 d) (i : Fin d)
    (hedge : {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (hmin : (active600 (blockGeometry600 layout) u).card ≤
      (active600 (blockGeometry600 layout) (flip600 u i)).card)
    (b : CodeBlock600 m) (hb : (blockGeometry600 layout).marked u b) :
    some b.1 ≠ layoutGroup600 layout i := by
  intro hg
  let data := blockGeometry600 layout
  have hbu := (active600_mem data u b).mpr hb
  have hbv : b ∉ active600 data (flip600 u i) := fun hv =>
    constructed600_common_mark_group_fixed layout u i b hedge hb
      ((active600_mem data (flip600 u i) b).mp hv) hg
  have hsub : active600 data (flip600 u i) ⊆ active600 data u := by
    intro c hc
    obtain ⟨v,hloc⟩ := blockGeometry600_flip_changes_at_most_one_block layout u i
    have hv : some b = v := by
      by_contra h
      exact hbv ((active600_mem _ _ b).mpr ((hloc b h).mp hb))
    by_cases hcb : c = b
    · exact hcb ▸ hbu
    · have he : some c ≠ v := by rw [← hv]; exact fun h => hcb (Option.some.inj h)
      exact (active600_mem _ _ c).mpr ((hloc c he).mpr ((active600_mem _ _ c).mp hc))
  have heq := Finset.eq_of_subset_of_card_le hsub hmin
  exact hbv (heq ▸ hbu)

theorem block600_group_at_most_two {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s)
    (V : V600 d → Prop) (S : Finset (Fin d)) (u : V600 d) (hu : V u)
    (hflip : ∀ u, V u → ∀ i ∈ (S : Set (Fin d)), V (flip600 u i))
    (hedge : ∀ u, V u → ∀ i ∈ (S : Set (Fin d)), {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (p : Fin m) : (S.filter (fun i => layoutGroup600 layout i = some p)).card ≤ 2 := by
  by_contra h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge h)
  have coord (a : Fin d) (ha : a ∈ S.filter (fun i => layoutGroup600 layout i = some p)) :
      ∃ b l, a = layout.symm (Sum.inl (b,l)) ∧ b.1 = p ∧ a ∈ S := by
    obtain ⟨ha,hga⟩ := Finset.mem_filter.mp ha
    cases hl : layout a with
    | inr r => simp [layoutGroup600,hl] at hga
    | inl q =>
      exact ⟨q.1,q.2,layout.injective (hl.trans (layout.apply_symm_apply _).symm),
        by simpa [layoutGroup600,hl] using hga,ha⟩
  obtain ⟨b,x,rfl,hb,hi⟩ := coord i hi
  obtain ⟨c,y,rfl,hc,hj⟩ := coord j hj
  obtain ⟨e,z,rfl,he,hk⟩ := coord k hk
  have hbc := constructed600_no_two_free_blocks_same_group layout V S u hu hflip hedge b c x y hi hj
    (hb.trans hc.symm)
  have hbe := constructed600_no_two_free_blocks_same_group layout V S u hu hflip hedge b e x z hi hk
    (hb.trans he.symm)
  subst c e
  exact constructed600_no_three_free_coords_in_block layout V S u hu hflip hedge b x y z hi hj hk
    (fun h => hij (by rw [h])) (fun h => hik (by rw [h])) (fun h => hjk (by rw [h]))


theorem maximal600_mark_exists_in_group {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (V : V600 d → Prop)
    (hpatch : ∀ x y, V x → V y → ∀ g : Fin m,
      V (fun i => if layoutGroup600 layout i = some g then y i else x i))
    (w : V600 d) (hw : V w)
    (hmax : ∀ x, V x → (active600 (blockGeometry600 layout) x).card ≤
      (active600 (blockGeometry600 layout) w).card)
    (v : V600 d) (hv : V v) (b : CodeBlock600 m)
    (hb : (blockGeometry600 layout).marked v b) :
    ∃ c ∈ active600 (blockGeometry600 layout) w, c.1 = b.1 := by
  classical
  by_contra hn
  push Not at hn
  let data := blockGeometry600 layout
  let z : V600 d := fun i => if layoutGroup600 layout i = some b.1 then v i else w i
  have hread (c : CodeBlock600 m) :
      readBlock600 layout z c = if c.1 = b.1 then readBlock600 layout v c
        else readBlock600 layout w c := by
    funext j
    by_cases he : c.1 = b.1 <;>
      simp [readBlock600,z,layoutGroup600,he]
  have hz : b ∈ active600 data z := by
    rw [active600_mem]
    change hammingSyndrome (readBlock600 layout z b) = 0
    rw [hread, ite_eq_left rfl]
    exact hb
  have hsub : insert b (active600 data w) ⊆ active600 data z := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hz
    · rw [active600_mem] at hc ⊢
      change hammingSyndrome (readBlock600 layout z c) = 0
      rw [hread, ite_eq_right (hn c ((active600_mem _ _ c).mpr hc))]
      exact hc
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun hin => hn b hin rfl)] at hcard
  change (active600 data w).card + 1 ≤ (active600 data z).card at hcard
  have hzmax := hmax z (hpatch w v hw hv b.1)
  change (active600 data z).card ≤ (active600 data w).card at hzmax
  omega


theorem constructed600_face_card_lt {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (V : V600 d → Prop) (S : Finset (Fin d))
    (hS : S.Nonempty) (hV : ∃ u, V u)
    (hflip : ∀ u, V u → ∀ i ∈ (S : Set (Fin d)), V (flip600 u i))
    (hedge : ∀ u, V u → ∀ i ∈ (S : Set (Fin d)), {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout))
    (hpatch : ∀ x y, V x → V y → ∀ g : Fin m,
      V (fun i => if layoutGroup600 layout i = some g then y i else x i)) :
    S.card < m := by
  classical
  let data := blockGeometry600 layout
  let count (u : V600 d) := (active600 data u).card
  let vertices := Finset.univ.filter V
  have hv : vertices.Nonempty := by
    obtain ⟨u,hu⟩ := hV
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image vertices count hv
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image vertices count hv
  have huV := (Finset.mem_filter.mp hu).2
  have hwV := (Finset.mem_filter.mp hw).2
  let group := layoutGroup600 layout
  let markedGroups := (active600 data w).image (fun b => some b.1)
  have hmaxV (v : V600 d) (hv : V v) : count v ≤ count w :=
    hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  have hbelow : markedGroups.card < m := by
    obtain ⟨i,hi⟩ := hS
    have hr := (constructed600_vertices_good_below_top data (hedge w hwV i hi) w (by simp)).2
    exact Finset.card_image_le.trans_lt hr
  have hminFlip (i : Fin d) (hi : i ∈ S) : count u ≤ count (flip600 u i) :=
    hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hflip u huV i hi⟩)
  have hmaxMark (v : V600 d) (hv : V v) (b : CodeBlock600 m) (hb : data.marked v b) :
      some b.1 ∈ markedGroups := by
    obtain ⟨c,hc,hcb⟩ := maximal600_mark_exists_in_group layout V hpatch w hwV hmaxV v hv b hb
    exact Finset.mem_image.mpr ⟨c,hc,congrArg some hcb⟩
  have hincGroup (i : Fin d) (hi : i ∈ S) (hiinc : count u < count (flip600 u i)) :
      group i ∈ markedGroups := by
    obtain ⟨b,j,hj,hb⟩ := block600_mark_of_card_increase layout u i hiinc
    have hg : group i = some b.1 := by simp [group,layoutGroup600,hj]
    rw [hg]
    exact hmaxMark _ (hflip u huV i hi) b hb
  have hincInj : ∀ i ∈ S, ∀ j ∈ S, count u < count (flip600 u i) →
      count u < count (flip600 u j) → group i = group j → i = j :=
    fun i hi j hj hii hji hg =>
      block600_increasing_direction_unique layout V S u huV hflip hedge i j hi hj hg hii hji
  by_cases hflat : ∃ i ∈ S, count (flip600 u i) = count u
  · obtain ⟨i,hi,hif⟩ := hflat
    let k := group i
    let outside := S.filter fun j => group j ≠ k
    let inside := S.filter fun j => group j = k
    let outsideGroups := outside.image group
    have houtInc (j : Fin d) (hj : j ∈ outside) : count u < count (flip600 u j) := by
      obtain ⟨hjS,hjk⟩ := Finset.mem_filter.mp hj
      have hminj := hminFlip j hjS
      by_contra hn
      have hjeq : count (flip600 u j) = count u := by omega
      exact constructed600_cross_square_card_obstruction layout u j i hjk
        (hedge u huV j hjS) (hedge u huV i hi) hjeq hif (hedge _ (hflip u huV i hi) j hjS)
    have houtCard : outsideGroups.card = outside.card := by
      apply Finset.card_image_of_injOn
      intro j hj l hl he
      exact hincInj j (Finset.mem_filter.mp hj).1 l (Finset.mem_filter.mp hl).1
        (houtInc j hj) (houtInc l hl) he
    have houtSub : outsideGroups ⊆ markedGroups := by
      intro g hg
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      exact hincGroup j (Finset.mem_filter.mp hj).1 (houtInc j hj)
    have hsplit : outside.card + inside.card = S.card := by
      simpa only [Nat.add_comm] using
        (Finset.card_filter_add_card_filter_not (s := S) (p := fun j => group j = k))
    have hstep := stepTwo600_of_constructed_flip_of_card_eq layout u i (hedge u huV i hi) hif
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hstep.2.2.2.1
    have hbf (j : Fin d) (hj : j ∈ S) : some b.1 ≠ group j :=
      minimal600_mark_avoids_free_group layout u j (hedge u huV j hj) (hminFlip j hj)
        b ((active600_mem data u b).mp hb)
    have hbout : some b.1 ∉ outsideGroups := by
      intro he
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp he
      exact hbf j (Finset.mem_filter.mp hj).1 he.symm
    have hkout : k ∉ outsideGroups := by
      intro he
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hj).2 he
    have hkb : some b.1 ≠ k := hbf i hi
    have hbmark : some b.1 ∈ markedGroups := hmaxMark u huV b ((active600_mem data u b).mp hb)
    by_cases hins : inside.card ≤ 1
    · have hle := Finset.card_le_card (Finset.insert_subset hbmark houtSub)
      rw [Finset.card_insert_of_notMem hbout,houtCard] at hle
      omega
    · obtain ⟨j,l,hj,hl,hjl⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < inside.card)
      have hjS := (Finset.mem_filter.mp hj).1
      have hlS := (Finset.mem_filter.mp hl).1
      have hjg := (Finset.mem_filter.mp hj).2
      have hlg := (Finset.mem_filter.mp hl).2
      have hkNone : k ≠ none := fun hn => hjl
        (block600_one_none_direction layout V S u huV hflip hedge j l hjS hlS
          (hjg.trans hn) (hlg.trans hn))
      obtain ⟨p,hkp⟩ : ∃ p, k = some p := by
        cases hk : k with
        | none => exact (hkNone hk).elim
        | some p => exact ⟨p,rfl⟩
      have hbound : inside.card ≤ 2 := by
        change (S.filter fun a => group a = k).card ≤ 2
        rw [hkp]
        exact block600_group_at_most_two layout V S u huV hflip hedge p
      have hcoord (a : Fin d) (ha : group a = k) :
          ∃ c z, a = layout.symm (Sum.inl (c,z)) ∧ c.1 = p := by
        rw [hkp] at ha
        cases hh : layout a with
        | inr q => simp [group,layoutGroup600,hh] at ha
        | inl q =>
          exact ⟨q.1,q.2,layout.injective (hh.trans (layout.apply_symm_apply _).symm),
            by simpa [group,layoutGroup600,hh] using ha⟩
      obtain ⟨c,x,rfl,hcp⟩ := hcoord j hjg
      obtain ⟨e,y,rfl,hep⟩ := hcoord l hlg
      have hce := constructed600_no_two_free_blocks_same_group layout V S u huV hflip hedge c e x y hjS hlS
        (hcp.trans hep.symm)
      subst e
      have hxy : x ≠ y := fun h => hjl (by rw [h])
      have hmark := constructed600_square_has_mark layout u c x y hxy
        (hedge u huV _ hjS) (hedge u huV _ hlS) (hedge _ (hflip u huV _ hlS) _ hjS)
      have hmarked : some c.1 ∈ markedGroups := by
        dsimp only at hmark
        rcases hmark with h | h | h | h
        · exact hmaxMark u huV c h
        · exact hmaxMark _ (hflip u huV _ hjS) c h
        · exact hmaxMark _ (hflip u huV _ hlS) c h
        · exact hmaxMark _ (hflip _ (hflip u huV _ hlS) _ hjS) c h
      have hkm : k ∈ markedGroups := by rwa [hkp,← hcp]
      have hnot : some b.1 ∉ insert k outsideGroups := by simp [hkb,hbout]
      have hle := Finset.card_le_card (Finset.insert_subset hbmark (Finset.insert_subset hkm houtSub))
      rw [Finset.card_insert_of_notMem hnot,Finset.card_insert_of_notMem hkout,houtCard] at hle
      omega
  · have hinc (i : Fin d) (hi : i ∈ S) : count u < count (flip600 u i) := by
      have h := hminFlip i hi
      have he : count (flip600 u i) ≠ count u := fun h => hflat ⟨i,hi,h⟩
      omega
    have hsub : S.image group ⊆ markedGroups := by
      intro g hg
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
      exact hincGroup i hi (hinc i hi)
    have heq : (S.image group).card = S.card :=
      Finset.card_image_of_injOn (fun i hi j hj he => hincInj i hi j hj (hinc i hi) (hinc j hj) he)
    exact (heq ▸ Finset.card_le_card hsub).trans_lt hbelow


theorem constructed600_subcube_free {m d t s : ℕ}
    (layout : Fin d ≃ BlockCoordinate600 m t s) (hm : 2 ≤ m) :
    ∀ c ∈ subs600 d m, ¬c ⊆ constructed600 (blockGeometry600 layout) := by
  classical
  intro c hc hsub
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨_,hf,hcube⟩ := Finset.mem_filter.mp hf
  obtain ⟨g,hdir⟩ := cube600_copy_has_fixed_directions f hf hcube
  let S := Finset.univ.map g
  have hSr : ∀ i, i ∈ S ↔ i ∈ Set.range g := by
    intro i
    simp [S,Finset.mem_map,Set.mem_range]
  have hS : S.Nonempty := ⟨g ⟨0,by omega⟩, (hSr _).mpr ⟨_,rfl⟩⟩
  have hV : ∃ u, u ∈ Set.range f := ⟨f (fun _ => false),⟨_,rfl⟩⟩
  have hflip (u : V600 d) (hu : u ∈ Set.range f) (i : Fin d) (hi : i ∈ (S : Set (Fin d))) :
      flip600 u i ∈ Set.range f := by
    obtain ⟨v,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := (hSr i).mp hi
    exact ⟨flip600 v j,hdir v j⟩
  have hedge (u : V600 d) (hu : u ∈ Set.range f) (i : Fin d) (hi : i ∈ (S : Set (Fin d))) :
      {u,flip600 u i} ∈ constructed600 (blockGeometry600 layout) := by
    apply hsub
    apply (cube600_copy_eq_induced_on_range f hf hcube _).mpr
    refine ⟨cube600_pair_flip u i,fun v hv => ?_⟩
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hv :
      v = u ∨ v = flip600 u i) with rfl | rfl
    · exact hu
    · exact hflip u hu i hi
  have hpatch (x y : V600 d) (hx : x ∈ Set.range f) (hy : y ∈ Set.range f) (p : Fin m) :
      (fun i => if layoutGroup600 layout i = some p then y i else x i) ∈ Set.range f := by
    rw [cube600_fixed_directions_range f g hdir] at hx hy ⊢
    intro j hj
    change (if layoutGroup600 layout j = some p then y j else x j) = _
    split
    · exact hy j hj
    · exact hx j hj
  have hlt := constructed600_face_card_lt layout (· ∈ Set.range f) S hS hV hflip hedge hpatch
  simp [S] at hlt

theorem wishpool_solution : wishpool_target_prop :=
  saturation_upper_of_construction600
    (fun _ _ _ _ layout hm => constructed600_subcube_free layout hm)
    (fun _ _ _ _ layout hm => constructed600_zero_edge_blocked layout hm)
