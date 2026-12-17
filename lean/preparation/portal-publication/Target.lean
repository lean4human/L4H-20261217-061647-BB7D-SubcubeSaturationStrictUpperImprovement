import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

abbrev V600 (d : ℕ) := Fin d → Bool
abbrev G600 (d : ℕ) := Finset (Finset (V600 d))

def cube600 (d : ℕ) : G600 d :=
  Finset.univ.biUnion fun u : V600 d =>
    (Finset.univ.filter fun v : V600 d =>
      (Finset.univ.filter fun i => u i ≠ v i).card = 1).image fun v => {u,v}

def sat600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (F : Finset α) : Prop :=
  F ⊆ E ∧ (∀ c ∈ C, ¬ c ⊆ F) ∧
    ∀ e ∈ E, e ∉ F → ∃ c ∈ C, c ⊆ insert e F

def exact600 {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (r : ℕ) : Prop :=
  (∃ F, sat600 E C F ∧ F.card = r) ∧ ∀ F, sat600 E C F → r ≤ F.card

def copy600 {m d : ℕ} (f : V600 m → V600 d) : G600 d :=
  (cube600 m).image fun e => e.image f

def subs600 (d m : ℕ) : Finset (G600 d) :=
  (Finset.univ.filter fun f : V600 m → V600 d =>
    (∀ i j, f i = f j → i = j) ∧ copy600 f ⊆ cube600 d).image copy600

def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    ∃ F, sat600 (cube600 d) (subs600 d m) F ∧
      (F.card : ℝ) ≤ (72 * (m : ℝ)^2 - δ) * 2^d