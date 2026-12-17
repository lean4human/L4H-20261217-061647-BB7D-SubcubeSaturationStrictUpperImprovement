# Can the leading coefficient in the upper bound for subcube saturation be improved?

## Original statement

For every fixed $m\ge 2$, do there exist a real $\delta>0$ and a natural number $D$ such that for every $d\ge D$, some saturated graph has at most $(72m^2-\delta)2^d$ edges?

## Source or original work

Jon Noel posted the question in Open Problem Garden. The discussion credits Morrison, Noel and Scott with the upper bound. The problem leaves the size of the improvement open.

## Definitions and assumptions

For a finite simple graph with edge set $E$, a spanning edge set $F$ is saturated for a family $\mathcal C$ of forbidden edge sets if it contains none of them but adding any one missing host edge creates one. Write $\operatorname{sat}$ for the fewest edges in such an $F$. The cube $Q_d$ has binary words of length $d$ as vertices and edges between words differing in exactly one coordinate. Take all edge sets of copies of $Q_m$ in $Q_d$ as $\mathcal C$. A copy is an injective map of vertices that preserves edges.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Saturation in the Hypercube

https://web.archive.org/web/20260615233059id_/https://openproblemgarden.org/op/saturation_in_the_hypercube

File SHA-256: aedef6b6262ed8bf21410e315ec896aab5bf647105d0ead0f8c8cd32c9a0b50d

Open Problem Garden, node 60002, Problem, improving the upper bound

Improve the upper and lower bounds on $ \text{sat}(Q_d,Q_m) $ for fixed $ m $ and large $ d $.
