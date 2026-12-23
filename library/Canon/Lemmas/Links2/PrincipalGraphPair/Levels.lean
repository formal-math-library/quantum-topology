import Canon.Published2.PrincipalGraphPair.Basic

/-!
# Pairs of principal graphs with tables of depths

For explicit graphs the conditions on a pair of principal graphs are decidable once the depths of
the vertices are known.

## Main results

* `Published2.PrincipalGraphPair.ofLevel`: a pair from two graphs, their depths and the duality.
-/

namespace Published2.PrincipalGraphPair

open Published2.PointedGraph

variable {V W : Type}

/-- The pair of the graphs `G` and `H`, whose vertices have the depths `l` and `m`, with the duality
`dual`. -/
def ofLevel (G : PointedGraph V) (H : PointedGraph W) {l : V → ℕ} {m : W → ℕ} (hG : IsLevel G l)
    (hH : IsLevel H m) (dual : V ⊕ W → V ⊕ W) (dual_dual : ∀ x, dual (dual x) = x)
    (level_dual : ∀ x, Sum.elim l m (dual x) = Sum.elim l m x)
    (isLeft_dual : ∀ v, (dual (.inl v)).isLeft ↔ Even (l v))
    (isRight_dual : ∀ w, (dual (.inr w)).isRight ↔ Even (m w)) : PrincipalGraphPair V W where
  principal := G
  dualPrincipal := H
  isConnected_principal := hG.isConnected
  isConnected_dualPrincipal := hH.isConnected
  depth_ne_principal _ _ := hG.depth_ne
  depth_ne_dualPrincipal _ _ := hH.depth_ne
  dual := dual
  dual_dual := dual_dual
  depth_dual x := by
    have key (y : V ⊕ W) : Sum.elim (depth G) (depth H) y = (Sum.elim l m y : ℕ) :=
      y.rec hG.depth_eq hH.depth_eq
    rw [key, key, level_dual]
  isLeft_dual_inl v := by rw [hG.mem_evenVertices, isLeft_dual]
  isRight_dual_inr w := by rw [hH.mem_evenVertices, isRight_dual]

end Published2.PrincipalGraphPair
