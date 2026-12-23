import Canon.Cluster.DonaldsonThomas
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.FlipReach

/-!
# Exponents after a flip and tropical mutations

The proofs about bracelets on triangulated surfaces change an exponent at a flip by
`Canon.TriangleGluing.flipExponent`, which counts corners. The official rule is the tropical cluster
Poisson mutation `Cluster.tropicalXMutation`, which uses a skew-symmetric matrix. The two rules
agree for the matrix of adjacencies unless two edges follow each other in both orders. On a surface
whose marked points all lie on the boundary this never happens.

## Main results

* `Published3.Links.flipExponent_eq_add`: the difference of the two rules.
* `Published3.Links.flipExponent_eq_tropicalXMutation_iff`: when they agree.
* `Published3.Links.flipExponent_eq_tropicalXMutation`: they agree without punctures.
-/

namespace Published3.Links

open Canon Canon.TriangleGluing

variable {E F : Type*} [DecidableEq E] (G : TriangleGluing E F)

/-- Adding the positive part of `x` for `a` corners and the negative part for `b` corners is the
tropical rule for `a - b`, up to a multiple of `x`. -/
private theorem mul_max_add_mul_min (a b x : ℤ) :
    a * max 0 x + b * min 0 x = -((a - b) * min 0 (-Int.sign (a - b) * x)) + min a b * x := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg (sub_neg.2 h), min_eq_left h.le, neg_neg, one_mul]
    linear_combination a * max_add_min 0 x
  · rw [sub_self, zero_mul, neg_zero, zero_add, min_self]
    linear_combination a * max_add_min 0 x
  · rw [Int.sign_eq_one_of_pos (sub_pos.2 h), min_eq_right h.le, neg_one_mul,
      ← neg_zero, min_neg_neg, neg_zero]
    linear_combination b * max_add_min 0 x

/-- The exponent after a flip at `i` is given by the tropical mutation for the matrix of
adjacencies, plus the exponent of `i` for each of the pairs of opposite corners of the two edges. -/
theorem flipExponent_eq_add (i : E) (x : E → ℤ) {j : E} (hji : j ≠ i) :
    G.flipExponent i x j = Cluster.tropicalXMutation G.skewAdjacency.transpose i x j +
      min (G.cornerCount i j) (G.cornerCount j i) * x i := by
  rw [flipExponent, if_neg hji, Cluster.tropicalXMutation, if_neg hji, Matrix.transpose_apply,
    skewAdjacency, Matrix.of_apply, add_assoc, mul_max_add_mul_min, Nat.cast_min]
  ring

/-- **Exponents after a flip.** For a fixed edge `i`, the two rules agree on all exponents exactly
when no edge both follows and precedes `i` in corners of the triangles. -/
theorem flipExponent_eq_tropicalXMutation_iff (i : E) :
    G.flipExponent i = Cluster.tropicalXMutation G.skewAdjacency.transpose i ↔
      ∀ j, j ≠ i → G.cornerCount i j = 0 ∨ G.cornerCount j i = 0 := by
  constructor
  · intro h j hji
    have := flipExponent_eq_add G i (fun _ => 1) hji
    rw [h, left_eq_add, mul_one, Nat.cast_eq_zero] at this
    omega
  · intro h
    funext x j
    by_cases hji : j = i
    · rw [flipExponent, if_pos hji, Cluster.tropicalXMutation, if_pos hji]
    · rw [flipExponent_eq_add G i x hji, Nat.min_eq_zero_iff.2 (h j hji), Nat.cast_zero, zero_mul,
        add_zero]

/-- **Exponents after a flip without punctures.** If no corner comes back to itself when one turns
about its vertex, so that every marked point lies on the boundary, then the exponent after a flip at
an interior edge is given by the official tropical mutation for the matrix of adjacencies. -/
theorem flipExponent_eq_tropicalXMutation [Fintype E] [Finite F]
    (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k) {i : E} (hi : i ∈ G.interiorEdges) :
    G.flipExponent i = Cluster.tropicalXMutation G.skewAdjacency.transpose i := by
  funext x j
  by_cases hji : j = i
  · rw [flipExponent, if_pos hji, Cluster.tropicalXMutation, if_pos hji]
  · have hb : G.clusterExchangeMatrix j ⟨i, hi⟩ = G.skewAdjacency i j := by
      simp [clusterExchangeMatrix, skewAdjacency]
    rw [flipExponent_eq hG hi hji, hb, add_assoc, mul_max_add_mul_min, Cluster.tropicalXMutation,
      if_neg hji, Matrix.transpose_apply]
    have h1 : max 0 (G.skewAdjacency i j) - max 0 (-G.skewAdjacency i j) = G.skewAdjacency i j := by
      omega
    have h2 : min (max 0 (G.skewAdjacency i j)) (max 0 (-G.skewAdjacency i j)) = 0 := by
      omega
    rw [h1, h2]
    ring

end Published3.Links
