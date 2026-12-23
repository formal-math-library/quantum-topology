import Canon.Lemmas.LMO.Trees
import Canon.Lemmas.LMO.CombGraft
import Canon.Lemmas.LMO.PairCode
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.Connected

/-!
# The trees `T_τ`: connectedness, and weights for the Lie algebra of the cross product

Every tree `T_τ` is a connected graph: each trivalent vertex is joined along the spine to the leg
`0`, and each leg to a vertex of the spine.

The state sums of the alternating tensor on three colours on the two trees `T_τ` with four legs,
for two colourings of the legs. They tell the two trees apart in the space of diagrams: the tree
of the identity has the weights `1` and `0`, the tree of the transposition the weights `0` and
`1`. So their classes are linearly independent over any field of characteristic zero.
-/

noncomputable section

namespace LMO

open Jacobi Diagram

open tree

/-- The edge of the tree of the identity of two points to which a half-edge belongs: the edges
of the four legs are named by the legs, and the edge between the two vertices is `4`. -/
def combOneEdge : HalfEdge (Fin 2) (Fin 4) → Fin 5
  | Sum.inl (v, i) => ![![0, 1, 4], ![4, 2, 3]] v i
  | Sum.inr l => ![0, 1, 2, 3] l

/-- The edge of the tree of the transposition of two points to which a half-edge belongs. -/
def combSwapEdge : HalfEdge (Fin 2) (Fin 4) → Fin 5
  | Sum.inl (v, i) => ![![0, 2, 4], ![4, 1, 3]] v i
  | Sum.inr l => ![0, 1, 2, 3] l

/-- With the legs coloured `0, 1, 0, 1`, the state sum of the alternating tensor on the tree of
the identity of two points is `1`. -/
theorem stateSum_comb_two_one :
    (comb (1 : Equiv.Perm (Fin 2))).stateSum epsilonInt ![0, 1, 0, 1] = 1 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt _ _ combOneEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- With the legs coloured `0, 1, 0, 1`, the state sum of the alternating tensor on the tree of
the transposition of two points is `0`. -/
theorem stateSum_comb_two_swap :
    (comb (Equiv.swap (0 : Fin 2) 1)).stateSum epsilonInt ![0, 1, 0, 1] = 0 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt _ _ combSwapEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- With the legs coloured `0, 0, 1, 1`, the state sum of the alternating tensor on the tree of
the identity of two points is `0`. -/
theorem stateSum_comb_two_one' :
    (comb (1 : Equiv.Perm (Fin 2))).stateSum epsilonInt ![0, 0, 1, 1] = 0 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt _ _ combOneEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- With the legs coloured `0, 0, 1, 1`, the state sum of the alternating tensor on the tree of
the transposition of two points is `1`. -/
theorem stateSum_comb_two_swap' :
    (comb (Equiv.swap (0 : Fin 2) 1)).stateSum epsilonInt ![0, 0, 1, 1] = 1 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt _ _ combSwapEdge (by decide) (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- In the tree of a permutation every vertex and every leg is joined to the leg `0` by a chain of
edges. -/
theorem comb_linked_zero {k : ℕ} (τ : Equiv.Perm (Fin k)) (a : Fin k ⊕ Fin (k + 2)) :
    (comb τ).Linked (Sum.inr 0) a := by
  have hv : ∀ (n : ℕ) (h : n < k), (comb τ).Linked (Sum.inr 0) (Sum.inl ⟨n, h⟩) := by
    intro n
    induction n with
    | zero =>
      intro h
      have h1 := (comb τ).linked_pair (Sum.inl (⟨0, h⟩, 0))
      rw [comb_pair, combFun_inl_zero, dif_pos rfl] at h1
      exact h1.symm
    | succ n ih =>
      intro h
      have h1 := (comb τ).linked_pair (Sum.inl (⟨n, by omega⟩, 2))
      rw [comb_pair, combFun_inl_two, dif_pos (by simpa using h)] at h1
      exact (ih (by omega)).trans h1
  rcases a with j | l
  · exact hv j j.isLt
  · have h1 := (comb τ).linked_pair (Sum.inr l)
    rw [comb_pair, combFun_inr] at h1
    split_ifs at h1 with h0 hk hl hk'
    · exact (hv 0 hk).trans h1.symm
    · exact Linked.of_eq (congrArg Sum.inr (Fin.ext h0.symm))
    · exact (hv (k - 1) (by omega)).trans h1.symm
    · exact h1.symm
    · exact (hv _ (Fin.isLt _)).trans h1.symm

/-- The tree of a permutation is a connected graph. -/
theorem comb_connected {k : ℕ} (τ : Equiv.Perm (Fin k)) : (comb τ).Connected :=
  ⟨⟨Sum.inr 0⟩, fun a b => ((comb_linked_zero τ a).symm).trans (comb_linked_zero τ b)⟩

/-- The element `T_4^2`, the sum of the three ways of joining four legs in pairs, does not vanish
in characteristic zero: closing it along the matching `01|23`, with every circle counted as `1`,
gives three times the empty graph. -/
theorem forest_two_four_ne_zero (R : Type*) [CommRing R] [Algebra ℚ R] [CharZero R] :
    forest R 2 (Fin 4) ≠ 0 := by
  intro h
  have h1 := contract_forest_two_four R (1 : R) ![1, 0, 3, 2] (by decide) (by decide)
    ![1, 0, 3, 2] (by decide) (noLegs ![1, 0, 3, 2] (by decide)) _ rfl rfl
  rw [h, map_zero, map_zero] at h1
  have h2 := congrArg (aug R) h1
  rw [map_zero, map_smul, aug_one] at h2
  simp only [one_pow, smul_eq_mul, mul_one] at h2
  norm_num at h2

end LMO

end
