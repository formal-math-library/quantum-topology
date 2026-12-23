import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.VertexFree

/-!
# The coefficient of the empty diagram is multiplicative for the connected sum

The linear functional on the space of closed Jacobi diagrams that reads off the coefficient of
the diagram without vertices and legs is multiplicative for the connected sum: the connected sum
of two closed diagrams has no vertex and no leg exactly when both have none. It is the
augmentation of the algebra of closed diagrams.

## Main results

* `Jacobi.TangleSpace.vertexFree_zero_connSum`: the coefficient of the empty diagram in a
  connected sum of two elements is the product of their coefficients.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- The coefficient of the empty diagram in the connected sum of two elements of the space of
closed diagrams is the product of their coefficients of the empty diagram. -/
theorem vertexFree_zero_connSum (a b : ClosedSpace k) :
    vertexFree k (fun _ : Unit => SiteKind.circle) 0
        (connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl) a b)
      = vertexFree k (fun _ : Unit => SiteKind.circle) 0 a
        * vertexFree k (fun _ : Unit => SiteKind.circle) 0 b := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      rw [connSum_of_of, vertexFree_of, vertexFree_of, vertexFree_of]
      change (if Fintype.card (D.V ⊕ E.V) = 0 ∧ Fintype.card (D.L ⊕ E.L) = 0 then (1 : k)
        else 0) = _
      rw [Fintype.card_sum, Fintype.card_sum]
      by_cases hD : Fintype.card D.V = 0 ∧ Fintype.card D.L = 0
      · by_cases hE : Fintype.card E.V = 0 ∧ Fintype.card E.L = 0
        · rw [if_pos hD, if_pos hE, if_pos (by omega), mul_one]
        · rw [if_pos hD, if_neg hE, if_neg (by omega), mul_zero]
      · rw [if_neg hD, if_neg (by omega), zero_mul]
    | hadd b b' hb hb' => rw [map_add, map_add, map_add, mul_add, hb, hb']
    | hsmul r b hb =>
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb, mul_left_comm]
  | hadd a a' ha ha' => rw [map_add, LinearMap.add_apply, map_add, map_add, add_mul, ha, ha']
  | hsmul r a ha =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha,
      mul_assoc]

end TangleSpace

end Jacobi
