import Canon.Jacobi.Wheeling
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.DiffOpUnion

/-!
# The operator of a product of open diagrams

The diagrammatic differential operator of the disjoint union of two open diagrams is the
composite of their operators: `∂_{C₁ ⊔ C₂} = ∂_{C₁} ∘ ∂_{C₂}`. By linearity the same holds for
the product of any two elements of the algebra of open diagrams, so that the operators make the
space of diagrams a module over this algebra.
-/

namespace Jacobi

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} {κ : S → SiteKind} (s : S)
  (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)

omit [Invertible (2 : k)] in
/-- A linear map applied to the sum over the ways of gluing `C` into `D` is the sum of its values
on the diagrams obtained. -/
theorem TangleDiagram.map_diffOp {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleSpace k κ →ₗ[k] M) (C : TangleDiagram Unit) (D : TangleDiagram S) :
    f (C.diffOp k κ s D)
      = ∑ φ : C.L ↪ D.L,
          if h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ then
            f (TangleSpace.of k κ (C.glueInto D φ h.2))
          else 0 := by
  unfold TangleDiagram.diffOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, map_zero]

/-- The operator of the product of two elements of the algebra of open diagrams is the composite
of their operators: `∂_{c₁ c₂} = ∂_{c₁} ∘ ∂_{c₂}`. -/
theorem diffOp_mul (c₁ c₂ : OpenSpace k) :
    diffOp k s hs (c₁ * c₂) = diffOp k s hs c₁ ∘ₗ diffOp k s hs c₂ := by
  induction c₁ using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, LinearMap.zero_comp]
  | hof C₁ =>
    induction c₂ using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, LinearMap.comp_zero]
    | hof C₂ =>
      refine TangleSpace.hom_ext fun D => ?_
      rw [OpenSpace.of_mul_of, diffOp_of_of, LinearMap.comp_apply, diffOp_of_of,
        TangleDiagram.diffOp_unionAt, TangleDiagram.map_diffOp]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases h : (∀ l, φ l ∈ D.legs s) ∧ C₂.GlueAdmissible D φ
      · rw [dif_pos h, dif_pos h, diffOp_of_of]
      · rw [dif_neg h, dif_neg h]
    | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, LinearMap.comp_add]
    | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, LinearMap.comp_smul]
  | hadd x y hx hy => rw [add_mul, map_add, hx, hy, map_add, LinearMap.add_comp]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, LinearMap.smul_comp]

end Jacobi
