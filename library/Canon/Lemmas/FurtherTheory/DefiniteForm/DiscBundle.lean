/-
Squares in the disc bundle of the tangent bundle of the sphere.
-/
import Canon.Lemmas.FurtherTheory.DefiniteForm.Forget
import Canon.Lemmas.FurtherTheory.DefiniteForm.Square
import Canon.Lemmas.FloerAnalysis.SpinCFour.QuadricForm

/-!
# Squares in the disc bundle of the quadric

The disc bundle of the tangent bundle of the two-sphere has rational classes that lift relative to
the boundary and are not zero, and in the complex orientation all of them have negative squares.

## Main results

* `FurtherTheory.DiscBundle.exists_ne_zero`, `FurtherTheory.DiscBundle.exists_isCupSquare_neg`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FloerAnalysis Manifold3

noncomputable section

namespace FurtherTheory.DiscBundle

variable {o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)}
  (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
    { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
  (j : W.carrier → Quadric.Space) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
  (hinj : Function.Injective j)
  (hr : range j = {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
  (ho : ∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w)
  (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
    (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64)

include hj hinj hr ho hint

/-- Some class relative to the boundary does not vanish on the disc bundle. -/
theorem exists_ne_zero :
    ∃ a, relativeToAbsolute ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2 a ≠ 0 := by
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨⟨φ, hφ⟩, hneg⟩ := QuadricForm.forall_square_neg W j hj hinj hr ho hint hz
  refine ⟨Submodule.Quotient.mk φ, fun h => (hneg φ hφ).ne ?_⟩
  exact eq_zero_of_isCupSquare_zero ⟨z, φ, hz, h, rfl⟩

/-- A class that lifts relative to the boundary and is not zero has a negative square. -/
theorem exists_isCupSquare_neg
    {c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2}
    (hc : c ∈ range (relativeToAbsolute ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2))
    (h0 : c ≠ 0) : ∃ q < 0, IsCupSquare W.orientation c q := by
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨_, (QuadricForm.forall_square_neg W j hj hinj hr ho hint hz).2 φ
    fun h => h0 (by rw [h, (isLinearMap_relativeToAbsolute ℚ ℚ _ 2).map_zero]), z, φ, hz, rfl, rfl⟩

end FurtherTheory.DiscBundle

end
