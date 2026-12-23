/-
Points of an affine scheme with a group action that have the same image in the quotient.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Canon.Lemmas.FurtherProofs.BundleQuotient.Degeneration
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# Closed orbits and the quotient

Let a linearly reductive group act on an affine scheme.  Two points with closed orbits on which the
invariant functions agree are translates of each other.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_translate_eq`
-/

noncomputable section

open TensorProduct AffineGroup
open ShortProofs.GoodLocus (IsClosedOrbit)

universe u

namespace RightComodule.IsAlgebraCoaction

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)

/-- The translate of a point by a group element, in terms of the action of the points. -/
theorem translate_eq (x : B →ₐ[k] k) (g : H →ₐ[k] k) : hP.translate x g = x.comp (hP.point g) := by
  refine AlgHom.ext fun b ↦ (?_ : _ = x (hP.point g b))
  rw [point_apply, reynolds_apply]
  simp only [AlgHom.comp_apply, algHom_apply]
  induction P.coact b using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b h => simp [mul_comm]

/-- A point of the closure of a closed orbit lies in the orbit. -/
theorem IsOrbitLimit.exists_comp_point_eq {x z : B →ₐ[k] k} (h : hP.IsOrbitLimit x z)
    (hx : IsClosedOrbit hP x) : ∃ g : Points k H k, z = x.comp (hP.point g.hom) :=
  hx z fun b hb ↦ by
    have h1 : hP.orbitMap x (1 ⊗ₜ b) = 0 := by
      rw [orbitMap_tmul, ← Algebra.TensorProduct.one_def, one_mul]
      exact (TensorProduct.lid k H).map_eq_zero_iff.1 hb
    simpa using h _ h1

/-- **Closed orbits** with the same image in the quotient are equal. -/
theorem exists_translate_eq [IsAlgClosed k] [Algebra.FiniteType k B] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {x y : B →ₐ[k] k} (hx : IsClosedOrbit hP x)
    (hy : IsClosedOrbit hP y) (h : ∀ b ∈ P.invariants, x b = y b) :
    ∃ g : H →ₐ[k] k, hP.translate x g = y := by
  obtain ⟨z, hxz, hyz⟩ := hP.exists_isOrbitLimit hμ h
  obtain ⟨g, rfl⟩ := hxz.exists_comp_point_eq hP hx
  obtain ⟨g', hg'⟩ := hyz.exists_comp_point_eq hP hy
  refine ⟨(g * g'⁻¹).hom, ?_⟩
  rw [translate_eq, ShortProofs.GoodLocus.point_mul, ← AlgHom.comp_assoc, hg', AlgHom.comp_assoc,
    ← ShortProofs.GoodLocus.point_mul, mul_inv_cancel, ShortProofs.GoodLocus.point_one,
    AlgHom.comp_id]

end RightComodule.IsAlgebraCoaction
