import Canon.Analysis.CStarAlgebra.Representation
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# States and Mathlib's positive linear maps

A state of a unital C*-algebra (`CStarAlgebra.IsState`) is the linear map underlying a positive
linear map `A →ₚ[ℂ] ℂ` of Mathlib that is `1` at the unit. The Hilbert space, the representation
and the class of the unit that Mathlib's Gelfand–Naimark–Segal construction attaches to a positive
linear map form a GNS triple (`StarAlgHom.IsGNSTriple`) of the underlying functional.

## Main results

* `FurtherNotions.MathlibLinks.isState_iff_exists_positiveLinearMap`
* `FurtherNotions.MathlibLinks.isGNSTriple_gnsStarAlgHom`
-/

open scoped ComplexOrder

universe u

namespace FurtherNotions.MathlibLinks

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The states are the functionals of Mathlib's positive linear maps to `ℂ` that are `1` at the
unit. -/
theorem isState_iff_exists_positiveLinearMap (φ : A →ₗ[ℂ] ℂ) :
    CStarAlgebra.IsState φ ↔ ∃ f : A →ₚ[ℂ] ℂ, f.toLinearMap = φ ∧ f 1 = 1 := by
  constructor
  · intro h
    refine ⟨.mk₀ φ fun x hx => ?_, LinearMap.ext fun x => rfl, h.apply_one⟩
    obtain ⟨s, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact h.apply_star_mul_self_nonneg s
  · rintro ⟨f, rfl, h1⟩
    exact ⟨fun a => map_nonneg f (star_mul_self_nonneg a), h1⟩

/-- Mathlib's Gelfand–Naimark–Segal construction of a positive linear map gives a GNS triple of its
functional; the cyclic vector is the class of the unit. -/
theorem isGNSTriple_gnsStarAlgHom (f : A →ₚ[ℂ] ℂ) :
    f.gnsStarAlgHom.IsGNSTriple f.toLinearMap ((f.toPreGNS 1 : f.PreGNS) : f.GNS) := by
  refine ⟨fun a => by simp [PositiveLinearMap.preGNS_inner_def], ?_⟩
  have h (a : A) : f.gnsStarAlgHom a ((f.toPreGNS 1 : f.PreGNS) : f.GNS) =
      ((f.toPreGNS a : f.PreGNS) : f.GNS) := by
    simp [PositiveLinearMap.gnsStarAlgHom]
  simp only [h]
  exact UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

end FurtherNotions.MathlibLinks
