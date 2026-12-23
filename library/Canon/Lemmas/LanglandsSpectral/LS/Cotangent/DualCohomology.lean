import Canon.DerivedGeometry.TangentCohomology
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalComplexes
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The dual cohomology of complexes without differential

The cohomology of the dual of a complex without differential is the dual of its terms; so, over a
field, finite-dimensional spaces are the dual cohomology of the complex of their duals.

## Main results

* `LanglandsSpectral.nonempty_iso_dualCohomology_zeroDiffComplex`: the duals;
* `LanglandsSpectral.nonempty_iso_dualCohomology_of_iso_dual`: double duals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The cohomology of the dual of a complex without differential is the dual of its terms. -/
theorem nonempty_iso_dualCohomology_zeroDiffComplex (P : ℤ → ModuleCat.{u} K) (i : ℤ) :
    Nonempty (ModuleCat.of K (Module.Dual K (P i)) ≅ dualCohomology (zeroDiffComplex P) i) := by
  let D := (zeroDiffComplex P).linearYonedaObj K (ModuleCat.of K K)
  have hd : ∀ a b, D.d a b = 0 := fun a b =>
    ModuleCat.hom_ext (LinearMap.ext fun φ =>
      (Limits.zero_comp : (0 : (zeroDiffComplex P).X b ⟶ _) ≫ φ = 0))
  refine ⟨?_ ≪≫
    (ShortComplex.HomologyData.ofZeros (D.sc i) (hd _ _) (hd _ _)).left.homologyIso.symm⟩
  exact (ModuleCat.homLinearEquiv (S := (K : Type u)) (M := P i)
    (N := ModuleCat.of K (K : Type u))).symm.toModuleIso

/-- Over a field a finite-dimensional space is the dual cohomology in a degree of a complex
without differential whose term there is its dual. -/
theorem nonempty_iso_dualCohomology_of_iso_dual (hK : IsField K) (P : ℤ → ModuleCat.{u} K) (i : ℤ)
    (W : ModuleCat.{u} K) [Module.Finite K W] (e : P i ≅ ModuleCat.of K (Module.Dual K W)) :
    Nonempty (W ≅ dualCohomology (zeroDiffComplex P) i) := by
  let _ : Field (K : Type u) := hK.toField
  obtain ⟨d⟩ := nonempty_iso_dualCohomology_zeroDiffComplex P i
  exact ⟨((Module.evalEquiv (K : Type u) W).trans e.toLinearEquiv.dualMap).toModuleIso ≪≫ d⟩

end LanglandsSpectral

end
