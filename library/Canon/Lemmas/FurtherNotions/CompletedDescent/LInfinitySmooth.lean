/-
Classical observables satisfy descent for Weiss covers in differentiable cochain complexes.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.DifferentiableValues
import Canon.Lemmas.FurtherNotions.CompletedDescent.FamilyClassical
import Canon.Lemmas.FurtherNotions.CompletedDescent.FormsAndFiltration
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothFamilies

/-!
# Descent for classical observables in differentiable complexes

The classical observables of a local L∞ algebra satisfy descent for Weiss covers on the smooth maps
from every manifold, as the quantum observables do.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.hasDifferentiableValues_observables`: they are a
  prefactorization algebra in differentiable cochain complexes.
* `FurtherNotions.PrefactorizationAlgebra.satisfiesDifferentiableWeissDescent_observables`: descent in
  these complexes.
-/

open scoped Manifold ContDiff
open MeasureTheory Set TopologicalSpace BVTheory PrefactorizationAlgebra

noncomputable section

universe u

namespace FurtherNotions.PrefactorizationAlgebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  {T : LInfinityTheory n M} {F : PrefactorizationAlgebra.{u} ℝ M}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- The classical observables are a prefactorization algebra in differentiable cochain complexes,
with the pairings with sections as linear forms. -/
theorem hasDifferentiableValues_observables (hF : T.IsObservablesAlgebra F e) :
    HasDifferentiableValues F fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)} :=
  hasDifferentiableValues_of_mul hF.isConvenientOn
    (fun U p => hF.isScalarlyBoundedMap_d U p (p + 1)) hF.isScalarlyBounded_mul

/-- **The classical observables satisfy descent for Weiss covers in differentiable cochain
complexes.** -/
theorem satisfiesDifferentiableWeissDescent_observables (hF : T.IsObservablesAlgebra F e) :
    SatisfiesDifferentiableWeissDescent F (fun k U p => {a | ∀ j < k, e U p a j = 0})
      fun U p => {φ | ∃ s, φ = fun a => observableValue (U : Set M) s (e U p a)} := by
  have hP := hasDifferentiableValues_observables hF
  have hS : IsCompleteFiltration F fun k U p => {a | ∀ j < k, e U p a j = 0} :=
    (satisfiesCompletedWeissDescent_observables hF).1
  refine ⟨⟨hP, isDifferentiableFiltration_of_forms hS (isConvenientOn_step_observables hF)
    fun U p φ hφ => exists_forall_eq_zero_observables U p hφ⟩, fun d N _ _ _ _ _ U ι V hV k => ?_⟩
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  refine isQuasiIsoOn_smooth (fun _ => hP.map_smul) hS hP.eq_zero hV.1 k fun K hK => ?_
  have hK := FamilyClass.isStable_smooth.{u} (d := d) hK
  refine isQuasiIsoOn_families_of_elements (P := fun j => Functional T.bundle j) (wt := fun j => j)
    (FamilyClass.smooth d K).zero_mem ?_ hS hF Set.finite_lt_nat (fun U p b => ⟨?_, fun h => ?_⟩)
    (fun U p x hx => hx.1) ?_ (satisfiesSeriesDescent_families T.isLocallyFiniteComplex_observables
      (fun _ _ r O _ => T.ceDifferential_smul r O)
      (fun U _ => T.isScalarlyBoundedMap_ceDifferential U.isOpen) hK k) hV
  · intro U p φ hφ
    simpa using hP.map_smul hφ 0 0
  · rintro h _ ⟨s, rfl⟩
    exact h.2 s
  · exact ⟨fun t => IsAlgebraOfElements.apply_mem hF U p (b t), fun s => h _ ⟨s, rfl⟩⟩
  · exact satisfiesSeriesDescent_of_exact T.isLocallyFiniteComplex_observables
      (fun _ _ _ => T.mem_observables_iff)
      fun _ _ _ hV _ _ => isStablePiece_observableTerms.cech_exact hV

end FurtherNotions.PrefactorizationAlgebra
