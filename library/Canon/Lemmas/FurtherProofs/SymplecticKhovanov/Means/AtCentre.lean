/-
Conditions on the value of a complex function at the centre of a disc.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members

/-!
# Conditions at the centre

Real linear forms in the value of a smooth complex function with onto derivative at the centre of
the strip are a mean, over one point.

## Main results

* `SeidelSmith.MeanCondition.exists_atCentre`: the conditions.
-/

open Set Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.MeanCondition

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **Conditions at the centre** on the value of a complex function are conditions on a mean. -/
theorem exists_atCentre {U : Set X} (hU : IsOpen U) {g : X → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g U)
    (hs : ∀ x ∈ U, Function.Surjective (derivAt (E := Fin d → ℂ) g x)) (L : ℂ →L[ℝ] (Fin k → ℝ)) :
    ∃ e : MeanCondition d X k, e.card = 2 ∧ e.support = {PointCondition.centre} ∧
      (∀ u, e.IsDefinedAt u ↔ u PointCondition.centre ∈ U) ∧
        ∀ u, e.value u = L (g (u PointCondition.centre)) := by
  let e : MeanCondition d X k :=
    { card := 2
      support := {PointCondition.centre}
      weight := Measure.dirac PointCondition.centre
      source := univ ×ˢ U
      toFun := fun q => Complex.basisOneI.equivFunL (g q.2)
      coeff := fun _ => L.comp (Complex.basisOneI.equivFunL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ)
      isCompact_support := isCompact_singleton
      support_subset := singleton_subset_iff.2 ⟨⟨by norm_num [PointCondition.centre],
        by norm_num [PointCondition.centre]⟩, mem_univ _⟩
      weight_univ_lt_top := by simp
      weight_compl_support := by simp
      isOpen_source := isOpen_univ.prod hU
      contMDiffOn_toFun := fun q hq =>
        (Complex.basisOneI.equivFunL.contDiff.contMDiff.contMDiffAt.comp q
          ((hg.contMDiffAt (hU.mem_nhds hq.2)).comp q contMDiffAt_snd)).contMDiffWithinAt
      surjective_mfderiv := fun q hq => by
        rw [show (fun x => Complex.basisOneI.equivFunL (g x)) =
          Complex.basisOneI.equivFunL ∘ g from rfl, mfderiv_comp q.2
            Complex.basisOneI.equivFunL.differentiableAt.mdifferentiableAt
              ((hg.contMDiffAt (hU.mem_nhds hq.2)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
            ContinuousLinearEquiv.fderiv]
        exact Complex.basisOneI.equivFunL.surjective.comp (hs q.2 hq.2)
      continuous_coeff := continuous_const }
  refine ⟨e, rfl, rfl, fun u => ⟨fun h => (h _ rfl).2, fun h q hq => ?_⟩, fun u => ?_⟩
  · rw [mem_singleton_iff.1 hq]
    exact ⟨mem_univ _, h⟩
  · refine (integral_dirac _ _).trans ?_
    exact congrArg L (Complex.basisOneI.equivFunL.symm_apply_apply _)

end SeidelSmith.MeanCondition
