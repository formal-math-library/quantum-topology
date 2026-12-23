/-
The points of a smooth simple closed curve.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Canon.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The points of a smooth simple closed curve

A smooth simple closed curve on a surface is a periodic map of the line; its points form the image
of an embedded circle.

This is a lemma of `Canon.Bridge.Proofs.Surface.CutSystem.Curves`, over fewer files.

## Main results

* `Canon.SimpleClosedCurve.isSimpleClosedCurve_range`.
-/

open Set Function Surface
open scoped Manifold

namespace FurtherProofs.ImmersedCurves

/-- The points of a smooth simple closed curve form a simple closed curve. -/
theorem Canon.SimpleClosedCurve.isSimpleClosedCurve_range {F : Type} [TopologicalSpace F]
    [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (γ : _root_.Canon.SimpleClosedCurve (𝓡 2) F) : IsSimpleClosedCurve γ.range := by
  let f : AddCircle (1 : ℝ) → F := γ.periodic.lift
  have hf : ∀ t : ℝ, f (t : AddCircle (1 : ℝ)) = γ t := fun t => γ.periodic.lift_coe t
  have hfc : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2
      (γ.contMDiff_toFun.continuous.congr fun t => (hf t).symm)
  have hfi : Injective f := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    induction y using QuotientAddGroup.induction_on with | _ b => ?_
    obtain ⟨k, hk⟩ := γ.injective_mod a b (by simpa [hf] using hxy)
    have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    change (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))
    rw [hk, AddCircle.coe_add, hk0, add_zero]
  refine ⟨f ∘ (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm,
    (hfc.isClosedEmbedding hfi).isEmbedding.comp (Homeomorph.isEmbedding _), ?_⟩
  rw [(Homeomorph.surjective _).range_comp]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with | _ a => ?_
    exact ⟨a, (hf a).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, hf t⟩

end FurtherProofs.ImmersedCurves
