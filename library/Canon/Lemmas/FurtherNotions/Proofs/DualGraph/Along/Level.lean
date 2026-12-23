/-
Curves in a tetrahedron parametrised by a coordinate.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.LocalModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves parametrised by a coordinate

A curve of class `C¹` along which a coordinate of a tetrahedron falls can be parametrised by this
coordinate.

## Main results

* `FurtherNotions.DualGraph.exists_levelCurve`: the parametrisation, extended to the line.
-/

open Set Filter Function FieldTheoryResults.Orbifold.Dual
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- A curve of class `C¹` on an interval extends to the line, with the same derivatives. -/
theorem exists_hasDerivAt_projIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c V : ℝ → E} (hV : ContinuousOn V (Icc 0 1))
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (V u) (Icc 0 1) u) :
    ∃ c' : ℝ → E, (∀ u ∈ Icc (0 : ℝ) 1, c' u = c u) ∧
      ∀ u, HasDerivAt c' (V (projIcc 0 1 zero_le_one u)) u := by
  have hVc : Continuous fun u => V (projIcc (0 : ℝ) 1 zero_le_one u) :=
    hV.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u =>
      (projIcc 0 1 zero_le_one u).2
  refine ⟨fun u => c 0 + ∫ t in (0 : ℝ)..u, V (projIcc (0 : ℝ) 1 zero_le_one t), fun u hu => ?_,
    fun u => (intervalIntegral.integral_hasDerivAt_right (hVc.intervalIntegrable _ _)
      (hVc.stronglyMeasurableAtFilter _ _) hVc.continuousAt).const_add _⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := c) hu.1
    (fun w hw => (hc w ⟨hw.1, hw.2.trans hu.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc le_rfl hu.2)) (fun w hw => ?_) (hVc.intervalIntegrable 0 u)
  · exact (congrArg (c 0 + ·) h).trans (add_sub_cancel _ _)
  · have hw1 : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le.trans hu.2⟩
    rw [projIcc_of_mem _ hw1]
    exact (hc w hw1).hasDerivAt (Icc_mem_nhds hw.1 (hw.2.trans_le hu.2))

/-- **Parametrisation by a coordinate.** -/
theorem exists_levelCurve {i : Fin 4} {c V : ℝ → ℝ × ℝ × ℝ} (hV : ContinuousOn V (Icc 0 1))
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (V u) (Icc 0 1) u)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, rate (V u) i < 0) :
    ∃ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ 1 γ ∧ (∀ x, bary (γ x) i = x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ (bary (c u) i) = c u := by
  obtain ⟨c', hc', hd⟩ := exists_hasDerivAt_projIcc hV hc
  have hVc : Continuous fun u => V (projIcc (0 : ℝ) 1 zero_le_one u) :=
    hV.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u =>
      (projIcc 0 1 zero_le_one u).2
  have hcC : ContDiff ℝ 1 c' := contDiff_one_iff_deriv.2
    ⟨fun u => (hd u).differentiableAt, by rwa [funext fun u => (hd u).deriv]⟩
  -- the coordinate along the curve, with the sign changed
  let f : ℝ → ℝ := fun u => -bary (c' u) i
  have hf : ∀ u, HasDerivAt f (-rate (V (projIcc 0 1 zero_le_one u)) i) u := fun u =>
    (hasDerivAt_pi.1 ((hasFDerivAt_bary _).comp_hasDerivAt u (hd u)) i).neg
  have hri : Continuous fun v : ℝ × ℝ × ℝ => -rate v i :=
    ((continuous_apply i).comp rate.continuous).neg
  obtain ⟨m, hm, hmV⟩ : ∃ m > 0, ∀ u ∈ Icc (0 : ℝ) 1, m ≤ -rate (V u) i := by
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 zero_le_one⟩
      (hri.comp_continuousOn hV)
    exact ⟨-rate (V u) i, neg_pos.2 (hi u hu), fun w hw => hmin hw⟩
  have hfm : ∀ u v, u ≤ v → m * (v - u) ≤ f v - f u := fun u v huv =>
    mul_sub_le_image_sub_of_le_deriv (fun u => (hf u).differentiableAt)
      (fun u => by rw [(hf u).deriv]; exact hmV _ (projIcc 0 1 zero_le_one u).2) huv
  have hmono : StrictMono f := fun u v huv => by
    have := hfm u v huv.le
    have := mul_pos hm (sub_pos.2 huv)
    linarith
  have hsurj : Surjective f := by
    refine Continuous.surjective (continuous_iff_continuousAt.2 fun u => (hf u).continuousAt)
      (tendsto_atTop_atTop.2 fun b => ⟨max 0 ((b - f 0) / m), fun u hu => ?_⟩)
      (tendsto_atBot_atBot.2 fun b => ⟨min 0 ((b - f 0) / m), fun u hu => ?_⟩)
    · have h1 := hfm 0 u ((le_max_left _ _).trans hu)
      have h2 := (div_le_iff₀ hm).1 ((le_max_right _ _).trans hu)
      linarith
    · have h1 := hfm u 0 (hu.trans (min_le_left _ _))
      have h2 := (le_div_iff₀ hm).1 (hu.trans (min_le_right _ _))
      linarith
  let F := (hmono.orderIsoOfSurjective f hsurj).toHomeomorph
  have hF : ContDiff ℝ 1 F.symm := by
    refine F.contDiff_symm_deriv (f' := fun u => -rate (V (projIcc 0 1 zero_le_one u)) i)
      (fun u => (hm.trans_le (hmV _ (projIcc 0 1 zero_le_one u).2)).ne') hf
      (contDiff_one_iff_deriv.2 ⟨fun u => (hf u).differentiableAt, ?_⟩)
    rw [show deriv F = _ from funext fun u => (hf u).deriv]
    exact hri.comp hVc
  refine ⟨fun x => c' (F.symm (-x)), hcC.comp (hF.comp contDiff_neg), fun x => ?_, fun u hu => ?_⟩
  · have h : f (F.symm (-x)) = -x := F.apply_symm_apply (-x)
    exact neg_injective h
  · have h : F.symm (-bary (c u) i) = u := by
      rw [← hc' u hu]
      exact F.symm_apply_apply u
    exact (congrArg c' h).trans (hc' u hu)

end FurtherNotions.DualGraph

end
