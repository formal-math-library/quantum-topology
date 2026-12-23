/-
Borders by a column and a form in gauges, and their cuts at an infinite end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ChartSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedBand

/-!
# The border of a glued strip in a gauge

A column that vanishes beyond half the length of the neck is its own cut, and gauges equal where it
does not vanish read it alike.  The border by a column and a form, moved by the band and read in a
gauge, is again one by a column and a form, and a product gauge reads it in turn.

## Main results

* `FloerTheory.RectangleSigns.endPatching_cutE_eq_self`: the cut of a column.
* `FloerTheory.RectangleSigns.gaugeFields_symm_congr`: gauges equal on the support.
* `FloerTheory.RectangleSigns.gaugeBorder_mul`: a product gauge.
* `FloerTheory.RectangleSigns.gaugeBorder_moveBorder_column`: the moved border in a gauge.
* `FloerTheory.RectangleSigns.rep_moveSections_symm_gaugeSections`: the values far out.
-/

open Set Filter MeasureTheory SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured FarFloer.Signs
open HeegaardFloer (strip)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {H : ℝ} {hH : 1 / 5 ≤ H} {G G' N : ℝ × ℝ → RealLinearMaps d}

/-- **A column that vanishes beyond half the length of the neck is its own cut.** -/
theorem endPatching_cutE_eq_self {σ : ℤˣ} {T : ℝ} {C : Finset ℝ} {hC : IsSpaced C}
    (hU : T ≤ T) (hT : 4 ≤ T) (hF : IsFarBelow C T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hf : ∀ᵐ x ∂puncturedMeasure C, T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 → f x = 0) :
    (endPatching d p σ hC hU hT hF).cutE f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue (isShiftCut_endCut_main (σ := σ) hU hT hF) f, hf] with x hx h0
  refine hx.trans ?_
  simp only [shiftValueField, moveTime, sub_zero, smul_apply, ContinuousLinearMap.id_apply]
  rcases lt_or_ge (((σ : ℤ) : ℝ) * x.2) (T / 2) with ht | ht
  · rw [(side_of_lt (σ := σ) hT (show ((σ : ℤ) : ℝ) * x.2 < 2 * T - 3 * T / 2 by linarith)).1,
      (scale_spec C x).2.2, one_mul, one_smul]
  · rw [h0 ht, smul_zero]

/-- **Gauges equal where a right-hand side does not vanish read it alike.** -/
theorem gaugeFields_symm_congr (hG : IsInvertibleGauge H G) (hG' : IsInvertibleGauge H G')
    {f : RectangleE d H}
    (he : ∀ᵐ x ∂puncturedMeasure ({0, H} : Finset ℝ), f x ≠ 0 → G x = G' x) :
    (gaugeFields hH hG).symm f = (gaugeFields hH hG').symm f := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeFields hH hG ((gaugeFields hH hG').symm f),
    coeFn_gaugeFields hH hG' ((gaugeFields hH hG').symm f), he,
    ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ hx
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₂
  rw [h₁]
  by_cases h0 : f x = 0
  · have hu := hG'.isUnit x (interior_strip_eq_openStrip ▸ hx)
    have hz : ((gaugeFields hH hG').symm f) x = 0 := by
      have hc := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu)
        (((gaugeFields hH hG').symm f) x)
      rw [mul_apply_eq_comp, ← h₂, h0, map_zero, one_apply_eq_self] at hc
      exact hc.symm
    rw [hz, map_zero, h0]
  · rw [h₃ h0, ← h₂]

variable (hG : IsInvertibleGauge H G) (hN : IsInvertibleGauge H N)
  (hG' : IsInvertibleGauge H G')

/-- **A product gauge reads a border in turn.** -/
theorem gaugeBorder_mul (he : EqOn G' (fun x => G x * N x) (interior strip))
    (b : RectangleBorder d hH) :
    gaugeBorder hH hG' b = gaugeBorder hH hN (gaugeBorder hH hG b) := by
  refine (push_push _ _ _ (fun w => ?_) (fun u => ?_) b).symm
  · show (gaugeFields hH hN).symm ((gaugeFields hH hG).symm w) = (gaugeFields hH hG').symm w
    rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq]
    set a := (gaugeFields hH hG).symm w with ha
    refine Lp.ext ?_
    filter_upwards [coeFn_gaugeFields hH hG' ((gaugeFields hH hN).symm a),
      coeFn_gaugeFields hH hN ((gaugeFields hH hN).symm a), coeFn_gaugeFields hH hG a,
      ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ hx
    rw [ContinuousLinearEquiv.apply_symm_apply] at h₂
    rw [ha, ContinuousLinearEquiv.apply_symm_apply] at h₃
    rw [h₁, he hx, mul_apply_eq_comp, ← h₂, h₃]
  · show gaugeSections hH hG (gaugeSections hH hN u) = gaugeSections hH hG' u
    refine eq_of_rep_eqOn_interior fun x hx => ?_
    rw [rep_gaugeSections hG _ hx, rep_gaugeSections hG' u hx]
    simp only [rep_gaugeSections hN u hx, he hx, mul_apply_eq_comp]

variable {h : ℝ} (hh : 1 / 5 ≤ h) {g : ℝ → ℝ} (hg : IsHeightMove H h g)

/-- The form of a section at the height `h`, read in a gauge at the height `H`. -/
theorem gaugeBorder_moveBorder_column (D : ℝ × RectangleW d hH →L[ℝ] RectangleE d H)
    (colb : RectangleE d h) (γ : RectangleW d hh →L[ℝ] ℝ) (γ' : RectangleW d hH →L[ℝ] ℝ)
    (hD : D (1, 0) = (gaugeFields hH hG).symm (moveFields hg hH hh colb))
    (hγ : ∀ u, γ' u = γ ((moveSections hg hH hh).symm (gaugeSections hH hG u))) :
    gaugeBorder hH hG (moveBorder hg hH hh ⟨1, 1, fun _ => colb, fun w _ => γ w, fun _ _ => 0⟩) =
      coordinateBorder D 0 γ' := by
  show (⟨1, 1, fun _ => (gaugeFields hH hG).symm (moveFields hg hH hh colb),
    fun u _ => γ ((moveSections hg hH hh).symm (gaugeSections hH hG u)), fun _ _ => 0⟩ :
      RectangleBorder d hH) = ⟨1, 1, fun _ => D (1, 0), fun u _ => γ' u, fun _ _ => 0⟩
  simp only [hD, hγ]

/-- **The value of a gauged section, moved back, at a point that the move fixes.** -/
theorem rep_moveSections_symm_gaugeSections {q : ℝ × ℝ} (hq : q ∈ interior strip)
    (hfix : g q.2 = q.2) (u : RectangleW d hH) :
    Punctured.rep ((moveSections hg hH hh).symm (gaugeSections hH hG u)) q =
      G q (Punctured.rep u q) := by
  have e : Function.invFun g q.2 = q.2 := by
    conv_lhs => rw [← hfix]
    exact hg.invFun_apply q.2
  rw [rep_moveSections_symm]
  simp only [movePoint, e]
  exact rep_gaugeSections hG u hq

end FloerTheory.RectangleSigns

end
