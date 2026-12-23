/-
A function of little area on a region stays near the cross.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.CrossRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.LiftHolomorphic

/-!
# Staying near the cross

A function on a compact region of the strip whose boundary values are near the cross, holomorphic
where its value is in a cell and of Dirichlet integral below the area of the cells, takes no value
in a cell; so along a connected part that reaches the boundary it stays near the cross.

## Main results

* `FloerAnalysis.Stab.proj_mem_crossNbhd_of_region`: the statement.
-/

open Set Filter Topology Metric MeasureTheory HeegaardFloer Real
open scoped ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis

/-- **Little area keeps a function near the cross.** -/
theorem proj_mem_crossNbhd_of_region {F : ℝ × ℝ → ℂ} {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hF : ContinuousOn F Q)
    (hbd : ∀ z ∈ Q, z ∉ interior Q → AngleTorus.proj (F z) ∈ crossNbhd (3 / 4))
    (hd : ∀ w : ℂ, Complex.equivRealProdCLM w ∈ interior Q →
      (∃ m n, F (Complex.equivRealProdCLM w) ∈ frameCell m n) →
      ∀ᶠ y in 𝓝 w, DifferentiableAt ℂ (F ∘ Complex.equivRealProdCLM) y)
    (harea : ∫⁻ z in interior Q, ENNReal.ofReal (Pinch.sqLength F z) < ENNReal.ofReal (π / 4))
    {L : Set (ℝ × ℝ)} (hL : IsPreconnected L) (hLQ : L ⊆ Q) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ L)
    (hz₀' : z₀ ∉ interior Q) {z : ℝ × ℝ} (hz : z ∈ L) :
    AngleTorus.proj (F z) ∈ crossNbhd 1 := by
  set e := Complex.equivRealProdCLM with he
  set Qc : Set ℂ := e.toHomeomorph ⁻¹' Q with hQc
  have hQcc : IsCompact Qc := e.toHomeomorph.isCompact_preimage.2 hQ
  have hint : interior Qc = e.toHomeomorph ⁻¹' interior Q :=
    (e.toHomeomorph.preimage_interior Q).symm
  have hmem : ∀ {y : ℂ}, y ∈ Qc ↔ e y ∈ Q := Iff.rfl
  have hFc : ContinuousOn (F ∘ e) Qc := hF.comp e.continuous.continuousOn fun y hy => hy
  have harea' : ∫⁻ w in interior Qc, ENNReal.ofReal |(fderiv ℝ (F ∘ e) w).det| <
      ENNReal.ofReal (π / 4) := by
    refine lt_of_le_of_lt ?_ harea
    rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding, hint]
    exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (abs_det_comp_equivRealProd_le F w)
  refine proj_mem_crossNbhd_of_isPreconnected hL (hF.mono hLQ) (fun y hy m n hcell => ?_) hz₀
    (hbd z₀ (hLQ hz₀) hz₀') hz
  refine notMem_of_lintegral_det_lt hQcc hFc (isOpen_frameCell m n) (isPreconnected_frameCell m n)
    (fun w hw hwi hwU => notMem_frameCell (hbd (e w) hw fun h => hwi (hint ▸ h)) m n hwU)
    (fun w hw hwU => hd w (by rwa [hint] at hw) ⟨m, n, hwU⟩)
    (harea'.trans_le (le_volume_frameCell m n))
    (z := e.symm y) (hmem.2 (by rw [e.apply_symm_apply]; exact hLQ hy)) ?_
  rwa [Function.comp_apply, e.apply_symm_apply]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
