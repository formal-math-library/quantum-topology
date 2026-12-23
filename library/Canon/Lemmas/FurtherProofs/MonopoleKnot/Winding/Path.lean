/-
Winding functions along paths of pairs on a slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SlicePath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Function

/-!
# Winding functions along paths

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.exists_hasDerivAt`: the derivative along a path
  is that in the direction of its velocity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {f : MonopoleFloer.Field D.Slice → ℝ} (hf : D.IsWinding f)
  {z : ℝ → MonopoleFloer.Field D.Slice}

include hf in
/-- **Winding functions are continuous.** -/
theorem IsWinding.tendsto {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice}
    (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x) (h : TendsToField D.frame l z x) :
    Tendsto (fun t => f (z t)) l (𝓝 (f x)) := by
  obtain ⟨c, hc, h1⟩ := hf.exists_contDiff
  have hL {x} (hx : IsSmoothField x) : ∃ w : Lp SlicePair 2 D.metric.volume,
      w =ᵐ[D.metric.volume] D.toSection (0, x) :=
    ⟨_, ((D.isSmooth_toSection ⟨contMDiff_const, hx⟩).memLp 2 (.of_compactSpace _)).coeFn_toLp⟩
  choose Z hZ using fun t => hL (hz t)
  obtain ⟨w, hw⟩ := hL hx
  have h2 : Tendsto Z l (𝓝 w) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
      ((tendsToField_iff D.isLocalFrameOn hz hx).1 h 0))
    refine norm_toSection_le ⟨(hz t).1.sub hx.1, (hz t).2.sub hx.2⟩ ?_
    have h4 : D.toSection (0, z t - x) + D.toSection (0, x) = D.toSection (0, z t) := by
      rw [← toSection_add, Prod.mk_add_mk, add_zero, sub_add_cancel]
    filter_upwards [Lp.coeFn_sub (Z t) w, hZ t, hw] with y h5 h6 h7
    rw [h5, Pi.sub_apply, h6, h7, ← h4, Pi.add_apply, add_sub_cancel_right]
  rw [h1 x hx w hw]
  exact ((hc.continuous.tendsto w).comp h2).congr fun t => (h1 _ (hz t) _ (hZ t)).symm

variable (hz : IsSmoothFamily z)
include hf hz

/-- **Winding functions are differentiable along paths.** -/
theorem IsWinding.exists_hasDerivAt (t : ℝ) : ∃ a,
    HasDerivAt (fun s : ℝ => f (z t + s • timeDeriv 1 z t)) a 0 ∧
      HasDerivAt (fun s => f (z s)) a t := by
  obtain ⟨c, hc, h1⟩ := hf.exists_contDiff
  obtain ⟨Z, hZ, h2⟩ := D.exists_contDiff_toSection hz
  have h3 (s : ℝ) : f (z t + s • timeDeriv 1 z t) = c (Z t + s • deriv Z t) := by
    refine h1 _ (isSmoothField_slice (isSmoothFamily_add_smul (isSmoothField_slice hz t)
      (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) t)) s) _ ?_
    filter_upwards [Lp.coeFn_add (Z t) (s • deriv Z t), Lp.coeFn_smul s (deriv Z t), (h2 t).1,
      (h2 t).2] with y h3 h4 h5 h6
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, ← Pi.smul_apply, ← toSection_smul,
      ← Pi.add_apply, ← toSection_add]
    simp
  have h4 (t : ℝ) : f (z t) = c (Z t) := h1 _ (isSmoothField_slice hz t) _ (h2 t).1
  have h5 := (hc.differentiable (by simp) (Z t)).hasFDerivAt
  refine ⟨fderiv ℝ c (Z t) (deriv Z t), ?_, ?_⟩
  · have h6 : HasDerivAt (fun s : ℝ => Z t + s • deriv Z t) (deriv Z t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv Z t)).const_add (Z t)
    have h7 : HasFDerivAt c (fderiv ℝ c (Z t)) (Z t + (0 : ℝ) • deriv Z t) := by simpa using h5
    exact (h7.comp_hasDerivAt (0 : ℝ) h6).congr_of_eventuallyEq (.of_forall h3)
  · exact (h5.comp_hasDerivAt t (hZ.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (.of_forall h4)

end FurtherProofs.MonopoleKnot.SliceDatum
