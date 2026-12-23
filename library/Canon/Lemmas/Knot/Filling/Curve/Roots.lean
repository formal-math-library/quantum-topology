/-
The roots of a function of two complex variables where its derivative is nearly constant.
-/
import Canon.Lemmas.Knot.Filling.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Roots where the derivative is nearly constant

On a ball where the derivative of `G : ℂ × ℂ → ℂ` stays within `κ` of a functional `L` with
`‖L (0, 1)‖ > κ`, the zero set of `G` is close to a line with slope `Complex.lineSlope L`: two
zeros differ by nearly a multiple of `(1, lineSlope L)`, and there is one over every point of the
first coordinate over which `G` is small in the middle.

* `Knot.Filling.norm_sub_slope_mul_le`: two zeros.
* `Knot.Filling.exists_root`: existence.
* `Knot.Filling.sheetAt_zeroSet`: the zero set is a sheet where the vertical derivative is not
  zero.
-/

open Topology Metric
open scoped ContDiff

noncomputable section

namespace Knot.Filling

/-- The slope of the line on which a functional of `ℂ × ℂ` vanishes. -/
def kernelSlope (L : ℂ × ℂ →L[ℂ] ℂ) : ℂ := -L (1, 0) / L (0, 1)

/-- A functional of `ℂ × ℂ` in terms of the slope of its kernel. -/
theorem apply_eq_mul_sub_kernelSlope {L : ℂ × ℂ →L[ℂ] ℂ} (hL : L (0, 1) ≠ 0) (x : ℂ × ℂ) :
    L x = L (0, 1) * (x.2 - kernelSlope L * x.1) := by
  have h : x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) := by simp
  conv_lhs => rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [kernelSlope]
  field_simp
  ring

variable {G : ℂ × ℂ → ℂ} {L : ℂ × ℂ →L[ℂ] ℂ} {s : Set (ℂ × ℂ)} {κ : ℝ}

/-- **Two zeros** where the derivative is nearly constant. -/
theorem norm_sub_slope_mul_le (hs : Convex ℝ s) (hd : ∀ x ∈ s, DifferentiableAt ℂ G x)
    (hκ : ∀ x ∈ s, ‖fderiv ℂ G x - L‖ ≤ κ) (hL : κ < ‖L (0, 1)‖) {x y : ℂ × ℂ} (hx : x ∈ s)
    (hy : y ∈ s) (hGx : G x = 0) (hGy : G y = 0) :
    ‖y.2 - x.2 - kernelSlope L * (y.1 - x.1)‖ ≤
      κ * (1 + ‖kernelSlope L‖) / (‖L (0, 1)‖ - κ) * ‖y.1 - x.1‖ := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ x hx)
  have hb : L (0, 1) ≠ 0 := norm_pos_iff.1 (hκ0.trans_lt hL)
  have h := hs.norm_image_sub_le_of_norm_fderiv_le' hd hκ hx hy
  rw [hGx, hGy, sub_self, zero_sub, norm_neg, apply_eq_mul_sub_kernelSlope hb, norm_mul] at h
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  set u := y.2 - x.2 - kernelSlope L * (y.1 - x.1)
  have h2 : ‖y - x‖ ≤ (1 + ‖kernelSlope L‖) * ‖y.1 - x.1‖ + ‖u‖ := by
    have h3 : ‖y.2 - x.2‖ ≤ ‖u‖ + ‖kernelSlope L‖ * ‖y.1 - x.1‖ := by
      rw [← norm_mul, show y.2 - x.2 = u + kernelSlope L * (y.1 - x.1) by simp [u]]
      exact norm_add_le _ _
    rw [Prod.norm_def]
    refine max_le ?_ ?_ <;> simp only [Prod.fst_sub, Prod.snd_sub]
    · linarith [norm_nonneg u, mul_nonneg (norm_nonneg (kernelSlope L)) (norm_nonneg (y.1 - x.1))]
    · linarith [norm_nonneg (y.1 - x.1)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hL)]
  linarith [h.trans (mul_le_mul_of_nonneg_left h2 hκ0)]

/-- **Existence of a zero** over a point where the function is small in the middle. -/
theorem exists_root {c : ℂ × ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ x ∈ closedBall c R, DifferentiableAt ℂ G x)
    (hκ : ∀ x ∈ closedBall c R, ‖fderiv ℂ G x - L‖ ≤ κ) (hL : κ < ‖L (0, 1)‖) {w : ℂ}
    (hw : w ∈ closedBall c.1 R) (hG : ‖G (w, c.2)‖ ≤ (‖L (0, 1)‖ - κ) * R) :
    ∃ η ∈ closedBall c.2 R, G (w, η) = 0 := by
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ c (mem_closedBall_self hR))
  have hb : L (0, 1) ≠ 0 := norm_pos_iff.1 (hκ0.trans_lt hL)
  set T : ℂ →L[ℂ] ℂ := L.comp (ContinuousLinearMap.inr ℂ ℂ ℂ) with hT
  have hTv : ∀ v, T v = v * L (0, 1) := fun v => by
    rw [hT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ← smul_eq_mul v, ← map_smul]
    simp
  have happ : ApproximatesLinearOn (fun η => G (w, η)) T (closedBall c.2 R) κ.toNNReal := by
    intro u hu v hv
    have hmem : ∀ η ∈ closedBall c.2 R, (w, η) ∈ closedBall c R := fun η hη => by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le hw hη
    have := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le' hd hκ (hmem v hv)
      (hmem u hu)
    rw [Real.coe_toNNReal κ hκ0]
    have e : ((w, u) : ℂ × ℂ) - (w, v) = ((0 : ℂ), u - v) := by simp
    have e' : ‖((w, u) : ℂ × ℂ) - (w, v)‖ = ‖u - v‖ := by simp [e, Prod.norm_def]
    rw [e'] at this
    rwa [e] at this
  let inv : T.NonlinearRightInverse :=
    { toFun := fun y => y / L (0, 1)
      nnnorm := ‖L (0, 1)‖₊⁻¹
      bound' := fun y => by
        rw [norm_div, div_eq_inv_mul, NNReal.coe_inv, coe_nnnorm]
      right_inv' := fun y => by rw [hTv, div_mul_cancel₀ _ hb] }
  obtain ⟨η, hη, hη0⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse inv (b := c.2) hR
    subset_rfl (show (0 : ℂ) ∈ _ from by
      rw [mem_closedBall, dist_zero_left]
      show ‖G (w, c.2)‖ ≤ (((‖L (0, 1)‖₊⁻¹ : NNReal) : ℝ)⁻¹ - (κ.toNNReal : ℝ)) * R
      rwa [NNReal.coe_inv, coe_nnnorm, inv_inv, Real.coe_toNNReal κ hκ0])
  exact ⟨η, hη, hη0⟩

/-- **The zero set is a sheet** where the vertical derivative is not zero. -/
theorem sheetAt_zeroSet (hG : ContDiff ℂ ∞ G) {x : ℂ × ℂ} (hx : G x = 0)
    (hne : fderiv ℂ G x (0, 1) ≠ 0) : SheetAt {y | G y = 0} x Set.univ := by
  classical
  set L := fderiv ℂ G x with hL
  set κ := ‖L (0, 1)‖ / 2
  have hκpos : 0 < κ := half_pos (norm_pos_iff.2 hne)
  have hκlt : κ < ‖L (0, 1)‖ := half_lt_self (norm_pos_iff.2 hne)
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (((hG.continuous_fderiv (by simp)).continuousAt).preimage_mem_nhds
      (closedBall_mem_nhds L hκpos))
  have hd : ∀ y ∈ closedBall x R, DifferentiableAt ℂ G y := fun y _ =>
    (hG.differentiable (by simp)).differentiableAt
  have hκ : ∀ y ∈ closedBall x R, ‖fderiv ℂ G y - L‖ ≤ κ := fun y hy => by
    simpa [dist_eq_norm] using hball hy
  -- where the function is small in the middle
  have hU : {w | ‖G (w, x.2)‖ < (‖L (0, 1)‖ - κ) * R} ∩ closedBall x.1 R ∈ 𝓝 x.1 := by
    refine Filter.inter_mem ?_ (closedBall_mem_nhds _ hR)
    exact (hG.continuous.comp (continuous_id.prodMk continuous_const)).norm.continuousAt.eventually_lt
      continuousAt_const (by simpa [hx] using mul_pos (sub_pos.2 hκlt) hR)
  set U := {w | ‖G (w, x.2)‖ < (‖L (0, 1)‖ - κ) * R} ∩ closedBall x.1 R
  have hroot : ∀ w ∈ U, ∃ η ∈ closedBall x.2 R, G (w, η) = 0 := fun w hw =>
    exists_root hR.le hd hκ hκlt hw.2 hw.1.le
  choose! σ hσ hσ0 using hroot
  have hmem : ∀ w ∈ closedBall x.1 R, ∀ η ∈ closedBall x.2 R, (w, η) ∈ closedBall x R :=
    fun w hw η hη => by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le hw hη
  have hest : ∀ y z : ℂ × ℂ, y ∈ closedBall x R → z ∈ closedBall x R → G y = 0 → G z = 0 →
      ‖z.2 - y.2‖ ≤ (κ * (1 + ‖kernelSlope L‖) / (‖L (0, 1)‖ - κ) + ‖kernelSlope L‖) *
        ‖z.1 - y.1‖ := fun y z hy hz h1 h2 => by
    have h := norm_sub_slope_mul_le (convex_closedBall x R) hd hκ hκlt hy hz h1 h2
    have e := norm_add_le (z.2 - y.2 - kernelSlope L * (z.1 - y.1)) (kernelSlope L * (z.1 - y.1))
    rw [sub_add_cancel, norm_mul] at e
    linarith
  have huniq : ∀ w ∈ U, ∀ η ∈ closedBall x.2 R, G (w, η) = 0 → η = σ w := fun w hw η hη h => by
    have := hest (w, σ w) (w, η) (hmem w hw.2 _ (hσ w hw)) (hmem w hw.2 η hη) (hσ0 w hw) h
    simpa [sub_eq_zero] using this
  have hlip : LipschitzOnWith (κ * (1 + ‖kernelSlope L‖) / (‖L (0, 1)‖ - κ) +
      ‖kernelSlope L‖).toNNReal σ U := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw v hv => ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (hest (v, σ v) (w, σ w) (hmem v hv.2 _ (hσ v hv)) (hmem w hw.2 _ (hσ w hw))
      (hσ0 v hv) (hσ0 w hw)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)
  refine ⟨σ, U, hU, closedBall x.2 R, closedBall_mem_nhds _ hR,
    hlip.continuousOn.mono Set.inter_subset_left, ?_, fun w hw p hp => ?_⟩
  · exact (huniq x.1 (mem_of_mem_nhds hU) x.2 (mem_closedBall_self hR.le) hx).symm
  · simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    exact ⟨huniq w hw p hp, fun h => h ▸ hσ0 w hw⟩

end Knot.Filling
