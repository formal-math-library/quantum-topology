/-
The plane without two points as a surface with three cylindrical ends.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The plane without two points

The plane without the points zero and one has three ends, at these points and at infinity.  With the
metric that makes a vector at `z` as long as `1 / (2 π |z|)`, or `1 / (2 π |1 - z|)` near one, says
it is there a half cylinder of circumference one.

## Main definitions

* `FurtherProofs.PropertyP.pants`: the surface.
* `FurtherProofs.PropertyP.pantsFrame`: its orthonormal frame.
* `FurtherProofs.PropertyP.pantsTime`: the time on the ends.
* `FurtherProofs.PropertyP.pantsMap`, `FurtherProofs.PropertyP.endPoint`: their coordinates.

## Main results

* `FurtherProofs.PropertyP.abs_frameDeriv_pantsTime_le`: the time has slope at most one.
* `FurtherProofs.PropertyP.isCompact_pantsTime_le`: the parts with bounded time are compact.
-/

open scoped Manifold ContDiff
open Set Real Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The plane without the points zero and one. -/
def pants : TopologicalSpace.Opens ℂ := ⟨{0, 1}ᶜ, (toFinite _).isClosed.isOpen_compl⟩

theorem mem_pants {z : ℂ} : z ∈ pants ↔ z ≠ 0 ∧ z ≠ 1 := by
  show z ∈ ({0, 1} : Set ℂ)ᶜ ↔ _
  simp

/-- The maps which exchange an end of the plane without two points with the end at zero. -/
def pantsMap : Fin 3 → ℂ → ℂ := ![id, fun z => 1 - z, fun z => z⁻¹]

@[simp]
theorem pantsMap_pantsMap (k : Fin 3) (z : ℂ) : pantsMap k (pantsMap k z) = z := by
  fin_cases k <;> simp [pantsMap]

theorem pantsMap_mem {z : ℂ} (hz : z ∈ pants) (k : Fin 3) : pantsMap k z ∈ pants := by
  rw [mem_pants] at hz ⊢
  fin_cases k
  · exact hz
  · exact ⟨sub_ne_zero.2 hz.2.symm, fun h => hz.1 (by simpa [pantsMap] using h)⟩
  · exact ⟨inv_ne_zero hz.1, fun h => hz.2 (inv_eq_one.1 h)⟩

/-- The derivatives of the maps. -/
def pantsDeriv : Fin 3 → ℂ → ℂ := ![fun _ => 1, fun _ => -1, fun z => -(z ^ 2)⁻¹]

theorem hasDerivAt_pantsMap (k : Fin 3) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (pantsMap k) (pantsDeriv k z) z := by
  fin_cases k
  · exact hasDerivAt_id z
  · exact (hasDerivAt_id z).const_sub 1
  · exact hasDerivAt_inv hz

/-- The factor which makes the ends of the plane without two points cylinders of length one. -/
def pantsScale (z : ℂ) : ℝ :=
  let s := smoothTransition ((16 * ‖1 - z‖ ^ 2 - 1) / 3)
  2 * π * (s * ‖z‖ + (1 - s) * ‖1 - z‖)

theorem pantsScale_pos {z : ℂ} (hz : z ∈ pants) : 0 < pantsScale z := by
  rw [mem_pants] at hz
  have h1 : 0 < ‖z‖ := norm_pos_iff.2 hz.1
  have h2 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.symm)
  have h3 := smoothTransition.nonneg ((16 * ‖1 - z‖ ^ 2 - 1) / 3)
  have h4 := smoothTransition.le_one ((16 * ‖1 - z‖ ^ 2 - 1) / 3)
  refine mul_pos (by positivity) ?_
  rcases h3.eq_or_lt with h | h
  · rw [← h]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg (sub_nonneg.2 h4) h2.le)

theorem contDiffAt_pantsScale {z : ℂ} (hz : z ∈ pants) : ContDiffAt ℝ ∞ pantsScale z := by
  rw [mem_pants] at hz
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - z) z := contDiffAt_const.sub contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖1 - z‖) z := h1.norm ℝ (sub_ne_zero.2 hz.2.symm)
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz.1
  have h4 : ContDiffAt ℝ ∞ (fun z : ℂ => smoothTransition ((16 * ‖1 - z‖ ^ 2 - 1) / 3)) z :=
    smoothTransition.contDiffAt.comp z
      (((contDiffAt_const.mul (h2.pow 2)).sub contDiffAt_const).div_const 3)
  exact contDiffAt_const.mul ((h4.mul h3).add ((contDiffAt_const.sub h4).mul h2))

/-- The factor near the ends. -/
theorem pantsScale_pantsMap (k : Fin 3) {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ ≤ 1 / 4) :
    pantsScale (pantsMap k w) = 2 * π * (‖w‖ * ‖pantsDeriv k w‖) := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : ∀ z : ℂ, 1 / 2 ≤ ‖1 - z‖ → pantsScale z = 2 * π * ‖z‖ := fun z hz => by
    rw [pantsScale, smoothTransition.one_of_one_le (by nlinarith)]
    simp
  fin_cases k
  · refine (key w ?_).trans (by simp [pantsDeriv])
    have h1 := norm_sub_norm_le 1 w
    rw [norm_one] at h1
    linarith
  · show pantsScale (1 - w) = 2 * π * (‖w‖ * ‖(-1 : ℂ)‖)
    rw [pantsScale, sub_sub_cancel, smoothTransition.zero_of_nonpos (by nlinarith)]
    simp
  · refine (key w⁻¹ ?_).trans ?_
    · have h1 := norm_sub_norm_le w⁻¹ 1
      have h2 : 4 ≤ ‖w‖⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) h0]
        linarith
      rw [norm_one, norm_inv, norm_sub_rev] at h1
      linarith
    · show _ = 2 * π * (‖w‖ * ‖-(w ^ 2)⁻¹‖)
      rw [norm_neg, norm_inv, norm_inv, norm_pow]
      field_simp

/-- The frame of the plane without two points, orthonormal for a metric with cylindrical ends. -/
def pantsFrame (i : Fin 2) (z : pants) : TangentSpace 𝓘(ℝ, ℂ) z :=
  (pantsScale z • (![1, Complex.I] i : ℂ) : ℂ)

theorem isLocalFrameOn_pantsFrame : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ pantsFrame univ := by
  let e : Fin 2 → (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z := fun i _ => (![1, Complex.I] i : ℂ)
  have h1 : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ e univ := by
    refine ⟨fun {z} _ => ?_, fun {z} _ => ?_, fun i => ?_⟩
    · have h := Complex.basisOneI.linearIndependent
      rwa [Complex.coe_basisOneI] at h
    · have h := Complex.basisOneI.span_eq
      rw [Complex.coe_basisOneI] at h
      exact h.ge
    · exact (contMDiff_vectorSpace_iff_contDiff (V := e i).2 contDiff_const).contMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : pants => pantsScale z := fun z =>
    ContMDiffAt.comp (g := pantsScale) z (contDiffAt_pantsScale z.2).contMDiffAt
      (contMDiff_subtype_val z)
  exact Manifold.isLocalFrameOn_opens h1 (fun _ => h2) fun _ z => (pantsScale_pos z.2).ne'

/-! ### The ends -/

/-- The time on the end `k`. -/
def pantsHeight (k : Fin 3) (z : ℂ) : ℝ := -log (4 * ‖pantsMap k z‖) / (2 * π)

/-- The point of the end at zero with a given time and angle. -/
def endPoint (t : ℝ) (x : Circle) : ℂ := ((Real.exp (-(2 * π * t)) / 4 : ℝ) : ℂ) * (x⁻¹ : Circle)

theorem norm_endPoint (t : ℝ) (x : Circle) : ‖endPoint t x‖ = Real.exp (-(2 * π * t)) / 4 := by
  rw [endPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    norm_of_nonneg (by positivity)]

theorem endPoint_ne_zero (t : ℝ) (x : Circle) : endPoint t x ≠ 0 := by
  rw [← norm_pos_iff, norm_endPoint]
  positivity

theorem norm_endPoint_le {t : ℝ} (ht : 0 ≤ t) (x : Circle) : ‖endPoint t x‖ ≤ 1 / 4 := by
  rw [norm_endPoint]
  have h : Real.exp (-(2 * π * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg two_pi_pos.le ht
    linarith)
  linarith

theorem endPoint_mem {t : ℝ} (ht : 0 ≤ t) (x : Circle) : endPoint t x ∈ pants :=
  mem_pants.2 ⟨endPoint_ne_zero t x, fun h => by
    have := norm_endPoint_le ht x
    rw [h, norm_one] at this
    norm_num at this⟩

theorem pantsHeight_endPoint (k : Fin 3) (t : ℝ) (x : Circle) :
    pantsHeight k (pantsMap k (endPoint t x)) = t := by
  rw [pantsHeight, pantsMap_pantsMap, norm_endPoint, mul_div_cancel₀ _ (by norm_num), Real.log_exp]
  field_simp

/-- The points of the end `k` in the coordinates. -/
theorem exists_pantsMap_endPoint_eq (k : Fin 3) {z : ℂ} (hz : z ∈ pants) :
    ∃ x : Circle, pantsMap k (endPoint (pantsHeight k z) x) = z := by
  have h1 : 0 < ‖pantsMap k z‖ := norm_pos_iff.2 (mem_pants.1 (pantsMap_mem hz k)).1
  refine ⟨(Circle.exp (pantsMap k z).arg)⁻¹, ?_⟩
  have h2 : Real.exp (-(2 * π * pantsHeight k z)) = 4 * ‖pantsMap k z‖ := by
    rw [pantsHeight, mul_div_cancel₀ _ two_pi_pos.ne', neg_neg, Real.exp_log (by positivity)]
  rw [endPoint, h2, mul_div_cancel_left₀ _ (by norm_num), inv_inv, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I, pantsMap_pantsMap]

theorem pantsHeight_nonneg_iff {k : Fin 3} {z : ℂ} (hz : z ∈ pants) :
    0 ≤ pantsHeight k z ↔ ‖pantsMap k z‖ ≤ 1 / 4 := by
  have h1 : 0 < ‖pantsMap k z‖ := norm_pos_iff.2 (mem_pants.1 (pantsMap_mem hz k)).1
  rw [pantsHeight, le_div_iff₀ two_pi_pos, zero_mul, neg_nonneg,
    Real.log_nonpos_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The times on the other ends are negative. -/
theorem pantsHeight_neg {k l : Fin 3} (hkl : l ≠ k) {z : ℂ} (hz : z ∈ pants)
    (h : 0 ≤ pantsHeight k z) : pantsHeight l z < 0 := by
  rw [← not_le, pantsHeight_nonneg_iff hz, not_le]
  rw [pantsHeight_nonneg_iff hz] at h
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 (mem_pants.1 hz).1
  have h1 := norm_sub_norm_le 1 z
  have h2 := norm_sub_norm_le z 1
  have h3 := norm_sub_le 1 (1 - z)
  rw [sub_sub_cancel] at h3
  rw [norm_one] at h1 h2 h3
  rw [norm_sub_rev z 1] at h2
  have key : ∀ {c : ℝ}, 0 < c → ‖z⁻¹‖ ≤ c → c⁻¹ ≤ ‖z‖ := fun {c} hc h => by
    rw [norm_inv] at h
    exact inv_le_of_inv_le₀ h0 h
  have key' : ∀ {c : ℝ}, 0 < c → ‖z‖ < c → c⁻¹ < ‖z⁻¹‖ := fun {c} hc h => by
    rw [norm_inv]
    exact (inv_lt_inv₀ hc h0).2 h
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · show 1 / 4 < ‖1 - z‖
    have h' : ‖z‖ ≤ 1 / 4 := h
    linarith
  · show 1 / 4 < ‖z⁻¹‖
    have h' : ‖z‖ ≤ 1 / 4 := h
    have := key' (c := 1) one_pos (by linarith)
    linarith
  · show 1 / 4 < ‖z‖
    have h' : ‖1 - z‖ ≤ 1 / 4 := h
    linarith
  · exact absurd rfl hkl
  · show 1 / 4 < ‖z⁻¹‖
    have h' : ‖1 - z‖ ≤ 1 / 4 := h
    have := key' (c := 2) two_pos (by linarith)
    linarith
  · show 1 / 4 < ‖z‖
    have := key (c := 1 / 4) (by norm_num) h
    norm_num at this
    linarith
  · show 1 / 4 < ‖1 - z‖
    have := key (c := 1 / 4) (by norm_num) h
    norm_num at this
    linarith
  · exact absurd rfl hkl

/-- The time on the ends. -/
def pantsTime (z : ℂ) : ℝ := ∑ k, (lateTime (pantsHeight k z) + 1) - 1

theorem pantsTime_eq {k : Fin 3} {z : ℂ} (hz : z ∈ pants) (h : 0 ≤ pantsHeight k z) :
    pantsTime z = lateTime (pantsHeight k z) := by
  rw [pantsTime, Finset.sum_eq_single k (fun l _ hl => by
    rw [lateTime_of_nonpos (pantsHeight_neg hl hz h).le, neg_add_cancel])
    fun h => absurd (Finset.mem_univ k) h, add_sub_cancel_right]

/-- The time on the end `k`. -/
theorem pantsTime_pantsMap (k : Fin 3) {t : ℝ} (ht : 0 ≤ t) (x : Circle) :
    pantsTime (pantsMap k (endPoint (t + 2) x)) = t := by
  have h1 := pantsHeight_endPoint k (t + 2) x
  have h2 : (0 : ℝ) ≤ t + 2 := by linarith
  rw [pantsTime_eq (k := k) (pantsMap_mem (endPoint_mem h2 x) k) (by rwa [h1]), h1,
    lateTime_of_ge (by linarith), add_sub_cancel_right]

/-- The points with positive time are those of the ends. -/
theorem exists_pantsMap_eq {z : ℂ} (hz : z ∈ pants) (h : 0 < pantsTime z) :
    ∃ k x, pantsMap k (endPoint (pantsTime z + 2) x) = z := by
  by_cases h1 : ∃ k, 0 ≤ pantsHeight k z
  · obtain ⟨k, hk⟩ := h1
    have h2 := pantsTime_eq hz hk
    have h3 : 2 ≤ pantsHeight k z := by
      by_contra h3
      exact (lateTime_nonpos (not_le.1 h3).le).not_gt (h2 ▸ h)
    rw [lateTime_of_ge h3] at h2
    obtain ⟨x, hx⟩ := exists_pantsMap_endPoint_eq k hz
    exact ⟨k, x, by rwa [h2, sub_add_cancel]⟩
  · simp only [not_exists, not_le] at h1
    have h2 : pantsTime z = -1 := by
      rw [pantsTime, Finset.sum_eq_zero fun k _ => by
        rw [lateTime_of_nonpos (h1 k).le, neg_add_cancel], zero_sub]
    linarith

/-! ### Derivatives -/

theorem contDiffAt_pantsMap (k : Fin 3) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (pantsMap k) z := by
  fin_cases k
  · exact contDiffAt_id
  · exact contDiffAt_const.sub contDiffAt_id
  · exact (contDiffAt_inv ℂ hz).restrict_scalars ℝ

theorem contDiffAt_pantsHeight (k : Fin 3) {z : ℂ} (hz : z ∈ pants) :
    ContDiffAt ℝ ∞ (pantsHeight k) z := by
  have h1 : pantsMap k z ≠ 0 := (mem_pants.1 (pantsMap_mem hz k)).1
  have h2 : ContDiffAt ℝ ∞ (fun z => 4 * ‖pantsMap k z‖) z :=
    contDiffAt_const.mul ((contDiffAt_pantsMap k (mem_pants.1 hz).1).norm ℝ h1)
  exact (h2.log (by positivity)).neg.div_const _

theorem contDiffAt_pantsTime {z : ℂ} (hz : z ∈ pants) : ContDiffAt ℝ ∞ pantsTime z :=
  (ContDiffAt.sum fun k _ => (contDiff_lateTime.contDiffAt.comp z
    (contDiffAt_pantsHeight k hz)).add contDiffAt_const).sub contDiffAt_const

theorem pantsDeriv_mul (k : Fin 3) {z : ℂ} (hz : z ≠ 0) :
    pantsDeriv k (pantsMap k z) * pantsDeriv k z = 1 := by
  fin_cases k <;> simp [pantsDeriv, pantsMap, hz]

/-- The slope of the time on an end. -/
theorem abs_fderiv_pantsHeight_le (k : Fin 3) {z : ℂ} (hz : z ∈ pants) (v : ℂ) :
    |fderiv ℝ (pantsHeight k) z v| ≤ ‖pantsDeriv k z‖ * ‖v‖ / (2 * π * ‖pantsMap k z‖) := by
  have h1 : pantsMap k z ≠ 0 := (mem_pants.1 (pantsMap_mem hz k)).1
  have h2 : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) (pantsMap k z))
      (pantsMap k z) := ((contDiffAt_norm ℝ h1 (n := ∞)).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp z ((hasDerivAt_pantsMap k (mem_pants.1 hz).1).hasFDerivAt.restrictScalars ℝ)
  have h4 := ((h3.const_mul (4 : ℝ)).log (mul_ne_zero four_ne_zero
    (norm_ne_zero_iff.2 h1))).neg.mul_const (2 * π)⁻¹
  have h5 : HasFDerivAt (pantsHeight k) _ z := h4
  have h6 : ‖fderiv ℝ (fun w : ℂ => ‖w‖) (pantsMap k z)‖ ≤ 1 :=
    (norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm).trans_eq NNReal.coe_one
  have h7 : ‖fderiv ℝ (fun w : ℂ => ‖w‖) (pantsMap k z) (v * pantsDeriv k z)‖ ≤
      1 * ‖v * pantsDeriv k z‖ := ContinuousLinearMap.le_of_opNorm_le _ h6 _
  have h8 : 0 < ‖pantsMap k z‖ := norm_pos_iff.2 h1
  have h9 : fderiv ℝ (pantsHeight k) z v = -(fderiv ℝ (fun w : ℂ => ‖w‖) (pantsMap k z)
      (v * pantsDeriv k z) / (2 * π * ‖pantsMap k z‖)) := by
    rw [h5.fderiv]
    simp
    field_simp
  rw [norm_mul, one_mul, mul_comm ‖v‖] at h7
  rw [h9, abs_neg, abs_div, abs_of_pos (a := 2 * π * ‖pantsMap k z‖) (by positivity)]
  exact div_le_div_of_nonneg_right h7 (by positivity)

/-- Derivatives of restrictions of functions on the plane. -/
theorem frameDeriv_pantsFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ → V}
    {z : pants} (hf : DifferentiableAt ℝ f z) (i : Fin 2) :
    frameDeriv pantsFrame i (fun z : pants => f z) z =
      fderiv ℝ f z (pantsScale z • (![1, Complex.I] i : ℂ)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : pants → ℂ) z :=
    (contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp)
  have h2 := hf.hasFDerivAt.hasMFDerivAt.comp z h1.hasMFDerivAt
  rw [mfderiv_opens_subtype_val] at h2
  exact congrArg (fun L : ℂ →L[ℝ] V => L (pantsScale z • (![1, Complex.I] i : ℂ))) h2.mfderiv

/-- **The time on the ends has slope at most one.** -/
theorem abs_frameDeriv_pantsTime_le (i : Fin 2) (z : pants) :
    |frameDeriv pantsFrame i (fun z : pants => pantsTime z) z| ≤ 1 := by
  have h1 : HasFDerivAt pantsTime (∑ k, smoothTransition (pantsHeight k z / 2) •
      fderiv ℝ (pantsHeight k) z) (z : ℂ) :=
    (HasFDerivAt.fun_sum fun k _ => ((hasDerivAt_lateTime _).comp_hasFDerivAt (z : ℂ)
      ((contDiffAt_pantsHeight k z.2).differentiableAt (by simp)).hasFDerivAt).add_const
        1).sub_const 1
  have h2 : frameDeriv pantsFrame i (fun z : pants => pantsTime z) z =
      ∑ k, smoothTransition (pantsHeight k z / 2) *
        fderiv ℝ (pantsHeight k) z (pantsScale z • (![1, Complex.I] i : ℂ)) := by
    rw [frameDeriv_pantsFrame h1.differentiableAt, h1.fderiv]
    simp
  rw [h2]
  by_cases h3 : ∃ k, 0 < pantsHeight k z
  · obtain ⟨k, hk⟩ := h3
    rw [Finset.sum_eq_single k (fun l _ hl => by
      rw [smoothTransition.zero_of_nonpos (by linarith [pantsHeight_neg hl z.2 hk.le]), zero_mul])
      fun h => absurd (Finset.mem_univ k) h, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    refine mul_le_one₀ (smoothTransition.le_one _) (abs_nonneg _)
      ((abs_fderiv_pantsHeight_le k z.2 _).trans_eq ?_)
    have h4 : pantsMap k z ≠ 0 := (mem_pants.1 (pantsMap_mem z.2 k)).1
    have h5 := pantsScale_pantsMap k h4 ((pantsHeight_nonneg_iff z.2).1 hk.le)
    have h6 := congrArg norm (pantsDeriv_mul k (mem_pants.1 z.2).1)
    have h7 : ‖(![1, Complex.I] i : ℂ)‖ = 1 := by fin_cases i <;> simp
    rw [norm_mul, norm_one] at h6
    rw [pantsMap_pantsMap] at h5
    rw [norm_smul, h7, mul_one, norm_of_nonneg (pantsScale_pos z.2).le, h5]
    have h8 : 0 < ‖pantsMap k z‖ := norm_pos_iff.2 h4
    rw [div_eq_one_iff_eq (by positivity)]
    linear_combination 2 * π * ‖pantsMap k z‖ * h6
  · simp only [not_exists, not_lt] at h3
    rw [Finset.sum_eq_zero fun k _ => by
      rw [smoothTransition.zero_of_nonpos (by linarith [h3 k]), zero_mul], abs_zero]
    exact zero_le_one

theorem contMDiff_pantsTime : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : pants => pantsTime z := fun z =>
  ContMDiffAt.comp (g := pantsTime) z (contDiffAt_pantsTime z.2).contMDiffAt
    (contMDiff_subtype_val z)

/-- The parts with bounded time are compact. -/
theorem isCompact_pantsTime_le (r : ℝ) : IsCompact {z : pants | pantsTime z ≤ r} := by
  let δ : ℝ := Real.exp (-(2 * π * (max r 0 + 2))) / 4
  have hδ : 0 < δ := by positivity
  let C : Set ℂ := Metric.closedBall 0 δ⁻¹ ∩ ({z | δ ≤ ‖z‖} ∩ {z | δ ≤ ‖1 - z‖})
  have hC : IsCompact C := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id).norm))
  have hCp : C ⊆ range (Subtype.val : pants → ℂ) := fun z hz => by
    refine ⟨⟨z, mem_pants.2 ⟨fun h => ?_, fun h => ?_⟩⟩, rfl⟩
    · have h1 : δ ≤ ‖z‖ := hz.2.1
      rw [h, norm_zero] at h1
      linarith
    · have h1 : δ ≤ ‖1 - z‖ := hz.2.2
      rw [h, sub_self, norm_zero] at h1
      linarith
  refine ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff hCp).2 hC).of_isClosed_subset
    (isClosed_le contMDiff_pantsTime.continuous continuous_const) fun z hz => ?_
  have h1 : ∀ k, δ ≤ ‖pantsMap k z‖ := fun k => by
    by_contra h1
    have h2 : 0 < ‖pantsMap k z‖ := norm_pos_iff.2 (mem_pants.1 (pantsMap_mem z.2 k)).1
    have h3 : max r 0 + 2 < pantsHeight k z := by
      rw [pantsHeight, lt_div_iff₀ two_pi_pos, lt_neg, Real.log_lt_iff_lt_exp (by positivity)]
      have h4 : -((max r 0 + 2) * (2 * π)) = -(2 * π * (max r 0 + 2)) := by ring
      rw [h4]
      have h5 := not_le.1 h1
      simp only [δ] at h5
      linarith
    have h4 : (0 : ℝ) ≤ max r 0 := le_max_right _ _
    have h5 := pantsTime_eq z.2 (k := k) (by linarith)
    rw [lateTime_of_ge (by linarith)] at h5
    have h6 : pantsTime z ≤ r := hz
    have h7 : r ≤ max r 0 := le_max_left _ _
    linarith
  refine ⟨mem_closedBall_zero_iff.2 ?_, h1 0, h1 1⟩
  have h2 : δ ≤ ‖(z : ℂ)⁻¹‖ := h1 2
  rw [norm_inv] at h2
  exact le_inv_of_le_inv₀ hδ h2

end FurtherProofs.PropertyP
