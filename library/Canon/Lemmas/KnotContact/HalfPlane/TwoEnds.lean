/-
The equation on the half plane without the origin, with decay at both ends.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Winding
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The equation on the half plane with two ends

The map `z ↦ -z⁻¹` exchanges the ends of the closed half plane without the origin; in strip
coordinates it is `endFlip`, `w ↦ -w + π i`.  The equation with real boundary values is solved by
cutting the right-hand side into a part near each end.

## Main statements

* `KnotContact.isExpDecaying_neg_one_of_flip`: decay at the left end is decay at the right one
  after the flip.
* `KnotContact.exists_two_ends_solution`: solutions in two parts, one for each end.
-/

open Set Filter Metric
open scoped ContDiff Topology ComplexConjugate Pointwise
open Complex (I)

noncomputable section

namespace KnotContact

/-- The exchange of the two ends of the strip. -/
def endFlip (w : ℂ) : ℂ :=
  -w + (Real.pi : ℂ) * I

theorem endFlip_endFlip (w : ℂ) : endFlip (endFlip w) = w := by simp [endFlip]

theorem endFlip_mem {w : ℂ} (hw : w ∈ endStrip) : endFlip w ∈ endStrip := by
  obtain ⟨h1, h2⟩ := hw
  constructor <;> simp [endFlip] <;> linarith

theorem exp_endFlip (w : ℂ) : Complex.exp (endFlip w) = -(Complex.exp w)⁻¹ := by
  rw [endFlip, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, mul_neg_one]

theorem mapsTo_negInv_upperHalf : MapsTo (fun z : ℂ => -z⁻¹) upperHalf upperHalf := by
  intro z (hz : 0 ≤ z.im)
  show 0 ≤ (-z⁻¹).im
  simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hz (Complex.normSq_nonneg z)

theorem norm_iteratedFDerivWithin_endFlip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℂ → F) (n : ℕ) {w : ℂ} (hw : w ∈ endStrip) :
    ‖iteratedFDerivWithin ℝ n (fun v => h (endFlip v)) endStrip w‖ =
      ‖iteratedFDerivWithin ℝ n h endStrip (endFlip w)‖ := by
  set p : ℂ := (Real.pi : ℂ) * I
  set T : Set ℂ := -p +ᵥ endStrip
  have hmem : ∀ v, v ∈ T ↔ v + p ∈ endStrip := fun v => by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm]
  have hpre : (LinearIsometryEquiv.neg ℝ (E := ℂ)) ⁻¹' T = endStrip := by
    ext v
    simp only [Set.mem_preimage, hmem, LinearIsometryEquiv.coe_neg]
    exact ⟨fun e => by simpa [endFlip, p] using endFlip_mem e, fun e => endFlip_mem e⟩
  have hU : UniqueDiffOn ℝ T := by
    refine uniqueDiffOn_convex (((convex_halfSpace_im_ge 0).inter
      (convex_halfSpace_im_le Real.pi)).vadd _) ⟨((-(Real.pi / 2) : ℝ) : ℂ) * I, ?_⟩
    refine interior_maximal (t := {v : ℂ | -Real.pi < v.im ∧ v.im < 0}) (fun v hv => ?_)
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)) (by simp [Real.pi_pos])
    rw [hmem]
    obtain ⟨h1, h2⟩ : -Real.pi < v.im ∧ v.im < 0 := hv
    constructor <;> simp [p] <;> linarith
  have hx : (LinearIsometryEquiv.neg ℝ (E := ℂ)) w ∈ T := by
    rw [hmem]
    exact endFlip_mem hw
  have := (LinearIsometryEquiv.neg ℝ (E := ℂ)).norm_iteratedFDerivWithin_comp_right
    (fun z => h (z + p)) hU hx n
  rw [hpre] at this
  refine this.trans ?_
  rw [iteratedFDerivWithin_comp_add_right, vadd_vadd, add_neg_cancel, zero_vadd]
  rfl

/-- Decay at the left end is decay at the right end after the flip. -/
theorem isExpDecaying_neg_one_of_flip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ → F} (h : IsExpBelow 0 fun w => g (endFlip w)) : IsExpDecaying (-1) g := by
  intro n
  obtain ⟨δ, hδ, hb⟩ := h n
  obtain ⟨C, R, hC⟩ := hb.2 n le_rfl
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  have e : g = fun v => (fun u => g (endFlip u)) (endFlip v) := funext fun v => by
    simp [endFlip_endFlip]
  rw [e]
  refine (norm_iteratedFDerivWithin_endFlip (fun u => g (endFlip u)) n hw).le.trans ?_
  have hre : (endFlip w).re = -1 * w.re := by simp [endFlip]
  have := hC (endFlip w) (endFlip_mem hw) (by rw [hre]; exact hr)
  rwa [hre, zero_sub] at this

/-- Decay at the left end, carried to the right one by the flip. -/
theorem IsExpDecaying.comp_endFlip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ → F} (h : IsExpDecaying (-1) g) (hg : ContDiffOn ℝ ∞ g endStrip) :
    IsExpBelow 0 fun w => g (endFlip w) := by
  refine isExpBelow_zero_iff.2 ⟨hg.comp ((contDiff_neg.add contDiff_const).contDiffOn)
    fun w hw => endFlip_mem hw, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := h n
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  rw [norm_iteratedFDerivWithin_endFlip g n hw]
  have hre : -1 * (endFlip w).re = 1 * w.re := by simp [endFlip]
  have := hC (endFlip w) (endFlip_mem hw) (by rw [hre]; exact hr)
  rwa [hre] at this

/-- The exchange at the exponential of a point of the strip. -/
theorem hasFDerivWithinAt_comp_endFlip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℂ → F} {L : ℂ →L[ℝ] F} {w : ℂ}
    (hd : HasFDerivWithinAt h L upperHalf (Complex.exp (endFlip w))) :
    HasFDerivWithinAt (fun v => h (Complex.exp (endFlip v)))
      (L.comp (ContinuousLinearMap.mul ℝ ℂ (-(Complex.exp (endFlip w))))) endStrip w := by
  have h1 : HasDerivAt (fun v => Complex.exp (endFlip v)) (-(Complex.exp (endFlip w))) w := by
    have := ((hasDerivAt_id w).neg.add_const ((Real.pi : ℂ) * I)).cexp
    simpa [endFlip] using this
  refine (hd.comp w (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    fun v hv => mapsTo_exp_upperHalf (endFlip_mem hv)).congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  simp [mul_comm]

/-- A smooth function on the half plane is bounded with all derivatives at the end that the
exchange carries to the origin. -/
theorem isExpBound_comp_endFlip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℂ → F}
    (hs : ContDiffOn ℝ ∞ h upperHalf) (n : ℕ) :
    IsExpBound n 0 fun w => h (Complex.exp (endFlip w)) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : ℂ) 1).inter_left
      (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
      (hs.continuousOn.norm.mono inter_subset_left)).bddAbove
    refine isExpBound_zero_of_le (hs.continuousOn.comp
      ((Complex.continuous_exp.comp (continuous_neg.add continuous_const)).continuousOn)
      fun w hw => mapsTo_exp_upperHalf (endFlip_mem hw)) (C := C) (R := 0) fun w hw hr => ?_
    rw [zero_mul, Real.exp_zero, mul_one]
    refine hC ⟨_, ⟨mapsTo_exp_upperHalf (endFlip_mem hw), ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, exp_endFlip, norm_neg, norm_inv, Complex.norm_exp]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp hr)
  | succ n ih =>
    have h0 : IsExpBound 0 0 fun w => h (Complex.exp (endFlip w)) :=
      (ih hs).mono (Nat.zero_le n) le_rfl
    have hf : IsExpBound n 0 fun w => fderivWithin ℝ h upperHalf (Complex.exp (endFlip w)) :=
      ih (hs.fderivWithin uniqueDiffOn_upperHalf (by simp))
    have he : IsExpBound n (-1) fun w : ℂ =>
        ContinuousLinearMap.mul ℝ ℂ (-(Complex.exp (endFlip w))) := by
      refine ((isExpBound_exp (-1) n).clm_comp (ContinuousLinearMap.mul ℝ ℂ)).congr fun w _ => ?_
      rw [exp_endFlip]
      simp [Complex.exp_neg]
    refine h0.succ (fun w hw => hasFDerivWithinAt_comp_endFlip
      ((hs _ (mapsTo_exp_upperHalf (endFlip_mem hw))).differentiableWithinAt
        (by simp)).hasFDerivWithinAt) ?_
    exact (hf.bilinear he (ContinuousLinearMap.compL ℝ ℂ ℂ F)).mono le_rfl (by norm_num)

/-- If it vanishes at the origin it decays at the rate one there. -/
theorem isExpBound_comp_endFlip_of_zero {h : ℂ → ℂ} (hs : ContDiffOn ℝ ∞ h upperHalf)
    (h0 : h 0 = 0) (n : ℕ) : IsExpBound n (-1) fun w => h (Complex.exp (endFlip w)) := by
  have hzero : IsExpBound 0 (-1) fun w => h (Complex.exp (endFlip w)) := by
    have hK : IsCompact (upperHalf ∩ closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (((hs.fderivWithin uniqueDiffOn_upperHalf
      (m := ∞) (by simp)).continuousOn.norm).mono inter_subset_left)).bddAbove
    have hlip : ∀ z ∈ upperHalf ∩ closedBall (0 : ℂ) 1, ‖h z‖ ≤ M * ‖z‖ := fun z hz => by
      have hcv : Convex ℝ (upperHalf ∩ closedBall (0 : ℂ) 1) :=
        (convex_halfSpace_im_ge 0).inter (convex_closedBall 0 1)
      have := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := h)
        (f' := fderivWithin ℝ h upperHalf)
        (fun x hx => ((hs x hx.1).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono
          inter_subset_left) (fun x hx => hM ⟨x, hx, rfl⟩)
        ⟨show (0 : ℝ) ≤ (0 : ℂ).im by simp, mem_closedBall_self zero_le_one⟩ hz
      simpa [h0] using this
    refine isExpBound_zero_of_le ((isExpBound_comp_endFlip hs 0).1.continuousOn) (C := M) (R := 0)
      fun w hw hr => (hlip _ ⟨mapsTo_exp_upperHalf (endFlip_mem hw), ?_⟩).trans (le_of_eq ?_)
    · rw [mem_closedBall_zero_iff, exp_endFlip, norm_neg, norm_inv, Complex.norm_exp]
      exact inv_le_one_of_one_le₀ (Real.one_le_exp hr)
    · rw [exp_endFlip, norm_neg, norm_inv, Complex.norm_exp, neg_one_mul, Real.exp_neg]
  induction n with
  | zero => exact hzero
  | succ n _ =>
    have hf : IsExpBound n 0 fun w => fderivWithin ℝ h upperHalf (Complex.exp (endFlip w)) :=
      isExpBound_comp_endFlip (hs.fderivWithin uniqueDiffOn_upperHalf (by simp)) n
    have he : IsExpBound n (-1) fun w : ℂ =>
        ContinuousLinearMap.mul ℝ ℂ (-(Complex.exp (endFlip w))) := by
      refine ((isExpBound_exp (-1) n).clm_comp (ContinuousLinearMap.mul ℝ ℂ)).congr fun w _ => ?_
      rw [exp_endFlip]
      simp [Complex.exp_neg]
    refine hzero.succ (fun w hw => hasFDerivWithinAt_comp_endFlip
      ((hs _ (mapsTo_exp_upperHalf (endFlip_mem hw))).differentiableWithinAt
        (by simp)).hasFDerivWithinAt) ?_
    exact (hf.bilinear he (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ)).mono le_rfl (by norm_num)

/-- The equation with real boundary values on the half plane without the origin: for a right-hand
side below the rate `m₁ - β₁` at infinity and, carried to infinity by the exchange, below
`m₀ - β₀`, a solution is a part for either end, read in the coordinate of that end. -/
theorem exists_two_ends_solution (m₁ m₀ : ℕ) {β₁ β₀ : ℝ} (h₁ : 1 ≤ β₁) (h₁' : β₁ < 2)
    (h₀ : 1 ≤ β₀) (h₀' : β₀ < 2) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g (upperHalf \ {0}))
    (hb₁ : IsExpBelow ((m₁ : ℝ) - β₁) fun w => g (Complex.exp w))
    (hb₀ : IsExpBelow ((m₀ : ℝ) - β₀) fun w =>
      g (Complex.exp (endFlip w)) * conj (Complex.exp (((-1 : ℝ) : ℂ) * w)) ^ 2) :
    ∃ A B : ℂ → ℂ, ContDiffOn ℝ ∞ A upperHalf ∧ ContDiffOn ℝ ∞ B upperHalf ∧
      (∀ s : ℝ, (A s).im = 0 ∧ (B s).im = 0) ∧
      IsExpBelow ((m₁ : ℝ) + (1 - β₁)) (fun w => A (Complex.exp w)) ∧
      IsExpBelow ((m₀ : ℝ) + (1 - β₀)) (fun w => B (Complex.exp w)) ∧
      ∀ a b : ℂ, ∀ z ∈ upperHalf, z ≠ 0 →
        fderivWithin ℝ (fun v => A v - a + (B (-v⁻¹) - b)) upperHalf z 1 +
          I * fderivWithin ℝ (fun v => A v - a + (B (-v⁻¹) - b)) upperHalf z I = g z := by
  set g₁ : ℂ → ℂ := fun z => Real.smoothTransition (‖z‖ - 1) • g z with hg₁
  set g₀ : ℂ → ℂ := fun z => g z - g₁ z with hg₀
  set gt : ℂ → ℂ := fun ζ => g₀ (-ζ⁻¹) * (conj ζ ^ 2)⁻¹ with hgt
  have hne : ∀ {z : ℂ}, z ∈ upperHalf → z ≠ 0 → upperHalf \ {0} ∈ 𝓝[upperHalf] z := fun hz h0 =>
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h0)
  have hgz : ∀ {z : ℂ}, z ∈ upperHalf → z ≠ 0 → ContDiffWithinAt ℝ ∞ g upperHalf z := fun hz h0 =>
    (hg _ ⟨hz, h0⟩).mono_of_mem_nhdsWithin (hne hz h0)
  have hg₁z : ∀ {z : ℂ}, z ∈ upperHalf → z ≠ 0 → ContDiffWithinAt ℝ ∞ g₁ upperHalf z :=
    fun hz h0 => (((Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_norm ℝ h0).sub contDiffAt_const))).contDiffWithinAt).smul (hgz hz h0)
  have hs₁ : ContDiffOn ℝ ∞ g₁ upperHalf := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ (by simp [g₁])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with v hv
      rw [mem_ball_zero_iff] at hv
      simp [g₁, Real.smoothTransition.zero_of_nonpos (by linarith : ‖v‖ - 1 ≤ 0)]
    · exact hg₁z hz h0
  have hfar : ∀ z : ℂ, 2 ≤ ‖z‖ → g₀ z = 0 := fun z hz => by
    simp [g₀, g₁, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ ‖z‖ - 1)]
  have hnear : ∀ z : ℂ, ‖z‖ ≤ 1 → g₀ z = g z := fun z hz => by
    simp [g₀, g₁, Real.smoothTransition.zero_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]
  have hst : ContDiffOn ℝ ∞ gt upperHalf := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | h0
    · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ (by simp [gt])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ)
        (show (0 : ℝ) < 1 / 2 by norm_num))] with v hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simp [gt]
      · rw [mem_ball_zero_iff] at hv
        have : 2 ≤ ‖-v⁻¹‖ := by
          rw [norm_neg, norm_inv, le_inv_comm₀ two_pos (norm_pos_iff.2 hv0)]
          linarith
        simp [gt, hfar _ this]
    · have h0' : -ζ⁻¹ ≠ 0 := by simpa using h0
      have hm := mapsTo_negInv_upperHalf hζ
      refine ContDiffWithinAt.mul (((hgz hm h0').sub (hg₁z hm h0')).comp ζ
        ((contDiffAt_id.inv h0).neg.contDiffWithinAt) mapsTo_negInv_upperHalf) ?_
      exact (((Complex.conjCLE.contDiff.contDiffAt).pow 2).inv
        (by simpa using h0)).contDiffWithinAt
  have hb₁' : IsExpBelow ((m₁ : ℝ) - β₁) fun w => g₁ (Complex.exp w) := fun n => by
    obtain ⟨δ, hδ, hb⟩ := hb₁ n
    refine ⟨δ, hδ, hb.congr_far (R := 1) ((hs₁.of_le (by exact_mod_cast le_top)).comp
      (Complex.contDiff_exp (𝕜 := ℝ) (n := n)).contDiffOn mapsTo_exp_upperHalf) fun w _ hr => ?_⟩
    have h2 : (2 : ℝ) ≤ ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      linarith [Real.add_one_le_exp w.re]
    simp [g₁, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ ‖Complex.exp w‖ - 1)]
  have hb₀' : IsExpBelow ((m₀ : ℝ) - β₀) fun w => gt (Complex.exp w) := fun n => by
    obtain ⟨δ, hδ, hb⟩ := hb₀ n
    refine ⟨δ, hδ, hb.congr_far (R := 0) ((hst.of_le (by exact_mod_cast le_top)).comp
      (Complex.contDiff_exp (𝕜 := ℝ) (n := n)).contDiffOn mapsTo_exp_upperHalf) fun w _ hr => ?_⟩
    have h1 : ‖Complex.exp (endFlip w)‖ ≤ 1 := by
      rw [exp_endFlip, norm_neg, norm_inv, Complex.norm_exp]
      exact inv_le_one_of_one_le₀ (Real.one_le_exp hr)
    simp [gt, ← exp_endFlip, hnear _ h1, Complex.exp_neg, map_inv₀]
  obtain ⟨A, hA, hAr, hAe, hAb⟩ := exists_real_solution m₁ h₁ h₁' hs₁ hb₁'
  obtain ⟨B, hB, hBr, hBe, hBb⟩ := exists_real_solution m₀ h₀ h₀' hst hb₀'
  refine ⟨A, B, hA, hB, fun s => ⟨hAr s, hBr s⟩, hAb, hBb, fun a b z hz h0 => ?_⟩
  have hm := mapsTo_negInv_upperHalf hz
  have hμ : HasDerivAt (fun v : ℂ => -v⁻¹) ((z ^ 2)⁻¹) z := by
    have := (hasDerivAt_inv h0).neg
    rw [neg_neg] at this
    exact this
  set L := fderivWithin ℝ B upperHalf (-z⁻¹) with hL
  have dA := ((hA z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt.sub_const a
  have dB := (((hB _ hm).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z
    (hμ.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt mapsTo_negInv_upperHalf).sub_const b
  have d := (dA.fun_add dB).fderivWithin (uniqueDiffOn_upperHalf z hz)
  simp only [Function.comp_apply] at d
  rw [d]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul]
  set c := (z ^ 2)⁻¹ with hc
  have hlin : ∀ p : ℂ, L p = (p.re : ℂ) * L 1 + (p.im : ℂ) * L I := fun p => by
    conv_lhs => rw [show p = p.re • (1 : ℂ) + p.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have e1 := hAe z hz
  have e2 : L 1 + I * L I = gt (-z⁻¹) := hBe _ hm
  have e3 : conj c * gt (-z⁻¹) = g₀ z := by
    simp only [gt, c, inv_neg, inv_inv, neg_neg, map_neg, map_inv₀, map_pow, neg_sq, inv_pow]
    have : conj z ≠ 0 := by simpa using h0
    field_simp
  have e4 : g₁ z + g₀ z = g z := by simp [g₀]
  have hcc : conj c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hlin c, hlin (I * c)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add, Complex.ofReal_neg]
  linear_combination e1 + conj c * e2 + e3 + e4 - (L 1 + I * L I) * hcc +
    (c.im : ℂ) * (L I) * Complex.I_mul_I

end KnotContact

end
