/-
A tube is made thin off a part of its core.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.RadialTube

/-!
# Thin tubes

A tube in a manifold is squeezed towards its core by an isotopy inside the tube, except near one
point of the core.

## Main definitions and results

* `FurtherNotions.KirbySlide.squeeze ε s`: the factor by which the tube becomes thinner.
* `FurtherNotions.KirbySlide.IsTube.exists_squeeze`: the isotopy.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

open Manifold

/-- A factor between `ε` and `1` which is `1` for `7 / 10 ≤ y` and `ε` for `y ≤ 1 / 2`. -/
def factor (ε y : ℝ) : ℝ :=
  1 - (1 - ε) * Real.smoothTransition (7 / 2 - 5 * y)

/-- From `7 / 10` on the factor is `1`. -/
theorem factor_of_le {ε y : ℝ} (hy : 7 / 10 ≤ y) : factor ε y = 1 := by
  rw [factor, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

/-- Up to `1 / 2` the factor is `ε`. -/
theorem factor_of_ge {ε y : ℝ} (hy : y ≤ 1 / 2) : factor ε y = ε := by
  rw [factor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The factor lies between `ε` and `1`. -/
theorem factor_mem {ε : ℝ} (hε : ε ≤ 1) (y : ℝ) : factor ε y ∈ Icc ε 1 := by
  have h0 := Real.smoothTransition.nonneg (7 / 2 - 5 * y)
  have h1 := Real.smoothTransition.le_one (7 / 2 - 5 * y)
  constructor <;> rw [factor] <;> nlinarith

/-- The factor by which a tube is squeezed at the parameter `s` of its core: it is `1` near the
integers and `ε` away from them. -/
def squeeze (ε s : ℝ) : ℝ :=
  factor ε (Real.cos (2 * Real.pi * s))

/-! ### Polar coordinates of a tube -/

/-- Polar coordinates round the axis: the circle of radius `2` is the core of the tube. -/
def ringPoint (z : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (polar (2 * Real.pi) (2 + z.2.1, z.1), z.2.2)

/-- The distance of a point from the axis in polar coordinates. -/
theorem norm_ringPoint {z : ℝ × ℝ × ℝ} (hz : -2 < z.2.1) : ‖(ringPoint z).1‖ = 2 + z.2.1 :=
  norm_polar _ (by linarith : 0 ≤ 2 + z.2.1)

/-- The real part of a point in polar coordinates. -/
theorem re_polar (c r s : ℝ) : (polar c (r, s)).re = r * Real.cos (c * s) := by
  rw [polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Polar coordinates are a local diffeomorphism away from the axis. -/
theorem isLocalDiffeomorphAt_ringPoint {z : ℝ × ℝ × ℝ} (hz : -2 < z.2.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ ringPoint z := by
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let T : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasFDerivAt (fun z => (2, 0) + A z) A z := A.hasFDerivAt.const_add _
  have e : (fun z : ℝ × ℝ × ℝ => ((2, 0) : ℝ × ℝ) + A z) = fun z => (2 + z.2.1, z.1) := by
    ext z <;> simp [A]
  rw [e] at h1
  have hb := bijective_polarFDeriv (c := 2 * Real.pi) (p := (2 + z.2.1, z.1)) (by positivity)
    (by linarith : 2 + z.2.1 ≠ 0)
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun y => ?_)
    (((hasFDerivAt_polar _ _).comp z h1).prodMk T.hasFDerivAt) ⟨fun v w h => ?_, fun w => ?_⟩
  · exact (((contDiff_polar _).comp ((contDiff_const.add
      (contDiff_fst.comp contDiff_snd)).prodMk contDiff_fst)).prodMk T.contDiff).contDiffAt
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hb.1 h2)
    exact Prod.ext h5 (Prod.ext h4 h3)
  · obtain ⟨v, hv⟩ := hb.2 w.1
    exact ⟨(v.2, v.1, w.2), Prod.ext hv rfl⟩

/-- Every point has polar coordinates. -/
theorem exists_ringPoint_eq (y : ℂ × ℝ) : ∃ s, ringPoint (s, ‖y.1‖ - 2, y.2) = y := by
  refine ⟨y.1.arg / (2 * Real.pi), Prod.ext ?_ rfl⟩
  show polar _ (2 + (‖y.1‖ - 2), _) = _
  rw [polar, add_sub_cancel, mul_div_cancel₀ _ (by positivity), Complex.norm_mul_exp_arg_mul_I]

/-- The squeezing in polar coordinates. -/
def ringSqueeze (ε : ℝ) (y : ℂ × ℝ) : ℂ × ℝ :=
  (((2 + factor ε (y.1.re / ‖y.1‖) * (‖y.1‖ - 2)) / ‖y.1‖) • y.1, y.2)

/-- In polar coordinates the squeezing multiplies the distance from the core by a factor that
depends on the angle. -/
theorem ringSqueeze_ringPoint (ε : ℝ) {z : ℝ × ℝ × ℝ} (hz : -2 < z.2.1) :
    ringSqueeze ε (ringPoint z) = ringPoint (z.1, squeeze ε z.1 * z.2.1, z.2.2) := by
  have h0 : 0 < 2 + z.2.1 := by linarith
  refine Prod.ext ?_ rfl
  have hr : (ringPoint z).1.re = (2 + z.2.1) * Real.cos (2 * Real.pi * z.1) := re_polar _ _ _
  rw [ringSqueeze, norm_ringPoint hz, hr, mul_div_cancel_left₀ _ h0.ne', add_sub_cancel_left]
  have e : ∀ r : ℝ, r • (ringPoint z).1 =
      ((r * (2 + z.2.1) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * z.1 : ℝ) * Complex.I) := fun r => by
    rw [Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    rfl
  refine (e _).trans ?_
  rw [div_mul_cancel₀ _ h0.ne']
  rfl

/-- Away from the axis a point determines its polar coordinates up to whole turns. -/
theorem ringPoint_eq_iff {z w : ℝ × ℝ × ℝ} (hz : -2 < z.2.1) (hw : -2 < w.2.1) :
    ringPoint z = ringPoint w ↔ z.2 = w.2 ∧ ∃ n : ℤ, z.1 = w.1 + n := by
  have h := polar_eq_iff (c := 2 * Real.pi) (p := (2 + z.2.1, z.1)) (q := (2 + w.2.1, w.1))
    (by linarith : 0 < 2 + z.2.1) (by linarith : 0 < 2 + w.2.1)
  have h1 : ∀ n : ℤ, 2 * Real.pi * z.1 = 2 * Real.pi * w.1 + n * (2 * Real.pi) ↔ z.1 = w.1 + n :=
    fun n => by
      rw [mul_comm (n : ℝ), ← mul_add]
      exact mul_right_inj' (by positivity)
  rw [Prod.ext_iff, Prod.ext_iff (x := z.2)]
  refine (and_congr h Iff.rfl).trans ?_
  simp only [add_right_inj, h1]
  exact and_right_comm

/-- The factor by which a tube is squeezed has the period `1`. -/
theorem squeeze_add_intCast (ε s : ℝ) (n : ℤ) : squeeze ε (s + n) = squeeze ε s := by
  rw [squeeze, mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi, squeeze]

/-- The factor by which a tube is squeezed lies between `ε` and `1`. -/
theorem squeeze_mem {ε : ℝ} (hε : ε ≤ 1) (s : ℝ) : squeeze ε s ∈ Icc ε 1 :=
  factor_mem hε _

/-- The squeezed tube does not reach the axis. -/
theorem neg_two_lt_squeeze_mul {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ) (hx : -2 < x) :
    -2 < squeeze ε s * x := by
  obtain ⟨h0, h1⟩ := squeeze_mem hε1 s
  obtain hx0 | hx0 := le_or_gt 0 x
  · nlinarith [mul_nonneg (hε.le.trans h0) hx0]
  · nlinarith

/-- Where the factor is `1` the squeezing fixes the points. -/
theorem ringSqueeze_eq_self {ε : ℝ} {y : ℂ × ℝ} (hy : y.1 ≠ 0)
    (h : factor ε (y.1.re / ‖y.1‖) = 1) : ringSqueeze ε y = y := by
  rw [ringSqueeze, h, one_mul, add_sub_cancel, div_self (norm_ne_zero_iff.2 hy), one_smul]

/-- In polar coordinates a sector round the positive real axis is a condition on the cosine of the
angle. -/
theorem mem_sector_iff {z : ℝ × ℝ × ℝ} (hz : -2 < z.2.1) :
    7 / 10 * ‖(ringPoint z).1‖ ≤ (ringPoint z).1.re ↔ 7 / 10 ≤ Real.cos (2 * Real.pi * z.1) := by
  have h0 : 0 < 2 + z.2.1 := by linarith
  have hr : (ringPoint z).1.re = (2 + z.2.1) * Real.cos (2 * Real.pi * z.1) := re_polar _ _ _
  rw [norm_ringPoint hz, hr, mul_comm, mul_le_mul_iff_right₀ h0]

/-- The squeezing is injective away from the axis. -/
theorem injOn_ringSqueeze {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    InjOn (ringSqueeze ε) {y | y.1 ≠ 0} := by
  intro y hy y' hy' h
  obtain ⟨s, hs⟩ := exists_ringPoint_eq y
  obtain ⟨s', hs'⟩ := exists_ringPoint_eq y'
  have hx : -2 < ‖y.1‖ - 2 := by linarith [norm_pos_iff.2 hy]
  have hx' : -2 < ‖y'.1‖ - 2 := by linarith [norm_pos_iff.2 hy']
  rw [← hs, ← hs', ringSqueeze_ringPoint ε hx, ringSqueeze_ringPoint ε hx',
    ringPoint_eq_iff (neg_two_lt_squeeze_mul hε hε1 _ hx)
      (neg_two_lt_squeeze_mul hε hε1 _ hx')] at h
  obtain ⟨h1, n, hn⟩ := h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  have hn' : s = s' + n := hn
  rw [← hs, ← hs']
  refine (ringPoint_eq_iff hx hx').2 ⟨Prod.ext ?_ h3, n, hn⟩
  have h4 : squeeze ε s * (‖y.1‖ - 2) = squeeze ε s' * (‖y'.1‖ - 2) := h2
  rw [hn', squeeze_add_intCast] at h4
  exact mul_left_cancel₀ (hε.trans_le (squeeze_mem hε1 s').1).ne' h4

/-- The factor by which a tube is squeezed is smooth. -/
theorem contDiff_squeeze (ε : ℝ) : ContDiff ℝ ∞ (squeeze ε) :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))))

/-- In the coordinates of the tube the squeezing is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_squeeze {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (z : ℝ × ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun z : ℝ × ℝ × ℝ => (z.1, squeeze ε z.1 * z.2.1, z.2.2)) z := by
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let T : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 := (((contDiff_squeeze ε).differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).mul X.hasFDerivAt
  have h0 := hε.trans_le (squeeze_mem hε1 z.1).1
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun y => ?_)
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk (h1.prodMk T.hasFDerivAt)) ?_
  · exact (contDiff_fst.prodMk ((((contDiff_squeeze ε).comp contDiff_fst).mul X.contDiff).prodMk
      T.contDiff)).contDiffAt
  refine ⟨fun v w h => ?_, fun w => ⟨(w.1, (w.2.1 - z.2.1 * (deriv (squeeze ε) z.1 * w.1)) /
    squeeze ε z.1, w.2.2), Prod.ext rfl (Prod.ext ?_ rfl)⟩⟩
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    have h6 : v.1 = w.1 := h2
    have h7 : squeeze ε z.1 * v.2.1 + z.2.1 * (deriv (squeeze ε) z.1 * v.1) =
        squeeze ε z.1 * w.2.1 + z.2.1 * (deriv (squeeze ε) z.1 * w.1) := h4
    rw [h6, add_left_inj] at h7
    exact Prod.ext h6 (Prod.ext (mul_left_cancel₀ h0.ne' h7) h5)
  · show squeeze ε z.1 * (_ / squeeze ε z.1) + z.2.1 * (deriv (squeeze ε) z.1 * w.1) = w.2.1
    rw [mul_div_cancel₀ _ h0.ne', sub_add_cancel]

/-- The derivative of the squeezing is bijective away from the axis. -/
theorem bijective_fderiv_ringSqueeze {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℂ × ℝ}
    (hy : y.1 ≠ 0) : Bijective (fderiv ℝ (ringSqueeze ε) y) := by
  obtain ⟨s, hs⟩ := exists_ringPoint_eq y
  have hx : -2 < ‖y.1‖ - 2 := by linarith [norm_pos_iff.2 hy]
  set z : ℝ × ℝ × ℝ := (s, ‖y.1‖ - 2, y.2)
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (ringSqueeze ε ∘ ringPoint) z := by
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((isLocalDiffeomorphAt_squeeze hε hε1 z).comp
      𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (isLocalDiffeomorphAt_ringPoint (neg_two_lt_squeeze_mul hε hε1 _ hx))) ?_
    filter_upwards [continuousAt_snd.fst.eventually (isOpen_Ioi.mem_nhds hx)] with w hw
    exact (ringSqueeze_ringPoint ε hw).symm
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (ringSqueeze ε) y := by
    rw [← hs]
    exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_ringPoint hx) h1
  rw [← mfderiv_eq_fderiv]
  exact (h2.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The squeezings with factors that move from `1` to `ε` form a smooth family away from the axis.
-/
theorem contDiffOn_ringSqueeze (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => ringSqueeze (1 - p.1 * (1 - ε)) p.2)
      (univ ×ˢ {y | y.1 ≠ 0}) := by
  have hN : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => ‖p.2.1‖) (univ ×ˢ {y | y.1 ≠ 0}) := fun p hp =>
    ((contDiffAt_norm ℝ hp.2).comp p (contDiff_fst.comp contDiff_snd).contDiffAt).contDiffWithinAt
  have h0 : ∀ p ∈ (univ : Set ℝ) ×ˢ {y : ℂ × ℝ | y.1 ≠ 0}, ‖p.2.1‖ ≠ 0 := fun p hp =>
    norm_ne_zero_iff.2 hp.2
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × ℝ => factor (1 - p.1 * (1 - ε)) (p.2.1.re / ‖p.2.1‖))
      (univ ×ˢ {y | y.1 ≠ 0}) :=
    contDiffOn_const.sub ((contDiff_const.sub (contDiff_const.sub
      (contDiff_fst.mul contDiff_const))).contDiffOn.mul
        (Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.sub
          (contDiffOn_const.mul (hre.contDiffOn.div hN h0)))))
  exact (((contDiffOn_const.add (hF.mul (hN.sub contDiffOn_const))).div hN h0).smul
    (contDiff_fst.comp contDiff_snd).contDiffOn).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn

/-- **The squeezing in polar coordinates** is the end of an isotopy with compact support. -/
theorem exists_isSupportedFamily_ringSqueeze {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Θ, IsSupportedFamily {y : ℂ × ℝ | |‖y.1‖ - 2| < 1 ∧ |y.2| < 1} Θ ∧
      (∀ y : ℂ × ℝ, 7 / 10 * ‖y.1‖ ≤ y.1.re → Θ 1 y = y) ∧
      ∀ y : ℂ × ℝ, |‖y.1‖ - 2| ≤ 4 / 5 → |y.2| ≤ 1 / 2 → Θ 1 y = ringSqueeze ε y := by
  have hε' : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - ε) ∧ 1 - s * (1 - ε) ≤ 1 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  let N : ℂ × ℝ → ℝ := fun y => ‖y.1‖ - 2
  have hN : Continuous N := continuous_fst.norm.sub continuous_const
  let K : Set (ℂ × ℝ) := {y | |N y| ≤ 4 / 5 ∧ |y.2| ≤ 1 / 2}
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : ℂ) 3).prod
      (isCompact_closedBall (0 : ℝ) 1)).of_isClosed_subset
      ((isClosed_le hN.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
      fun y hy => ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · have h1 := (abs_le.1 hy.1).2
      simp only [N] at h1
      linarith
    · exact hy.2.trans (by norm_num)
  have hK0 : ∀ y ∈ K, y.1 ≠ 0 := fun y hy h => by
    have h1 := hy.1
    simp only [N, h, norm_zero] at h1
    norm_num at h1
  have hpol : ∀ y ∈ K, ∃ s, -2 < N y ∧ ringPoint (s, N y, y.2) = y := fun y hy => by
    obtain ⟨s, hs⟩ := exists_ringPoint_eq y
    exact ⟨s, by linarith [(abs_le.1 hy.1).1], hs⟩
  let A : Set (ℂ × ℝ) := {y | 7 / 10 * ‖y.1‖ ≤ y.1.re}
  have hA : IsClosed A := isClosed_le (continuous_const.mul continuous_fst.norm)
    (Complex.continuous_re.comp continuous_fst)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, |N (ringSqueeze (1 - s * (1 - ε)) y)| < 1 ∧
      |(ringSqueeze (1 - s * (1 - ε)) y).2| < 1 := fun s hs y hy => by
    obtain ⟨r, hx, hr⟩ := hpol y hy
    have h1 := squeeze_mem (hε' s hs).2 r
    have h2 := neg_two_lt_squeeze_mul (hε' s hs).1 (hε' s hs).2 r hx
    rw [← hr, ringSqueeze_ringPoint _ hx]
    refine ⟨?_, hy.2.trans_lt (by norm_num)⟩
    simp only [N]
    rw [norm_ringPoint h2, add_sub_cancel_left, abs_mul, abs_of_pos ((hε' s hs).1.trans_le h1.1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1.2).trans_lt (hy.1.trans_lt (by norm_num))
  have hback : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ringSqueeze (1 - s * (1 - ε)) y ∈ A → y ∈ A :=
    fun s hs y hy h => by
      obtain ⟨r, hx, hr⟩ := hpol y hy
      rw [← hr, ringSqueeze_ringPoint _ hx] at h
      rw [← hr]
      exact (mem_sector_iff hx).2 ((mem_sector_iff (z := (r, _, y.2))
        (neg_two_lt_squeeze_mul (hε' s hs).1 (hε' s hs).2 r hx)).1 h)
  obtain ⟨Θ, τ, hΘ, -, -, hfix, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending_fixing
    (f := fun s y => ringSqueeze (1 - s * (1 - ε)) y) (W := {y : ℂ × ℝ | y.1 ≠ 0}) (V := ∅)
    hK (isOpen_ne_fun continuous_fst continuous_const) hK0 (contDiffOn_ringSqueeze ε)
    (fun y hy => by
      rw [zero_mul, sub_zero]
      exact ringSqueeze_eq_self hy (by rw [factor, sub_self, zero_mul, sub_zero]))
    ((isOpen_lt hN.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))
    isOpen_empty (fun _ _ h => h.1.elim)
    (fun s hs => (injOn_ringSqueeze (hε' s hs).1 (hε' s hs).2).mono hK0)
    (fun s hs y hy => bijective_fderiv_ringSqueeze (hε' s hs).1 (hε' s hs).2 (hK0 y hy))
    (fun s hs y hy => Or.inl (hmaps s hs y hy)) hA
    (fun s hs y hy => ringSqueeze_eq_self hy.2
      (factor_of_le ((le_div_iff₀ (norm_pos_iff.2 hy.2)).2 hy.1))) hback
  refine ⟨Θ, hΘ, fun y hy => hfix 1 y hy, fun y h1 h2 => ?_⟩
  rw [hev.self_of_nhdsSet y ⟨h1, h2⟩, hτ1, one_mul, sub_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : ℝ × ℝ × ℝ → M}

/-- **Thin tubes.**  An isotopy inside a tube squeezes it towards its core, except near one point of
the core. -/
theorem IsTube.exists_squeeze [T2Space M] (hT : IsTube I T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ f, IsIsotopyEnd I (T '' {z | |z.2.1| < 1 ∧ |z.2.2| < 1}) f ∧
      (∀ s x t, 7 / 10 ≤ Real.cos (2 * Real.pi * s) → |x| < 1 → |t| < 1 →
        f (T (s, x, t)) = T (s, x, t)) ∧
      ∀ s x t, |x| ≤ 4 / 5 → |t| ≤ 1 / 2 → f (T (s, x, t)) = T (s, squeeze ε s * x, t) := by
  choose S hS using exists_ringPoint_eq
  let O : Set (ℂ × ℝ) := {y | |‖y.1‖ - 2| < 1 ∧ |y.2| < 1}
  have hO : IsOpen O := (isOpen_lt (continuous_fst.norm.sub continuous_const).abs
    continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  let χ : ℂ × ℝ → M := fun y => T (S y, ‖y.1‖ - 2, y.2)
  have hχ : ∀ z : ℝ × ℝ × ℝ, -2 < z.2.1 → χ (ringPoint z) = T z := fun z hz => by
    have hn : ‖(ringPoint z).1‖ - 2 = z.2.1 := by rw [norm_ringPoint hz, add_sub_cancel_left]
    obtain ⟨h1, n, h2⟩ := (ringPoint_eq_iff (by rwa [hn]) hz).1 (hS (ringPoint z))
    have h3 : S (ringPoint z) = z.1 + n := h2
    simp only [χ]
    rw [h3, hT.add_intCast, hn]
    rfl
  have hmem : ∀ z : ℝ × ℝ × ℝ, |z.2.1| < 1 → |z.2.2| < 1 → ringPoint z ∈ O := fun z h1 h2 =>
    ⟨by rwa [norm_ringPoint (by linarith [(abs_lt.1 h1).1]), add_sub_cancel_left], h2⟩
  have hloc : ∀ y ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) I ∞ χ y := fun y hy => by
    have hx : -2 < ‖y.1‖ - 2 := by linarith [(abs_lt.1 hy.1).1]
    rw [← hS y]
    refine isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_ringPoint hx)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hT.isLocalDiffeomorphAt _ hy.1 hy.2) ?_)
    filter_upwards [continuousAt_snd.fst.eventually (isOpen_Ioi.mem_nhds hx)] with w hw
    exact (hχ w hw).symm
  have hi : InjOn χ O := fun y hy y' hy' h => by
    obtain ⟨h1, n, h2⟩ := hT.exists_eq_add _ _ hy.1 hy.2 hy'.1 hy'.2 h
    rw [← hS y, ← hS y']
    exact ((ringPoint_eq_iff (by linarith [(abs_lt.1 hy'.1).1])
      (by linarith [(abs_lt.1 hy.1).1])).2 ⟨h1, n, h2⟩).symm
  obtain ⟨Θ, hΘ, hfix, hsq⟩ := exists_isSupportedFamily_ringSqueeze hε hε1
  obtain ⟨f, hf, hfΘ⟩ := exists_isIsotopyEnd_of_isSupportedFamily hO hloc hi hΘ
  refine ⟨f, hf.mono ?_, fun s x t hs hx ht => ?_, fun s x t hx ht => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩
  · have h2 : -2 < x := by linarith [(abs_lt.1 hx).1]
    rw [← hχ (s, x, t) h2, hfΘ _ (hmem (s, x, t) hx ht), hfix _ ((mem_sector_iff h2).2 hs)]
  · have h2 : -2 < x := by linarith [(abs_le.1 hx).1]
    rw [← hχ (s, x, t) h2, hfΘ _ (hmem (s, x, t) (hx.trans_lt (by norm_num))
      (ht.trans_lt (by norm_num))), hsq _ (by rwa [norm_ringPoint h2, add_sub_cancel_left]) ht,
      ringSqueeze_ringPoint _ h2]
    exact hχ _ (neg_two_lt_squeeze_mul hε hε1 s h2)

end FurtherNotions.KirbySlide

end
