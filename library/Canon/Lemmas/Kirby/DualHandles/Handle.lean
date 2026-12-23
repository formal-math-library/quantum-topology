/-
The 2-handle that complements the ring in the 4-ball, in product coordinates.
-/
import Canon.Lemmas.Kirby.DualHandles.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The handle next to the ring

The part of the closed ball with `r ≤ 1/2` outside the interior of the ring is the image of the
bidisc under `handlePoint`; the solid torus `‖a‖ = 1` goes to the lower half of the boundary of
the ring by `lowPoint`, and the map is a local diffeomorphism off the torus `‖a‖ = ‖b‖ = 1`.

## Main definitions

* `Kirby.DualHandles.lowPoint`, `Kirby.DualHandles.handlePoint`.

## Main results

* `Kirby.DualHandles.image_handlePoint`, `Kirby.DualHandles.injOn_handlePoint`,
  `Kirby.DualHandles.handlePoint_mem_ring_iff`.
* `Kirby.DualHandles.contDiffAt_and_bijective_handlePoint`,
  `Kirby.DualHandles.continuousOn_handlePoint`.
-/

open Set Metric Filter Function
open scoped Topology ContDiff

noncomputable section

namespace Kirby.DualHandles

/-! ### The lower half of the boundary of the ring -/

/-- The radius on the lower half, in the squared norm `t` of the disc coordinate. -/
def lowRad (t : ℝ) : ℝ := (2 * t + 1) / (2 * (t + 2))

/-- The lower radius lies in `[1/4, 1)`. -/
theorem lowRad_mem {t : ℝ} (h : 0 ≤ t) : lowRad t ∈ Ico (1 / 4 : ℝ) 1 :=
  ⟨by rw [lowRad, le_div_iff₀ (by linarith)]; linarith,
    by rw [lowRad, div_lt_one (by linarith)]; linarith⟩

/-- The lower radius is at most `1/2` exactly up to `t = 1`. -/
theorem lowRad_le_half_iff {t : ℝ} (h : 0 ≤ t) : lowRad t ≤ 1 / 2 ↔ t ≤ 1 := by
  rw [lowRad, div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- The lower radius is below `1/2` exactly below `t = 1`. -/
theorem lowRad_lt_half_iff {t : ℝ} (h : 0 ≤ t) : lowRad t < 1 / 2 ↔ t < 1 := by
  rw [lowRad, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- The lower radius is smooth. -/
theorem contDiffAt_lowRad {t : ℝ} (h : -2 < t) : ContDiffAt ℝ ∞ lowRad t :=
  ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
    (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)) (ne_of_gt (by linarith))

/-- The derivative of the lower radius. -/
theorem hasDerivAt_lowRad {t : ℝ} (h : -2 < t) :
    HasDerivAt lowRad (3 / (2 * (t + 2) ^ 2)) t := by
  have h2 : t + 2 ≠ 0 := by linarith
  have hd := (((hasDerivAt_id' t).const_mul 2).add_const 1).div
    (((hasDerivAt_id' t).add_const 2).const_mul 2) (ne_of_gt (by linarith))
  convert! hd using 1
  field_simp
  ring

/-- The squared height on the lower half, relative to the ball. -/
def lowHeight (t : ℝ) : ℝ := 1 - bump (lowRad t)

/-- The squared height divided by `t`. -/
def lowSlope (t : ℝ) : ℝ := 3 * bumpSlope (lowRad t) / (4 * (t + 2))

/-- The height is `t` times the slope. -/
theorem mul_lowSlope {t : ℝ} (h : -2 < t) : t * lowSlope t = lowHeight t := by
  have h2 : t + 2 ≠ 0 := by linarith
  have hr : lowRad t - 1 / 4 = 3 * t / (4 * (t + 2)) := by
    rw [lowRad]
    field_simp
    ring
  rw [lowHeight, ← sub_mul_bumpSlope, hr, lowSlope]
  field_simp

/-- The slope is positive. -/
theorem lowSlope_pos {t : ℝ} (h : -2 < t) : 0 < lowSlope t :=
  div_pos (mul_pos three_pos (bumpSlope_pos _)) (by linarith)

/-- The slope is smooth. -/
theorem contDiffAt_lowSlope {t : ℝ} (h : -2 < t) : ContDiffAt ℝ ∞ lowSlope t :=
  (contDiffAt_const.mul (contDiff_bumpSlope.contDiffAt.comp t (contDiffAt_lowRad h))).div
    (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)) (ne_of_gt (by linarith))

/-- The bump is antitone. -/
theorem antitone_bump : Antitone bump := fun r s h =>
  mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith)) (Real.exp_pos 4).le

/-- The height vanishes at the start. -/
theorem lowHeight_zero : lowHeight 0 = 0 := by
  rw [← mul_lowSlope (by norm_num : (-2 : ℝ) < 0), zero_mul]

/-- The height is one from `t = 1` on. -/
theorem lowHeight_of_one_le {t : ℝ} (h : 1 ≤ t) : lowHeight t = 1 := by
  rw [lowHeight, bump_eq_zero, sub_zero]
  rw [lowRad, le_div_iff₀ (by linarith)]
  linarith

/-- The height is at most one. -/
theorem lowHeight_le_one (t : ℝ) : lowHeight t ≤ 1 := sub_le_self _ (bump_nonneg _)

/-- The height is below one below `t = 1`. -/
theorem lowHeight_lt_one {t : ℝ} (h0 : 0 ≤ t) (h : t < 1) : lowHeight t < 1 := by
  rw [lowHeight, bump_eq_exp ((lowRad_lt_half_iff h0).2 h)]
  linarith [Real.exp_pos (4 - (1 / 2 - lowRad t)⁻¹)]

/-- The derivative of the height is nonnegative, and positive below `t = 1`. -/
theorem deriv_lowHeight {t : ℝ} (h : 0 ≤ t) :
    ∃ d, HasDerivAt lowHeight d t ∧ 0 ≤ d ∧ (t < 1 → 0 < d) := by
  have hR := hasDerivAt_lowRad (show -2 < t by linarith)
  have hR0 : 0 < 3 / (2 * (t + 2) ^ 2) := by positivity
  have hb : HasDerivAt bump (deriv bump (lowRad t)) (lowRad t) :=
    ((contDiff_bump.differentiable (by simp)) _).hasDerivAt
  refine ⟨-(deriv bump (lowRad t) * (3 / (2 * (t + 2) ^ 2))), (hb.comp t hR).const_sub 1, ?_,
    fun ht => ?_⟩
  · rw [neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg (antitone_bump.deriv_nonpos) hR0.le
  · have hlt := (lowRad_lt_half_iff h).2 ht
    have he : HasDerivAt (fun r : ℝ => Real.exp (4 - (1 / 2 - r)⁻¹))
        (Real.exp (4 - (1 / 2 - lowRad t)⁻¹) * -(1 / (1 / 2 - lowRad t) ^ 2)) (lowRad t) := by
      have h := ((((hasDerivAt_id' (lowRad t)).const_sub (1 / 2 : ℝ)).inv
        (ne_of_gt (by linarith))).const_sub (4 : ℝ)).exp
      convert! h using 1
      simp [one_div]
    have hd : deriv bump (lowRad t) =
        Real.exp (4 - (1 / 2 - lowRad t)⁻¹) * -(1 / (1 / 2 - lowRad t) ^ 2) := by
      refine (he.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Iio_mem_nhds hlt] with r hr using bump_eq_exp hr
    rw [hd, neg_pos]
    have : 0 < 1 / (1 / 2 - lowRad t) ^ 2 := by
      have : 0 < 1 / 2 - lowRad t := by linarith
      positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)) hR0

/-- The point of the lower half of the boundary of the ring with coordinates `(u, p)`. -/
def lowPoint (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  toR4 (lowRad (‖q.2‖ ^ 2) • q.1,
    √((1 - lowRad (‖q.2‖ ^ 2) ^ 2) * lowSlope (‖q.2‖ ^ 2)) • q.2)

/-- The factor under the root is positive. -/
theorem lowFactor_pos {t : ℝ} (h : 0 ≤ t) : 0 < (1 - lowRad t ^ 2) * lowSlope t :=
  mul_pos (by nlinarith [(lowRad_mem h).1, (lowRad_mem h).2]) (lowSlope_pos (by linarith))

/-- The parametrisation of the lower half is smooth. -/
theorem contDiff_lowPoint : ContDiff ℝ ∞ lowPoint := contDiff_iff_contDiffAt.2 fun q => by
  have h0 : 0 ≤ ‖q.2‖ ^ 2 := sq_nonneg _
  have ht : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.2‖ ^ 2) q :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have hR := (contDiffAt_lowRad (t := ‖q.2‖ ^ 2) (by linarith)).comp
    (f := fun q : ℂ × ℂ => ‖q.2‖ ^ 2) q ht
  have hS := (contDiffAt_lowSlope (t := ‖q.2‖ ^ 2) (by linarith)).comp
    (f := fun q : ℂ × ℂ => ‖q.2‖ ^ 2) q ht
  exact toR4.contDiff.contDiffAt.comp q ((hR.smul contDiffAt_fst).prodMk
    ((((contDiffAt_const.sub (hR.pow 2)).mul hS).sqrt (lowFactor_pos h0).ne').smul contDiffAt_snd))

/-- The radius of a point of the lower half. -/
theorem norm_zPart_lowPoint {q : ℂ × ℂ} (h : ‖q.1‖ = 1) :
    ‖zPart (lowPoint q)‖ = lowRad (‖q.2‖ ^ 2) := by
  rw [lowPoint, zPart_toR4, norm_smul, h, mul_one,
    Real.norm_of_nonneg (by linarith [(lowRad_mem (sq_nonneg ‖q.2‖)).1])]

/-- The lower half lies on the boundary of the ring. -/
theorem norm_wPart_lowPoint {q : ℂ × ℂ} (h : ‖q.1‖ = 1) :
    ‖wPart (lowPoint q)‖ ^ 2 = cap ‖zPart (lowPoint q)‖ := by
  have h0 : 0 ≤ ‖q.2‖ ^ 2 := sq_nonneg _
  rw [norm_zPart_lowPoint h, lowPoint, wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (lowFactor_pos h0).le, cap, mul_assoc, mul_comm (lowSlope _),
    mul_lowSlope (by linarith), lowHeight]

/-- The lower half lies in the ring. -/
theorem lowPoint_mem_ring {q : ℂ × ℂ} (h : ‖q.1‖ = 1) : lowPoint q ∈ solidRing :=
  (norm_wPart_lowPoint h).le

/-- The parametrisation of the lower half is injective. -/
theorem lowPoint_inj {q q' : ℂ × ℂ} (h : ‖q.1‖ = 1) (h' : ‖q'.1‖ = 1)
    (e : lowPoint q = lowPoint q') : q = q' := by
  have hR : lowRad (‖q.2‖ ^ 2) = lowRad (‖q'.2‖ ^ 2) := by
    rw [← norm_zPart_lowPoint h, ← norm_zPart_lowPoint h', e]
  have ht : ‖q.2‖ ^ 2 = ‖q'.2‖ ^ 2 := by
    rw [lowRad, lowRad, div_eq_div_iff (by positivity) (by positivity)] at hR
    nlinarith
  have e1 := congrArg zPart e
  have e2 := congrArg wPart e
  simp only [lowPoint, zPart_toR4, wPart_toR4, ← ht] at e1 e2
  exact Prod.ext (smul_right_injective ℂ
      (show lowRad (‖q.2‖ ^ 2) ≠ 0 by linarith [(lowRad_mem (sq_nonneg ‖q.2‖)).1]) e1)
    (smul_right_injective ℂ (Real.sqrt_pos.2 (lowFactor_pos (sq_nonneg _))).ne' e2)

/-! ### The inverse of the height -/

/-- The radius at which the height on the lower half is `T`. -/
def rho (T : ℝ) : ℝ := if T < 1 then 1 / 2 - (4 - Real.log (1 - T))⁻¹ else 1 / 2

/-- The height is `T` at the radius `rho T`. -/
theorem bump_rho {T : ℝ} (h0 : 0 ≤ T) (h : T < 1) :
    bump (rho T) = 1 - T ∧ 1 / 4 ≤ rho T ∧ rho T < 1 / 2 := by
  have hl : Real.log (1 - T) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hk : 0 < (4 - Real.log (1 - T))⁻¹ := inv_pos.2 (by linarith)
  have hk4 : (4 - Real.log (1 - T))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  rw [rho, if_pos h]
  refine ⟨?_, by linarith, by linarith⟩
  rw [bump_eq_exp (by linarith), sub_sub_cancel, inv_inv, sub_sub_cancel,
    Real.exp_log (by linarith)]

/-- The radius `rho T` lies between `1/4` and `1/2`. -/
theorem rho_mem {T : ℝ} (h0 : 0 ≤ T) : rho T ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  by_cases h : T < 1
  · exact ⟨(bump_rho h0 h).2.1, (bump_rho h0 h).2.2.le⟩
  · rw [rho, if_neg h]
    norm_num

/-- The radius `rho` undoes the height. -/
theorem rho_lowHeight {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1) : rho (lowHeight t) = lowRad t := by
  rcases h.lt_or_eq with h | rfl
  · have hlt := (lowRad_lt_half_iff h0).2 h
    rw [rho, if_pos (lowHeight_lt_one h0 h), lowHeight, sub_sub_cancel, bump_eq_exp hlt,
      Real.log_exp, sub_sub_cancel, inv_inv, sub_sub_cancel]
  · rw [lowHeight_of_one_le le_rfl, rho, if_neg (lt_irrefl _), lowRad]
    norm_num

/-- The radius `rho` is monotone up to one. -/
theorem rho_mono {T T' : ℝ} (h0 : 0 ≤ T) (h : T ≤ T') : rho T ≤ rho T' := by
  by_cases h' : T' < 1
  · have hT : T < 1 := h.trans_lt h'
    rw [rho, rho, if_pos hT, if_pos h', sub_le_sub_iff_left]
    have := Real.log_le_log (by linarith : 0 < 1 - T') (by linarith : 1 - T' ≤ 1 - T)
    exact inv_anti₀ (by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - T) (by linarith)])
      (by linarith)
  · rw [rho, rho, if_neg h']
    split_ifs with hT
    · have : 0 < (4 - Real.log (1 - T))⁻¹ :=
        inv_pos.2 (by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - T) (by linarith)])
      linarith
    · exact le_rfl

/-- The radius `rho` is smooth below one. -/
theorem contDiffAt_rho {T : ℝ} (h0 : 0 ≤ T) (h : T < 1) : ContDiffAt ℝ ∞ rho T := by
  have hd : ContDiffAt ℝ ∞ (fun T : ℝ => 1 / 2 - (4 - Real.log (1 - T))⁻¹) T :=
    contDiffAt_const.sub ((contDiffAt_const.sub
      ((contDiffAt_const.sub contDiffAt_id).log (ne_of_gt (by simp only [id_eq]; linarith)))).inv
        (ne_of_gt (by
          simp only [id_eq]
          linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - T) (by linarith)])))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with x hx
  rw [rho, if_pos (show x < 1 from hx)]

/-- The radius `rho` is continuous up to one. -/
theorem continuousOn_rho : ContinuousOn rho (Icc 0 1) := by
  intro T hT
  rcases hT.2.lt_or_eq with h | rfl
  · exact (contDiffAt_rho hT.1 h).continuousAt.continuousWithinAt
  · have hl : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 1 0
        (by norm_num)).mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall fun x hx => show (0 : ℝ) < 1 - x from sub_pos.2 hx
    have hinv : Tendsto (fun x : ℝ => (4 - Real.log (1 - x))⁻¹) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      simp only [sub_eq_add_neg (4 : ℝ)]
      exact tendsto_atTop_add_const_left _ 4
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hl))
    have hlim : Tendsto rho (𝓝[<] 1) (𝓝 (rho 1)) := by
      rw [show rho 1 = 1 / 2 - 0 by rw [rho, if_neg (lt_irrefl _), sub_zero]]
      refine (tendsto_const_nhds.sub hinv).congr' ?_
      exact eventually_nhdsWithin_of_forall fun x hx => (if_pos (show x < 1 from hx)).symm
    exact ((continuousWithinAt_Iio_iff_Iic (f := rho) (a := (1 : ℝ))).1 hlim).mono fun x hx => hx.2

/-! ### The handle -/

/-- The squared disc coordinate of the handle, relative to the ball, in `s = ‖a‖²` and
`t = ‖b‖²`. -/
def blend (s t : ℝ) : ℝ := (1 - s) * t + s * lowHeight t

/-- The factor of the disc coordinate. -/
def blendFactor (s t : ℝ) : ℝ := (1 - s) + s * lowSlope t

/-- The factor times `t` is the blend. -/
theorem mul_blendFactor {s t : ℝ} (h : -2 < t) : t * blendFactor s t = blend s t := by
  rw [blendFactor, blend, ← mul_lowSlope h]
  ring

/-- The factor is positive. -/
theorem blendFactor_pos {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) (ht : 0 ≤ t) :
    0 < blendFactor s t := by
  have := lowSlope_pos (show -2 < t by linarith)
  rcases hs.lt_or_eq with h | rfl
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hs0 this.le)
  · simpa [blendFactor] using this

/-- The blend lies in `[0, 1]`. -/
theorem blend_mem {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    blend s t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← mul_blendFactor (by linarith)]
    exact mul_nonneg ht0 (blendFactor_pos hs0 hs ht0).le
  · have : s * lowHeight t ≤ s * 1 := mul_le_mul_of_nonneg_left (lowHeight_le_one t) hs0
    rw [blend]
    nlinarith

/-- Off the torus `s * blend s t` is below one. -/
theorem mul_blend_lt_one {s t : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 1)
    (h : ¬(s = 1 ∧ t = 1)) : s * blend s t < 1 := by
  rcases hs.lt_or_eq with hs' | rfl
  · nlinarith [(blend_mem hs0 hs ht0 ht).1, (blend_mem hs0 hs ht0 ht).2]
  · have := lowHeight_lt_one ht0 (lt_of_le_of_ne ht fun e => h ⟨rfl, e⟩)
    simpa [blend] using this

/-- The blend increases strictly in `t`. -/
theorem blend_strictMono {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    StrictMonoOn (blend s) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨d, hd, -⟩ := deriv_lowHeight ht.1
    exact (((hasDerivAt_id' t).const_mul (1 - s)).add
      (hd.const_mul s)).continuousAt.continuousWithinAt
  · rw [interior_Icc] at ht
    obtain ⟨d, hd, hd0, hd1⟩ := deriv_lowHeight ht.1.le
    have h : HasDerivAt (blend s) ((1 - s) * 1 + s * d) t :=
      ((hasDerivAt_id' t).const_mul (1 - s)).add (hd.const_mul s)
    rw [h.deriv]
    have := hd1 ht.2
    rcases hs.lt_or_eq with h' | rfl
    · nlinarith
    · linarith

/-- The first step: blend the disc coordinate. -/
def blendMap (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.1, √(blendFactor (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) • q.2)

/-- The second step: scale the core coordinate. -/
def coreMap (q : ℂ × ℂ) : ℂ × ℂ := (rho (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) • q.1, q.2)

/-- The third step: scale the disc coordinate into the ball. -/
def ballScale (q : ℂ × ℂ) : ℂ × ℂ := (q.1, √(1 - ‖q.1‖ ^ 2) • q.2)

/-- The point of the handle with coordinates `(a, b)`. -/
def handlePoint (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  toR4 (ballScale (coreMap (blendMap q)))

/-- The squared disc coordinate after the first step is the blend. -/
theorem norm_blendMap_snd {q : ℂ × ℂ} (ha : ‖q.1‖ ≤ 1) :
    ‖(blendMap q).2‖ ^ 2 = blend (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) := by
  rw [blendMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt
    (blendFactor_pos (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ha) (sq_nonneg _)).le,
    mul_comm, mul_blendFactor (by linarith [sq_nonneg ‖q.2‖])]

variable {q : ℂ × ℂ}

/-- The blend at a point of the bidisc lies in `[0, 1]`. -/
theorem blend_norm_mem (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    blend (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) ∈ Icc (0 : ℝ) 1 :=
  blend_mem (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ha) (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hb)

/-- The core scaling at a point of the bidisc. -/
theorem norm_zPart_handlePoint (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    ‖zPart (handlePoint q)‖ = rho (‖q.1‖ ^ 2 * blend (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) * ‖q.1‖ := by
  rw [handlePoint, ballScale, coreMap, zPart_toR4, norm_blendMap_snd ha, norm_smul,
    Real.norm_of_nonneg]
  · rfl
  · exact le_trans (by norm_num)
      (rho_mem (mul_nonneg (sq_nonneg _) (blend_norm_mem ha hb).1)).1

/-- The radius on the handle is at most `1/2`. -/
theorem norm_zPart_handlePoint_le (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    ‖zPart (handlePoint q)‖ ≤ 1 / 2 := by
  rw [norm_zPart_handlePoint ha hb]
  have h := rho_mem (mul_nonneg (sq_nonneg ‖q.1‖) (blend_norm_mem ha hb).1)
  exact (mul_le_of_le_one_right (le_trans (by norm_num) h.1) ha).trans h.2

/-- The squared disc coordinate on the handle. -/
theorem norm_wPart_handlePoint (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    ‖wPart (handlePoint q)‖ ^ 2 =
      (1 - ‖zPart (handlePoint q)‖ ^ 2) * blend (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) := by
  have h := norm_zPart_handlePoint_le ha hb
  rw [handlePoint, ballScale, zPart_toR4, wPart_toR4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← norm_blendMap_snd ha, Real.sq_sqrt]
  · rfl
  · rw [handlePoint, ballScale, zPart_toR4] at h
    nlinarith [norm_nonneg (coreMap (blendMap q)).1]

/-- The handle lies in the ball. -/
theorem norm_handlePoint_le (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) : ‖handlePoint q‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq, norm_wPart_handlePoint ha hb]
  have h1 : ‖zPart (handlePoint q)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    ((norm_zPart_handlePoint_le ha hb).trans (by norm_num))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (blend_norm_mem ha hb).2)]

/-- On the solid torus the handle is the lower half of the boundary of the ring. -/
theorem handlePoint_eq_lowPoint (ha : ‖q.1‖ = 1) (hb : ‖q.2‖ ≤ 1) :
    handlePoint q = lowPoint q := by
  have h0 : 0 ≤ ‖q.2‖ ^ 2 := sq_nonneg _
  have hbl : blend (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) = lowHeight (‖q.2‖ ^ 2) := by
    rw [ha, one_pow, blend, sub_self, zero_mul, one_mul, zero_add]
  have hρ : rho (‖q.1‖ ^ 2 * ‖(blendMap q).2‖ ^ 2) = lowRad (‖q.2‖ ^ 2) := by
    rw [norm_blendMap_snd ha.le, hbl, ha, one_pow, one_mul,
      rho_lowHeight h0 (pow_le_one₀ (norm_nonneg _) hb)]
  have hbf : blendFactor (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) = lowSlope (‖q.2‖ ^ 2) := by
    rw [ha, one_pow, blendFactor, sub_self, zero_add, one_mul]
  have hR := lowRad_mem h0
  have hfst : (blendMap q).1 = q.1 := rfl
  rw [handlePoint, lowPoint, ballScale, coreMap, hfst, hρ, blendMap, hbf]
  simp only [norm_smul, ha, mul_one,
    Real.norm_of_nonneg (by linarith [hR.1] : 0 ≤ lowRad (‖q.2‖ ^ 2)),
    smul_smul, Real.sqrt_mul (by nlinarith [hR.1, hR.2] : 0 ≤ 1 - lowRad (‖q.2‖ ^ 2) ^ 2)]

/-- The handle never enters the interior of the ring. -/
theorem cap_le_norm_wPart_handlePoint (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    cap ‖zPart (handlePoint q)‖ ≤ ‖wPart (handlePoint q)‖ ^ 2 ∧
      (cap ‖zPart (handlePoint q)‖ = ‖wPart (handlePoint q)‖ ^ 2 → ‖q.1‖ = 1) := by
  rw [norm_wPart_handlePoint ha hb]
  set s := ‖q.1‖ ^ 2 with hs
  set T := blend s (‖q.2‖ ^ 2)
  have hT := blend_norm_mem ha hb
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
  set r := ‖zPart (handlePoint q)‖ with hrdef
  have hr2 : r ≤ 1 / 2 := norm_zPart_handlePoint_le ha hb
  have hr0 : 0 ≤ r := norm_nonneg _
  rcases ha.lt_or_eq with ha' | ha'
  · suffices h : cap r < (1 - r ^ 2) * T from ⟨h.le, fun e => absurd e h.ne⟩
    refine mul_lt_mul_of_pos_left ?_ (by nlinarith)
    have hsT : s * T < 1 := by
      have : s < 1 := pow_lt_one₀ (norm_nonneg _) ha' two_ne_zero
      nlinarith [hT.1, hT.2]
    obtain ⟨hb', hρ1, hρ2⟩ := bump_rho (mul_nonneg hs0 hT.1) hsT
    have hlt : r < rho (s * T) := by
      rw [hrdef, norm_zPart_handlePoint ha hb]
      exact mul_lt_of_lt_one_right (by linarith) ha'
    have hanti : bump (rho (s * T)) < bump r := by
      rw [bump_eq_exp hρ2, bump_eq_exp (by linarith), Real.exp_lt_exp, sub_lt_sub_iff_left]
      exact inv_strictAnti₀ (by linarith) (by linarith)
    rw [hb'] at hanti
    nlinarith [mul_le_of_le_one_left hT.1 hs1]
  · have h := norm_wPart_lowPoint ha'
    rw [← handlePoint_eq_lowPoint ha' hb, norm_wPart_handlePoint ha hb] at h
    exact ⟨h.ge, fun _ => ha'⟩

/-- The handle meets the ring exactly in the solid torus. -/
theorem handlePoint_mem_ring_iff (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1) :
    handlePoint q ∈ solidRing ↔ ‖q.1‖ = 1 := by
  obtain ⟨h1, h2⟩ := cap_le_norm_wPart_handlePoint ha hb
  refine ⟨fun h => h2 (h1.antisymm h), fun h => ?_⟩
  rw [handlePoint_eq_lowPoint h hb]
  exact lowPoint_mem_ring h

/-- Different points of the bidisc give different points of the handle. -/
theorem injOn_handlePoint :
    InjOn handlePoint (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ e
  rw [mem_closedBall_zero_iff] at ha hb ha' hb'
  set T := blend (‖a‖ ^ 2) (‖b‖ ^ 2) with hTdef
  set T' := blend (‖a'‖ ^ 2) (‖b'‖ ^ 2) with hTdef'
  have hr := norm_zPart_handlePoint (q := (a, b)) ha hb
  have hr' := norm_zPart_handlePoint (q := (a', b')) ha' hb'
  have hr2 := norm_zPart_handlePoint_le (q := (a, b)) ha hb
  have hT : T = T' := by
    have h := norm_wPart_handlePoint (q := (a, b)) ha hb
    have h' := norm_wPart_handlePoint (q := (a', b')) ha' hb'
    rw [← e] at h'
    have hne : (1 : ℝ) - ‖zPart (handlePoint (a, b))‖ ^ 2 ≠ 0 :=
      ne_of_gt (by nlinarith [norm_nonneg (zPart (handlePoint (a, b)))])
    exact mul_left_cancel₀ hne (h.symm.trans h')
  rw [← e, hr] at hr'
  simp only at hr'
  rw [← hTdef, ← hTdef', ← hT] at hr'
  have hT0 : 0 ≤ T := (blend_norm_mem (q := (a, b)) ha hb).1
  have hn : ‖a‖ = ‖a'‖ := by
    have hpos : ∀ x : ℝ, 0 ≤ x → 0 < rho x := fun x hx => by linarith [(rho_mem hx).1]
    rcases lt_trichotomy ‖a‖ ‖a'‖ with h | h | h
    · refine absurd hr' (ne_of_lt (mul_lt_mul' (rho_mono (by positivity) ?_) h (norm_nonneg _)
        (hpos _ (by positivity))))
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a]) hT0
    · exact h
    · refine absurd hr' (ne_of_gt (mul_lt_mul' (rho_mono (by positivity) ?_) h (norm_nonneg _)
        (hpos _ (by positivity))))
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a']) hT0
  have ht : ‖b‖ ^ 2 = ‖b'‖ ^ 2 := by
    refine (blend_strictMono (sq_nonneg ‖a‖) (pow_le_one₀ (norm_nonneg a) ha)).injOn
      ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) hb⟩
      ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) hb'⟩ ?_
    show T = blend (‖a‖ ^ 2) (‖b'‖ ^ 2)
    rw [hT, hn]
  have e' := toR4.injective e
  simp only [ballScale, coreMap, blendMap, Prod.ext_iff] at e'
  obtain ⟨e1, e2⟩ := e'
  have hw : ‖√(blendFactor (‖a'‖ ^ 2) (‖b'‖ ^ 2)) • b'‖ ^ 2 =
      ‖√(blendFactor (‖a‖ ^ 2) (‖b‖ ^ 2)) • b‖ ^ 2 := by
    have h := norm_blendMap_snd (q := (a, b)) ha
    have h' := norm_blendMap_snd (q := (a', b')) ha'
    simp only [blendMap] at h h'
    rw [h, h', ← hTdef, ← hTdef', hT]
  rw [hw, ← hn] at e1 e2
  rw [← ht] at e2
  have hρ0 : rho (‖a‖ ^ 2 * ‖√(blendFactor (‖a‖ ^ 2) (‖b‖ ^ 2)) • b‖ ^ 2) ≠ 0 := by
    linarith [(rho_mem (show 0 ≤ ‖a‖ ^ 2 * ‖√(blendFactor (‖a‖ ^ 2) (‖b‖ ^ 2)) • b‖ ^ 2 by
      positivity)).1]
  obtain rfl : a = a' := smul_right_injective ℂ hρ0 e1
  have hs : 0 < √(1 - ‖zPart (handlePoint (a, b))‖ ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [norm_nonneg (zPart (handlePoint (a, b)))])
  simp only [handlePoint, ballScale, coreMap, blendMap, zPart_toR4] at hs
  have e3 := smul_right_injective ℂ hs.ne' e2
  exact Prod.ext rfl (smul_right_injective ℂ
    (Real.sqrt_pos.2 (blendFactor_pos (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)
      (sq_nonneg _))).ne' e3)

/-- The handle is the part `r ≤ 1/2` of the ball outside the interior of the ring. -/
theorem image_handlePoint :
    handlePoint '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) =
      {x | ‖x‖ ≤ 1 ∧ ‖zPart x‖ ≤ 1 / 2 ∧ x ∉ interior solidRing} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨ha, hb⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at ha hb
    exact ⟨norm_handlePoint_le ha hb, norm_zPart_handlePoint_le ha hb,
      fun h => (mem_interior_ring_iff.1 h).not_ge (cap_le_norm_wPart_handlePoint ha hb).1⟩
  rintro x ⟨hx1, hx2, hx3⟩
  set r := ‖zPart x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : 0 < 1 - r ^ 2 := by nlinarith
  set T := ‖wPart x‖ ^ 2 / (1 - r ^ 2) with hTdef
  have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) hr1.le
  have hT1 : T ≤ 1 := by
    rw [hTdef, div_le_one hr1]
    have := pow_le_one₀ (n := 2) (norm_nonneg x) hx1
    rw [norm_sq_eq] at this
    linarith
  have hrρ : r ≤ rho T := by
    rcases hT1.lt_or_eq with hT1 | hT1
    · by_contra hlt
      obtain ⟨hb, hρ1, hρ2⟩ := bump_rho hT0 hT1
      refine hx3 (mem_interior_ring_iff.2 ?_)
      have hb' : bump r ≤ 1 - T := hb ▸ antitone_bump (le_of_not_ge hlt)
      rcases hx2.lt_or_eq with h | h
      · have hbs : bump r < bump (rho T) := by
          rw [bump_eq_exp hρ2, bump_eq_exp h, Real.exp_lt_exp, sub_lt_sub_iff_left]
          exact inv_strictAnti₀ (by linarith) (by linarith [not_le.1 hlt])
        rw [hb] at hbs
        calc ‖wPart x‖ ^ 2 = (1 - r ^ 2) * T := by rw [hTdef]; field_simp
          _ < _ := mul_lt_mul_of_pos_left (by linarith) hr1
      · calc ‖wPart x‖ ^ 2 = (1 - r ^ 2) * T := by rw [hTdef]; field_simp
          _ < _ := by
            rw [cap, bump_eq_zero (r := r) h.ge, sub_zero]
            exact mul_lt_mul_of_pos_left hT1 hr1
    · rw [hT1, rho, if_neg (lt_irrefl _)]
      exact hx2
  obtain ⟨α, hα, hαr⟩ : ∃ α ∈ Icc (0 : ℝ) 1, rho (α ^ 2 * T) * α = r := by
    have hc : ContinuousOn (fun α => rho (α ^ 2 * T) * α) (Icc 0 1) :=
      (continuousOn_rho.comp ((continuous_id.pow 2).mul continuous_const).continuousOn
        fun α hα => ⟨mul_nonneg (sq_nonneg _) hT0,
          mul_le_one₀ (pow_le_one₀ hα.1 hα.2) hT0 hT1⟩).mul continuousOn_id
    exact intermediate_value_Icc zero_le_one hc ⟨by simpa using hr0, by simpa using hrρ⟩
  obtain ⟨t, ht, htT⟩ : ∃ t ∈ Icc (0 : ℝ) 1, blend (α ^ 2) t = T := by
    refine intermediate_value_Icc zero_le_one (fun t ht => ?_) ⟨?_, ?_⟩
    · obtain ⟨d, hd, -⟩ := deriv_lowHeight ht.1
      exact (((hasDerivAt_id' t).const_mul (1 - α ^ 2)).add
        (hd.const_mul (α ^ 2))).continuousAt.continuousWithinAt
    · simpa [blend, lowHeight_zero] using hT0
    · simpa [blend, lowHeight_of_one_le le_rfl] using hT1
  obtain ⟨u, hu, huz⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ r • u = zPart x := by
    rcases eq_or_ne (zPart x) 0 with h | h
    · exact ⟨1, norm_one, by rw [hr, h, norm_zero, zero_smul]⟩
    · exact ⟨r⁻¹ • zPart x, by
        rw [norm_smul, norm_inv, hr, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)],
        by rw [smul_smul, hr, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]⟩
  obtain ⟨v, hv, hvw⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ ‖wPart x‖ • v = wPart x := by
    rcases eq_or_ne (wPart x) 0 with h | h
    · exact ⟨1, norm_one, by rw [h, norm_zero, zero_smul]⟩
    · exact ⟨‖wPart x‖⁻¹ • wPart x, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]⟩
  have hna : ‖α • u‖ = α := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hα.1]
  have hnb : ‖√t • v‖ = √t := by
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hbf := blendFactor_pos (sq_nonneg α) (pow_le_one₀ hα.1 hα.2) ht.1
  refine ⟨(α • u, √t • v), ⟨mem_closedBall_zero_iff.2 (hna.le.trans hα.2),
    mem_closedBall_zero_iff.2 (hnb.le.trans (Real.sqrt_le_one.2 ht.2))⟩, ?_⟩
  have hsT : ‖(√(blendFactor (α ^ 2) t) • √t • v)‖ ^ 2 = T := by
    rw [norm_smul, hnb, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hbf.le,
      Real.sq_sqrt ht.1, mul_comm, mul_blendFactor (by linarith [ht.1]), htT]
  have hzr : rho (α ^ 2 * T) • α • u = zPart x := by rw [smul_smul, hαr, huz]
  rw [← toR4_parts x, handlePoint]
  congr 1
  simp only [ballScale, coreMap, blendMap, hna, hnb, Real.sq_sqrt ht.1, hsT, hzr]
  refine Prod.ext rfl ?_
  show √(1 - ‖zPart x‖ ^ 2) • √(blendFactor (α ^ 2) t) • √t • v = wPart x
  rw [smul_smul, smul_smul, ← Real.sqrt_mul hr1.le, ← Real.sqrt_mul (by positivity)]
  conv_rhs => rw [← hvw]
  congr 1
  rw [mul_assoc, mul_comm (blendFactor _ _), mul_blendFactor (by linarith [ht.1]), htT, hTdef,
    mul_div_cancel₀ _ hr1.ne', Real.sqrt_sq (norm_nonneg _)]

/-! ### Smoothness -/

/-- Scaling the second coordinate by a function is a local diffeomorphism where the scaling
grows. -/
theorem bijective_fderiv_scaleSnd {k : ℂ × ℂ → ℝ} {q : ℂ × ℂ} (hk : DifferentiableAt ℝ k q)
    (h0 : k q ≠ 0) (h1 : k q + fderiv ℝ k q (0, q.2) ≠ 0) :
    Bijective (fderiv ℝ (fun p : ℂ × ℂ => (p.1, k p • p.2)) q) := by
  have hd : HasFDerivAt (fun p : ℂ × ℂ => (p.1, k p • p.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (k q • ContinuousLinearMap.snd ℝ ℂ ℂ +
        (fderiv ℝ k q).smulRight q.2)) q :=
    hasFDerivAt_fst.prodMk (hk.hasFDerivAt.smul hasFDerivAt_snd)
  rw [hd.fderiv]
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (k q • ContinuousLinearMap.snd ℝ ℂ ℂ + (fderiv ℝ k q).smulRight q.2)
  have hi : Injective L.toLinearMap := by
    refine (injective_iff_map_eq_zero L.toLinearMap).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    change v.1 = 0 at hv1
    change k q • v.2 + fderiv ℝ k q v • q.2 = 0 at hv2
    refine Prod.ext hv1 ?_
    set c := -(fderiv ℝ k q v) / k q
    have hv2' : v.2 = c • q.2 := by
      apply smul_right_injective ℂ h0
      show k q • v.2 = k q • c • q.2
      rw [smul_smul, mul_div_cancel₀ _ h0, neg_smul]
      exact eq_neg_of_add_eq_zero_left hv2
    have hve : v = c • ((0 : ℂ), q.2) := Prod.ext (by simp [hv1]) (by simp [hv2'])
    rcases eq_or_ne q.2 0 with h | h
    · rw [hv2', h, smul_zero]
      rfl
    rw [hv2', hve, map_smul, smul_eq_mul, smul_smul, ← add_smul] at hv2
    have := (smul_eq_zero.1 hv2).resolve_right h
    rw [mul_comm (k q), ← mul_add, mul_eq_zero] at this
    rw [hv2', this.resolve_right h1, zero_smul]
    rfl
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- Scaling the first coordinate by a function is a local diffeomorphism where the scaling
grows. -/
theorem bijective_fderiv_scaleFst {k : ℂ × ℂ → ℝ} {q : ℂ × ℂ} (hk : DifferentiableAt ℝ k q)
    (h0 : k q ≠ 0) (h1 : k q + fderiv ℝ k q (q.1, 0) ≠ 0) :
    Bijective (fderiv ℝ (fun p : ℂ × ℂ => (k p • p.1, p.2)) q) := by
  set σ := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hk' : DifferentiableAt ℝ (k ∘ σ) (σ q) :=
    DifferentiableAt.comp (σ q) (by exact hk) σ.differentiableAt
  have hkd : fderiv ℝ (k ∘ σ) (σ q) (0, q.1) = fderiv ℝ k q (q.1, 0) := by
    rw [σ.comp_right_fderiv]
    rfl
  have h := bijective_fderiv_scaleSnd hk' h0
    (by rw [show (σ q).2 = q.1 from rfl, hkd]; exact h1)
  rw [show (fun p : ℂ × ℂ => (k p • p.1, p.2)) =
      σ ∘ (fun p : ℂ × ℂ => (p.1, (k ∘ σ) p • p.2)) ∘ σ from rfl,
    σ.comp_fderiv, σ.comp_right_fderiv]
  exact σ.bijective.comp (h.comp σ.bijective)

/-- The blend factor is smooth in the coordinates. -/
theorem contDiffAt_blendFactor :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => blendFactor (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) q := by
  have ht : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.2‖ ^ 2) q :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖q.1‖ ^ 2) q :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt
  exact (contDiffAt_const.sub hs).add (hs.mul ((contDiffAt_lowSlope
    (t := ‖q.2‖ ^ 2) (by linarith [sq_nonneg ‖q.2‖])).comp (f := fun q : ℂ × ℂ => ‖q.2‖ ^ 2) q ht))

/-- The first step is smooth on the bidisc. -/
theorem contDiffAt_blendMap (ha : ‖q.1‖ ≤ 1) : ContDiffAt ℝ ∞ blendMap q :=
  contDiffAt_fst.prodMk ((contDiffAt_blendFactor.sqrt (blendFactor_pos (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) ha) (sq_nonneg _)).ne').smul contDiffAt_snd)

/-- The first step has bijective differential off the torus. -/
theorem bijective_fderiv_blendMap (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1)
    (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) : Bijective (fderiv ℝ blendMap q) := by
  set k : ℂ × ℂ → ℝ := fun p => √(blendFactor (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) with hkdef
  set s := ‖q.1‖ ^ 2 with hs
  set t := ‖q.2‖ ^ 2 with ht
  have hs1 : s ≤ 1 := pow_le_one₀ (norm_nonneg _) ha
  have hpos := blendFactor_pos (sq_nonneg ‖q.1‖) hs1 (sq_nonneg ‖q.2‖)
  have hk : DifferentiableAt ℝ k q :=
    (contDiffAt_blendFactor.sqrt hpos.ne').differentiableAt (by simp)
  have hkq : 0 < k q := Real.sqrt_pos.2 hpos
  refine bijective_fderiv_scaleSnd hk hkq.ne' (ne_of_gt ?_)
  rcases eq_or_ne q.2 0 with hq | hq
  · rw [show ((0 : ℂ), q.2) = 0 by rw [hq]; rfl, map_zero, add_zero]
    exact hkq
  have ht0 : 0 < t := pow_pos (norm_pos_iff.2 hq) 2
  -- the curve `c ↦ c * k (a, c b)` squares to a blend
  have hl : HasDerivAt (fun c : ℝ => c * k (q.1, c • q.2))
      (k q + fderiv ℝ k q (0, q.2)) 1 := by
    have hline : HasDerivAt (fun c : ℝ => (q.1, c • q.2)) ((0 : ℂ), q.2) 1 :=
      (HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) q.1)
        ((hasDerivAt_id' (1 : ℝ)).smul_const q.2)).congr_deriv (by rw [one_smul])
    have h' := (hasDerivAt_id' (1 : ℝ)).mul
      ((hk.hasFDerivAt).comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp))
    exact h'.congr_deriv (by simp)
  obtain ⟨d, hd, hd0, hd1⟩ := deriv_lowHeight (t := t) ht0.le
  have hbt : HasDerivAt (fun c : ℝ => blend s (c ^ 2 * t))
      (((1 - s) + s * d) * (2 * t)) 1 := by
    have hin : HasDerivAt (fun c : ℝ => c ^ 2 * t) (2 * t) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const t
    have hbl : HasDerivAt (blend s) ((1 - s) + s * d) ((1 : ℝ) ^ 2 * t) := by
      rw [one_pow, one_mul]
      exact (((hasDerivAt_id' t).const_mul (1 - s)).add (hd.const_mul s)).congr_deriv (by ring)
    exact hbl.comp (1 : ℝ) hin
  have heq : (fun c : ℝ => (c * k (q.1, c • q.2)) ^ 2 * t) =ᶠ[𝓝 1]
      fun c => blend s (c ^ 2 * t) := by
    refine Eventually.of_forall fun c => ?_
    simp only [hkdef, mul_pow, norm_smul, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (blendFactor_pos (sq_nonneg _) hs1 (by positivity)).le,
      ← mul_blendFactor (by nlinarith [sq_nonneg c])]
    ring
  have hu := ((hl.pow 2).mul_const t).unique (hbt.congr_of_eventuallyEq heq)
  simp only [one_mul, one_smul, Prod.mk.eta] at hu
  have hder : 0 < ((1 - s) + s * d) * (2 * t) := by
    refine mul_pos ?_ (by linarith)
    rcases hs1.lt_or_eq with hs' | hs'
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hd0)
    · have hb1 : ‖q.2‖ ≠ 1 := fun e => h ⟨by nlinarith [norm_nonneg q.1, hs], e⟩
      have := hd1 (pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne hb hb1) two_ne_zero)
      rw [hs']
      linarith
  rw [← hu] at hder
  by_contra hn
  push_cast at hder
  nlinarith [mul_nonneg hkq.le ht0.le]

/-- The map of the handle is smooth off the torus with bijective differential. -/
theorem contDiffAt_and_bijective_handlePoint (ha : ‖q.1‖ ≤ 1) (hb : ‖q.2‖ ≤ 1)
    (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    ContDiffAt ℝ ∞ handlePoint q ∧ Bijective (fderiv ℝ handlePoint q) := by
  set p := blendMap q with hp
  have hp1 : p.1 = q.1 := rfl
  have hp2 := norm_blendMap_snd ha
  have hT := blend_norm_mem ha hb
  have hlt : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 < 1 := by
    rw [hp1, hp2]
    refine mul_blend_lt_one (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) ha) (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hb) fun e => h ⟨?_, ?_⟩
    · nlinarith [norm_nonneg q.1, e.1]
    · nlinarith [norm_nonneg q.2, e.2]
  have hX0 : 0 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by positivity
  set k : ℂ × ℂ → ℝ := fun p => rho (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) with hkdef
  have hk : ContDiffAt ℝ ∞ k p := (contDiffAt_rho hX0 hlt).comp
    (f := fun p : ℂ × ℂ => ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) p
    (((contDiff_norm_sq ℝ).comp contDiff_fst).mul
      ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt
  have hk0 : 0 < k p := by linarith [(rho_mem hX0).1]
  have hcore : ContDiffAt ℝ ∞ coreMap p := (hk.smul contDiffAt_fst).prodMk contDiffAt_snd
  have hcoreb : Bijective (fderiv ℝ coreMap p) := by
    have hkd := hk.differentiableAt (by simp)
    refine bijective_fderiv_scaleFst hkd hk0.ne' (ne_of_gt ?_)
    have hline : HasDerivAt (fun c : ℝ => (c • p.1, p.2)) (p.1, (0 : ℂ)) 1 :=
      (HasDerivAt.prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const p.1)
        (hasDerivAt_const (1 : ℝ) p.2)).congr_deriv (by rw [one_smul])
    have hl := hkd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp)
    have hge : 0 ≤ fderiv ℝ k p (p.1, 0) := by
      rw [← hl.deriv]
      have hmono : MonotoneOn (k ∘ fun c : ℝ => (c • p.1, p.2)) (Ici (0 : ℝ)) := by
        intro c hc c' hc' hcc
        simp only [hkdef, comp_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        refine rho_mono (by positivity) ?_
        gcongr
      exact (hmono.derivWithin_nonneg (x := 1)).trans_eq
        (derivWithin_of_mem_nhds (Ici_mem_nhds one_pos))
    linarith
  have hr : ‖(coreMap p).1‖ ≤ 1 / 2 := by
    have := norm_zPart_handlePoint_le ha hb
    rwa [handlePoint, zPart_toR4] at this
  have hr1 : (0 : ℝ) < 1 - ‖(coreMap p).1‖ ^ 2 := by nlinarith [norm_nonneg (coreMap p).1]
  set l : ℂ × ℂ → ℝ := fun p => √(1 - ‖p.1‖ ^ 2) with hldef
  have hl : ContDiffAt ℝ ∞ l (coreMap p) :=
    (contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt).sqrt hr1.ne'
  have hscale : ContDiffAt ℝ ∞ ballScale (coreMap p) :=
    contDiffAt_fst.prodMk (hl.smul contDiffAt_snd)
  have hscaleb : Bijective (fderiv ℝ ballScale (coreMap p)) := by
    have hld := hl.differentiableAt (by simp)
    refine bijective_fderiv_scaleSnd hld (Real.sqrt_pos.2 hr1).ne' ?_
    have hline : HasDerivAt (fun c : ℝ => ((coreMap p).1, c • (coreMap p).2))
        ((0 : ℂ), (coreMap p).2) 1 :=
      (HasDerivAt.prodMk (hasDerivAt_const (1 : ℝ) (coreMap p).1)
        ((hasDerivAt_id' (1 : ℝ)).smul_const (coreMap p).2)).congr_deriv (by rw [one_smul])
    have hc := hld.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp)
    rw [hc.unique (hasDerivAt_const (1 : ℝ) (l (coreMap p))), add_zero]
    exact (Real.sqrt_pos.2 hr1).ne'
  have hblend := contDiffAt_blendMap ha
  refine ⟨toR4.contDiff.contDiffAt.comp q (hscale.comp (f := coreMap ∘ blendMap) q
    (hcore.comp (f := blendMap) q hblend)), ?_⟩
  rw [show handlePoint = toR4 ∘ ballScale ∘ coreMap ∘ blendMap from rfl, toR4.comp_fderiv,
    fderiv_comp q (hscale.differentiableAt (by simp))
      ((hcore.comp q hblend).differentiableAt (by simp)),
    fderiv_comp q (hcore.differentiableAt (by simp)) (hblend.differentiableAt (by simp))]
  exact toR4.bijective.comp (hscaleb.comp (hcoreb.comp (bijective_fderiv_blendMap ha hb h)))

/-- The map of the handle is continuous on the bidisc. -/
theorem continuousOn_handlePoint :
    ContinuousOn handlePoint (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  have hb : ContinuousOn blendMap (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := fun q hq =>
    (contDiffAt_blendMap (mem_closedBall_zero_iff.1 hq.1)).continuousAt.continuousWithinAt
  have hc : ContinuousOn coreMap {p : ℂ × ℂ | ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 1} := by
    refine ContinuousOn.prodMk (ContinuousOn.smul
      (f := fun p : ℂ × ℂ => rho (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)) ?_ continuous_fst.continuousOn)
      continuous_snd.continuousOn
    exact continuousOn_rho.comp ((continuous_fst.norm.pow 2).mul
      (continuous_snd.norm.pow 2)).continuousOn fun p hp => ⟨by positivity, hp⟩
  have hs : Continuous ballScale := continuous_fst.prodMk
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.norm.pow 2))).smul
      continuous_snd)
  refine toR4.continuous.comp_continuousOn (hs.comp_continuousOn (hc.comp hb fun q hq => ?_))
  have h := blend_norm_mem (mem_closedBall_zero_iff.1 hq.1) (mem_closedBall_zero_iff.1 hq.2)
  show ‖(blendMap q).1‖ ^ 2 * ‖(blendMap q).2‖ ^ 2 ≤ 1
  rw [show (blendMap q).1 = q.1 from rfl, norm_blendMap_snd (mem_closedBall_zero_iff.1 hq.1)]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hq.1)) h.1 h.2

end Kirby.DualHandles
