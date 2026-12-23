/-
The oval in which a birth of indices one and two meets the zero level.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The oval of a birth of indices one and two

In the coordinates `(w, p₁, y)` which are linear at the new point of index two the model height is
`(p₀³ / 3 - p₀) - p₁² + ‖y‖²` with `p₀ = -(1 + w) / (1 - w)`.  Along each ray of the plane
`(w, p₁)` it falls strictly, so over a small `y` its zero level is the graph of a radius.  Scalings
of the normal coordinate increasing along the rays give systems of tubes about this oval.

## Main definitions

* `HandleCalculus.BirthModel.ovalRadius s Q`: the radius over the angle `s` and `‖y‖² = Q`.
* `HandleCalculus.BirthModel.normalScale`: the scaling which is `1 / 8` on the unit disc.

## Main results

* `HandleCalculus.BirthModel.ovalRadius_spec`, `BirthModel.eq_ovalRadius`.
* `HandleCalculus.BirthModel.contDiffAt_ovalRadius`.
* `HandleCalculus.BirthModel.injective_radial`, `BirthModel.rayDeriv_pos_of_identity`.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.BirthModel

/-- The cubic part of the height in the linearising coordinate `w`. -/
def ovalCubic (w : ℝ) : ℝ := (-1 * (1 + w) / (1 - w)) ^ 3 / 3 - -1 * (1 + w) / (1 - w)

/-- The height at the radius `ρ` over the angle `s` and `y = 0`. -/
def ovalHeight (s ρ : ℝ) : ℝ := ovalCubic (ρ * cos s) - (ρ * sin s) ^ 2

theorem hasDerivAt_ovalCubic {w : ℝ} (hw : w ≠ 1) :
    HasDerivAt ovalCubic (-8 * w / (1 - w) ^ 4) w := by
  have h1 : (1 : ℝ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have h := (((hasDerivAt_id w).const_add 1).const_mul (-1 : ℝ)).div
    ((hasDerivAt_id w).const_sub 1) h1
  refine (((h.pow 3).div_const 3).sub h).congr_deriv ?_
  obtain ⟨d, rfl⟩ : ∃ d, w = 1 - d := ⟨1 - w, by ring⟩
  have hd : d ≠ 0 := by simpa using h1
  simp only [id, Pi.div_apply, sub_sub_cancel, Nat.cast_ofNat]
  field_simp
  ring_nf
  field_simp
  ring

theorem hasDerivAt_ovalHeight {s ρ : ℝ} (hρ : ρ * cos s ≠ 1) :
    HasDerivAt (ovalHeight s)
      (-(2 * ρ) * (4 * cos s ^ 2 / (1 - ρ * cos s) ^ 4 + sin s ^ 2)) ρ := by
  have h := ((hasDerivAt_ovalCubic hρ).comp ρ ((hasDerivAt_id ρ).mul_const (cos s))).sub
    (((hasDerivAt_id ρ).mul_const (sin s)).pow 2)
  refine h.congr_deriv ?_
  simp
  ring

theorem deriv_ovalHeight_neg {s ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ * cos s < 1) :
    -(2 * ρ) * (4 * cos s ^ 2 / (1 - ρ * cos s) ^ 4 + sin s ^ 2) < 0 := by
  refine mul_neg_of_neg_of_pos (by linarith) ?_
  rcases eq_or_ne (cos s) 0 with hc | hc
  · have := sin_sq_add_cos_sq s
    simp [hc] at this ⊢
    rcases this with h | h <;> simp [h]
  · have h1 : (0 : ℝ) < 1 - ρ * cos s := by linarith
    positivity

/-- Along each ray the height falls strictly. -/
theorem strictAntiOn_ovalHeight (s : ℝ) :
    StrictAntiOn (ovalHeight s) {ρ | 0 ≤ ρ ∧ ρ * cos s < 1} := by
  have hconv : Convex ℝ {ρ : ℝ | 0 ≤ ρ ∧ ρ * cos s < 1} := by
    intro a ha b hb u v hu hv huv
    simp only [mem_ofPred_eq, smul_eq_mul] at ha hb ⊢
    refine ⟨add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hv hb.1), ?_⟩
    calc (u * a + v * b) * cos s = u * (a * cos s) + v * (b * cos s) := by ring
      _ < 1 := convex_Iio (1 : ℝ) ha.2 hb.2 hu hv huv
  refine strictAntiOn_of_deriv_neg hconv (fun ρ hρ =>
    (hasDerivAt_ovalHeight hρ.2.ne).continuousAt.continuousWithinAt) fun ρ hρ => ?_
  have hpos : ρ ∈ Ioi (0 : ℝ) := interior_Ici.le (interior_mono (fun r hr => hr.1) hρ)
  rw [(hasDerivAt_ovalHeight (interior_subset hρ).2.ne).deriv]
  exact deriv_ovalHeight_neg hpos (interior_subset hρ).2

/-- Near the point of index two the height is positive. -/
theorem ovalHeight_gt {s ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4) : 1 / 20 < ovalHeight s ρ := by
  set w := ρ * cos s
  have hw : |w| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul hρ (abs_cos_le_one s) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [abs_le] at hw
  set q := -1 * (1 + w) / (1 - w) with hq
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hq1 : -5 / 3 ≤ q := by rw [hq, div_le_div_iff₀ (by norm_num) hw1]; linarith [hw.2]
  have hq2 : q ≤ -3 / 5 := by rw [hq, div_le_div_iff₀ hw1 (by norm_num)]; linarith [hw.1]
  have hP : (12 : ℝ) / 100 ≤ q ^ 3 / 3 - q := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hq2))
      (show (0 : ℝ) ≤ -q by linarith)]
  have hs : (ρ * sin s) ^ 2 ≤ 1 / 16 := by
    nlinarith [sin_sq_le_one s, sq_nonneg (sin s), mul_le_mul hρ hρ h0 (by norm_num)]
  show 1 / 20 < (q ^ 3 / 3 - q) - (ρ * sin s) ^ 2
  linarith

/-- Within the radius four each ray reaches a height less than `-1/4`. -/
theorem exists_ovalHeight_le (s : ℝ) :
    ∃ R, 1 / 4 ≤ R ∧ R ≤ 4 ∧ R * cos s ≤ 1 / 2 ∧ ovalHeight s R < -1 / 4 := by
  rcases le_or_gt (cos s) (1 / 8) with hc | hc
  · refine ⟨4, by norm_num, le_rfl, by linarith, ?_⟩
    set w := 4 * cos s
    set q := -1 * (1 + w) / (1 - w) with hq
    have hw1 : 0 < 1 - w := by simp only [w]; linarith
    have hq1 : q < 1 := by rw [hq, div_lt_one hw1]; linarith
    show (q ^ 3 / 3 - q) - (4 * sin s) ^ 2 < -1 / 4
    have hmax : q ^ 3 / 3 - q ≤ 2 / 3 := by
      nlinarith [mul_nonneg (sq_nonneg (q + 1)) (show (0 : ℝ) ≤ 2 - q by linarith)]
    rcases le_or_gt (1 / 8) (sin s ^ 2) with hs | hs
    · nlinarith
    · have hcs : cos s ≤ -93 / 100 := by nlinarith [sin_sq_add_cos_sq s, neg_one_le_cos s]
      have hq2 : 57 / 100 ≤ q := by
        rw [hq, le_div_iff₀ hw1]
        simp only [w]
        linarith
      nlinarith [sq_nonneg (sin s), mul_nonneg (sub_nonneg.2 hq2) (sub_nonneg.2 hq1.le)]
  · have h0 : 0 < cos s := by linarith
    refine ⟨1 / (2 * cos s), ?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [cos_le_one s]
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · have e : 1 / (2 * cos s) * cos s = 1 / 2 := by field_simp
      simp only [ovalHeight, e, ovalCubic]
      nlinarith [sq_nonneg (1 / (2 * cos s) * sin s)]

/-- Over a small normal coordinate each ray meets the zero level. -/
theorem exists_ovalRadius (s : ℝ) {Q : ℝ} (hQ : Q ∈ Ioo (-(1 / 20) : ℝ) (1 / 4)) :
    ∃ ρ, (1 / 4 < ρ ∧ ρ < 4 ∧ ρ * cos s < 1) ∧ ovalHeight s ρ + Q = 0 := by
  obtain ⟨R, hR0, hR4, hRc, hR⟩ := exists_ovalHeight_le s
  have hdom : ∀ r ∈ Icc (1 / 4 : ℝ) R, r * cos s < 1 := fun r hr => by
    rcases le_or_gt (cos s) 0 with hc | hc
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [hr.1]) hc).trans_lt one_pos
    · nlinarith [hr.2]
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Ioo' hR0
    (f := fun r => ovalHeight s r + Q) (fun r hr =>
      ((hasDerivAt_ovalHeight (hdom r hr).ne).continuousAt.add
        continuousAt_const).continuousWithinAt)
    (show (0 : ℝ) ∈ Ioo _ _ from
      ⟨by linarith [hQ.2], by linarith [hQ.1, ovalHeight_gt (s := s) (by norm_num) le_rfl]⟩)
  exact ⟨ρ, ⟨hρ.1, hρ.2.trans_le hR4, hdom ρ ⟨hρ.1.le, hρ.2.le⟩⟩, e⟩

/-- The radius of the oval over the angle `s` and the squared normal coordinate `Q`. -/
def ovalRadius (s Q : ℝ) : ℝ :=
  Classical.epsilon fun ρ =>
    (1 / 4 < ρ ∧ ρ < 4 ∧ ρ * cos s < 1) ∧ ovalHeight s ρ + Q = 0

theorem ovalRadius_spec (s : ℝ) {Q : ℝ} (hQ : Q ∈ Ioo (-(1 / 20) : ℝ) (1 / 4)) :
    (1 / 4 < ovalRadius s Q ∧ ovalRadius s Q < 4 ∧ ovalRadius s Q * cos s < 1) ∧
      ovalHeight s (ovalRadius s Q) + Q = 0 :=
  Classical.epsilon_spec (exists_ovalRadius s hQ)

/-- The radius is the only one. -/
theorem eq_ovalRadius {s Q ρ : ℝ} (hQ : Q ∈ Ioo (-(1 / 20) : ℝ) (1 / 4)) (h0 : 0 ≤ ρ)
    (h1 : ρ * cos s < 1) (h : ovalHeight s ρ + Q = 0) : ρ = ovalRadius s Q :=
  have hs := ovalRadius_spec s hQ
  (strictAntiOn_ovalHeight s).injOn ⟨h0, h1⟩ ⟨by linarith [hs.1.1], hs.1.2.2⟩
    (by linarith [hs.2])

theorem ovalRadius_add_two_pi (s : ℝ) {Q : ℝ} (hQ : Q ∈ Ioo (-(1 / 20) : ℝ) (1 / 4)) :
    ovalRadius (s + 2 * π) Q = ovalRadius s Q := by
  obtain ⟨⟨h1, -, h3⟩, h⟩ := ovalRadius_spec (s + 2 * π) hQ
  rw [cos_add_two_pi] at h3
  refine eq_ovalRadius hQ (by linarith) h3 ?_
  rw [ovalHeight, cos_add_two_pi, sin_add_two_pi] at h
  exact h

/-- The radius is smooth. -/
theorem contDiffAt_ovalRadius {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (-(1 / 20) : ℝ) (1 / 4)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ovalRadius p.1 p.2) z := by
  obtain ⟨⟨h1, h2, h3⟩, h⟩ := ovalRadius_spec z.1 hz
  set ρ := ovalRadius z.1 z.2
  let G : (ℝ × ℝ) × ℝ → ℝ := fun v => ovalHeight v.1.1 v.2 + v.1.2
  have hG : ContDiffAt ℝ ∞ G (z, ρ) := by
    have hw : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × ℝ => v.2 * cos v.1.1) (z, ρ) :=
      contDiffAt_snd.mul (contDiff_cos.contDiffAt.comp _ (contDiffAt_fst.fst))
    have hq : ContDiffAt ℝ ∞
        (fun v : (ℝ × ℝ) × ℝ => -1 * (1 + v.2 * cos v.1.1) / (1 - v.2 * cos v.1.1)) (z, ρ) :=
      (contDiffAt_const.mul (contDiffAt_const.add hw)).div (contDiffAt_const.sub hw)
        (sub_ne_zero.2 h3.ne')
    exact ((((hq.pow 3).div_const 3).sub hq).sub
      ((contDiffAt_snd.mul (contDiff_sin.contDiffAt.comp _ (contDiffAt_fst.fst))).pow 2)).add
      contDiffAt_fst.snd
  have hd : fderiv ℝ G (z, ρ) ((0 : ℝ × ℝ), (1 : ℝ)) =
      -(2 * ρ) * (4 * cos z.1 ^ 2 / (1 - ρ * cos z.1) ^ 4 + sin z.1 ^ 2) := by
    have h' := (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt ρ
      (show HasDerivAt (fun r : ℝ => (z, r)) ((0 : ℝ × ℝ), (1 : ℝ)) ρ from
        (hasDerivAt_const ρ z).prodMk (hasDerivAt_id' ρ))
    exact h'.unique ((hasDerivAt_ovalHeight h3.ne).add_const z.2)
  have hinv : (fderiv ℝ G (z, ρ) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    set L := fderiv ℝ G (z, ρ) ∘L .inr ℝ (ℝ × ℝ) ℝ
    have hne : L 1 ≠ 0 := by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hd]
      exact (deriv_ovalHeight_neg (by linarith) h3).ne
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), by ext; simp⟩
  set g := hG.implicitFunction (by simp) hinv
  have hg : ContDiffAt ℝ ∞ g z := hG.contDiffAt_implicitFunction (by simp) hinv
  have hgz : g z = ρ := hG.implicitFunction_apply_self (by simp) hinv
  refine hg.congr_of_eventuallyEq ?_
  have hQ : ∀ᶠ p : ℝ × ℝ in 𝓝 z, p.2 ∈ Ioo (-(1 / 20) : ℝ) (1 / 4) :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)
  have hpos : ∀ᶠ p in 𝓝 z, 0 < g p :=
    hg.continuousAt.eventually (eventually_gt_nhds (hgz ▸ (by linarith : 0 < ρ)))
  have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝 z, g p * cos p.1 < 1 :=
    (hg.continuousAt.mul (continuous_cos.continuousAt.comp continuousAt_fst)).eventually
      (eventually_lt_nhds (show g z * cos z.1 < 1 by rw [hgz]; exact h3))
  filter_upwards [hQ, hpos, hlt, hG.eventually_apply_implicitFunction (by simp) hinv]
    with p hp hp0 hp1 he
  exact (eq_ovalRadius hp hp0.le hp1 (he.trans h)).symm

/-- The radius does not decrease with the normal coordinate. -/
theorem deriv_ovalRadius_nonneg (s : ℝ) {Q : ℝ} (hQ : Q ∈ Ioo (-(1 / 20) : ℝ) (1 / 4)) :
    0 ≤ deriv (ovalRadius s) Q := by
  rw [← derivWithin_of_isOpen isOpen_Ioo hQ]
  refine MonotoneOn.derivWithin_nonneg fun a ha b hb hab => ?_
  obtain ⟨⟨a1, -, a3⟩, ea⟩ := ovalRadius_spec s ha
  obtain ⟨⟨b1, -, b3⟩, eb⟩ := ovalRadius_spec s hb
  by_contra! hlt
  have := strictAntiOn_ovalHeight s ⟨by linarith, b3⟩ ⟨by linarith, a3⟩ hlt
  linarith

/-! ### Radial maps -/

/-- The derivative of `t ↦ t η (t w)` at `1`. -/
def rayDeriv (η : ℂ → ℝ) (w : ℂ) : ℝ := η w + fderiv ℝ η w w

/-- A positive scaling which grows along the rays gives an injective immersion. -/
theorem injective_radial {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hpos : ∀ w, 0 < η w)
    (hray : ∀ w, 0 < rayDeriv η w) :
    Function.Injective (fun w => η w • w) ∧
      ∀ w, Function.Injective (fderiv ℝ (fun w => η w • w) w) := by
  have hd : ∀ w, DifferentiableAt ℝ η w := fun w => hη.differentiable (by simp) w
  refine ⟨fun v w h => ?_, fun w => ?_⟩
  · simp only at h
    rcases eq_or_ne w 0 with rfl | hw
    · simpa [smul_eq_zero, (hpos v).ne'] using h
    set μ := η w / η v
    have hv : v = μ • w := by
      show v = (η w / η v) • w
      rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (hpos v).ne', one_smul]
    have hmono : StrictMonoOn (fun t : ℝ => t * η (t • w)) (Ioi 0) := by
      have hder : ∀ t, HasDerivAt (fun t : ℝ => t * η (t • w))
          (1 * η (t • w) + t * fderiv ℝ η (t • w) w) t := fun t => by
        refine (hasDerivAt_id t).mul ((hd _).hasFDerivAt.comp_hasDerivAt t ?_)
        simpa using (hasDerivAt_id t).smul_const w
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioi] at ht
      rw [(hder t).deriv, one_mul]
      have := hray (t • w)
      rwa [rayDeriv, map_smul, smul_eq_mul] at this
    have he : μ * η (μ • w) = 1 * η ((1 : ℝ) • w) := by
      rw [← hv, one_smul, one_mul, div_mul_cancel₀ _ (hpos v).ne']
    have := hmono.injOn (div_pos (hpos w) (hpos v)) (mem_Ioi.2 one_pos) he
    rw [hv, show μ = 1 from this, one_smul]
  · have hD : fderiv ℝ (fun w => η w • w) w =
        η w • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ η w).smulRight w :=
      ((hd w).hasFDerivAt.smul (hasFDerivAt_id w)).fderiv
    rw [hD, injective_iff_map_eq_zero]
    intro v hv
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply] at hv
    set μ := -(fderiv ℝ η w v) / η w
    have hvw : v = μ • w := by
      show v = (-(fderiv ℝ η w v) / η w) • w
      rw [div_eq_inv_mul, mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hv, smul_smul,
        inv_mul_cancel₀ (hpos w).ne', one_smul]
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hvw]
    rw [hvw, map_smul, smul_smul, ← add_smul, smul_eq_mul, smul_eq_zero,
      or_iff_left hw] at hv
    have hz : μ * rayDeriv η w = 0 := by rw [rayDeriv]; linarith
    rw [hvw, (mul_eq_zero.1 hz).resolve_right (hray w).ne', zero_smul]

/-- A scaling `η` defined by `η ρ(η² ‖w‖²) √(1 + ‖w‖²) = κ`, with `ρ` positive and increasing,
grows along the rays. -/
theorem rayDeriv_pos_of_identity {η : ℂ → ℝ} {ρ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) {w : ℂ}
    (hη : DifferentiableAt ℝ η w) (hρ : DifferentiableAt ℝ ρ (η w ^ 2 * ‖w‖ ^ 2))
    (hρ0 : 0 < ρ (η w ^ 2 * ‖w‖ ^ 2)) (hρ' : 0 ≤ deriv ρ (η w ^ 2 * ‖w‖ ^ 2))
    (hid : ∀ v, η v * ρ (η v ^ 2 * ‖v‖ ^ 2) * sqrt (1 + ‖v‖ ^ 2) = κ) :
    0 < rayDeriv η w := by
  set n := ‖w‖ ^ 2
  set f : ℝ → ℝ := fun t => t * η (t • w)
  have hf : HasDerivAt f (rayDeriv η w) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • w) w 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
    have h1 := (hasDerivAt_id (1 : ℝ)).mul (HasFDerivAt.comp_hasDerivAt_of_eq
      (l := η) (1 : ℝ) hη.hasFDerivAt hl (one_smul ℝ w).symm)
    simp only [id, Function.comp_apply, one_smul, one_mul] at h1
    exact h1
  have hsq : ∀ t, η (t • w) ^ 2 * ‖t • w‖ ^ 2 = f t ^ 2 * n := fun t => by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]; simp only [f, n]; ring
  have hL : HasDerivAt (fun t => f t * ρ (f t ^ 2 * n) * sqrt (1 + t ^ 2 * n))
      ((rayDeriv η w * ρ (f 1 ^ 2 * n) +
          f 1 * (deriv ρ (f 1 ^ 2 * n) * (2 * f 1 * rayDeriv η w * n))) * sqrt (1 + 1 ^ 2 * n) +
        f 1 * ρ (f 1 ^ 2 * n) * (1 / (2 * sqrt (1 + 1 ^ 2 * n)) * (2 * 1 * n))) 1 := by
    have hρd : HasDerivAt ρ (deriv ρ (f 1 ^ 2 * n)) (f 1 ^ 2 * n) := by
      have : f 1 = η w := by simp [f]
      rw [this]; exact hρ.hasDerivAt
    have h1 : HasDerivAt (fun t => f t ^ 2 * n) (2 * f 1 * rayDeriv η w * n) 1 := by
      simpa using (hf.pow 2).mul_const n
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * n) (2 * 1 * n) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).pow 2 |>.mul_const n).const_add 1
    exact (hf.mul (hρd.comp 1 h1)).mul
      ((Real.hasDerivAt_sqrt (by positivity)).comp 1 h2)
  have hR : HasDerivAt (fun t => f t * ρ (f t ^ 2 * n) * sqrt (1 + t ^ 2 * n)) κ 1 := by
    have e : (fun t => f t * ρ (f t ^ 2 * n) * sqrt (1 + t ^ 2 * n)) = fun t => t * κ := by
      funext t
      have hn : ‖t • w‖ ^ 2 = t ^ 2 * n := by rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
      rw [← hid (t • w), hsq, hn]
      simp only [f]
      ring
    rw [e]
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const κ
  have e := hL.unique hR
  have hf1 : f 1 = η w := by simp [f]
  rw [hf1] at e
  have hR2 : 0 < sqrt (1 + n) := sqrt_pos.2 (by positivity)
  have hid' := hid w
  have hn0 : (0 : ℝ) ≤ n := by positivity
  simp only [one_pow, one_mul, mul_one] at e
  set D := rayDeriv η w
  set r := sqrt (1 + n)
  have hr2 : r ^ 2 = 1 + n := sq_sqrt (by positivity)
  have hkey : D * (ρ (η w ^ 2 * n) + η w ^ 2 * deriv ρ (η w ^ 2 * n) * 2 * n) * r =
      κ / r ^ 2 := by
    rw [eq_div_iff (by positivity)]
    field_simp at e
    linear_combination r * e - n * hid' + κ * hr2
  have hpos : 0 < D * (ρ (η w ^ 2 * n) + η w ^ 2 * deriv ρ (η w ^ 2 * n) * 2 * n) :=
    pos_of_mul_pos_left (hkey ▸ by positivity) hR2.le
  exact pos_of_mul_pos_left hpos (by positivity)

/-- A scaling of the normal coordinate which is `1 / 8` on the unit disc and maps the plane into
the disc of radius `1 / 4`. -/
def normalScale (w : ℂ) : ℝ :=
  ((1 - smoothTransition (‖w‖ ^ 2 - 1)) +
    smoothTransition (‖w‖ ^ 2 - 1) * (2 / sqrt (1 + ‖w‖ ^ 2))) / 8

theorem contDiff_normalScale : ContDiff ℝ ∞ normalScale := by
  have hn : ContDiff ℝ ∞ fun w : ℂ => ‖w‖ ^ 2 := contDiff_norm_sq ℝ
  have hσ : ContDiff ℝ ∞ fun w : ℂ => smoothTransition (‖w‖ ^ 2 - 1) :=
    smoothTransition.contDiff.comp (hn.sub contDiff_const)
  exact ((contDiff_const.sub hσ).add (hσ.mul (contDiff_const.div
    ((contDiff_const.add hn).sqrt fun w => ne_of_gt (by positivity))
    fun w => (sqrt_pos.2 (by positivity)).ne'))).div_const _

theorem normalScale_eq {w : ℂ} (hw : ‖w‖ ≤ 1) : normalScale w = 1 / 8 := by
  rw [normalScale, smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w])]
  simp

theorem normalScale_pos (w : ℂ) : 0 < normalScale w := by
  refine div_pos ?_ (by norm_num)
  have h2 : 0 < 2 / sqrt (1 + ‖w‖ ^ 2) := by positivity
  exact convex_Ioi (0 : ℝ) (mem_Ioi.2 one_pos) (mem_Ioi.2 h2)
    (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _)
    (sub_add_cancel 1 (smoothTransition (‖w‖ ^ 2 - 1))) |>.trans_eq (by simp)

theorem norm_normalScale_smul_le (w : ℂ) : ‖normalScale w • w‖ ≤ 1 / 4 := by
  rw [norm_smul, Real.norm_of_nonneg (normalScale_pos w).le, normalScale]
  set σ := smoothTransition (‖w‖ ^ 2 - 1)
  set r := ‖w‖
  have hr : 0 ≤ r := norm_nonneg w
  have h0 : 0 ≤ σ := smoothTransition.nonneg _
  have h1 : σ ≤ 1 := smoothTransition.le_one _
  have hs : r ≤ sqrt (1 + r ^ 2) := le_sqrt_of_sq_le (by linarith)
  have hA : 2 / sqrt (1 + r ^ 2) * r ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hB : (1 - σ) * r ≤ (1 - σ) * 2 := by
    rcases le_or_gt r 2 with hr2 | hr2
    · exact mul_le_mul_of_nonneg_left hr2 (sub_nonneg.2 h1)
    · simp [σ, smoothTransition.one_of_one_le (show 1 ≤ ‖w‖ ^ 2 - 1 by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left hA h0]

/-- The scaling grows along the rays. -/
theorem rayDeriv_normalScale_pos (w : ℂ) : 0 < rayDeriv normalScale w := by
  set n := ‖w‖ ^ 2
  set σ := smoothTransition (n - 1)
  set D := deriv smoothTransition (n - 1)
  set r := sqrt (1 + n)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 1 + n := sq_sqrt (by positivity)
  have hl : HasDerivAt (fun t : ℝ => t • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have h0 : HasDerivAt (fun t : ℝ => t ^ 2 * n) (2 * n) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const n
  have hσ : HasDerivAt (fun t : ℝ => smoothTransition (t ^ 2 * n - 1)) (D * (2 * n)) 1 :=
    HasDerivAt.comp_of_eq (1 : ℝ)
      (smoothTransition.contDiffAt.differentiableAt (n := 1) one_ne_zero).hasDerivAt
      (h0.sub_const 1) (by ring)
  have hA : HasDerivAt (fun t : ℝ => 2 / sqrt (1 + t ^ 2 * n)) (-(2 * n) / r ^ 3) 1 := by
    have h2 := (hasDerivAt_const (1 : ℝ) (2 : ℝ)).div (HasDerivAt.comp_of_eq (1 : ℝ)
      (Real.hasDerivAt_sqrt (show (1 + n) ≠ 0 by positivity)) (h0.const_add 1) (by ring))
      (by simp [hr.ne', r])
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, one_pow, one_mul]
    field_simp
    ring
  have hη : HasDerivAt (fun t : ℝ => normalScale (t • w))
      ((-(D * (2 * n)) + (D * (2 * n) * (2 / r) + σ * (-(2 * n) / r ^ 3))) / 8) 1 := by
    have e : (fun t : ℝ => normalScale (t • w)) = fun t =>
        ((1 - smoothTransition (t ^ 2 * n - 1)) +
          smoothTransition (t ^ 2 * n - 1) * (2 / sqrt (1 + t ^ 2 * n))) / 8 := by
      funext t; rw [normalScale, norm_smul, mul_pow, norm_eq_abs, sq_abs]
    rw [e]
    refine (((hσ.const_sub 1).add (hσ.mul hA)).div_const 8).congr_deriv ?_
    simp [σ, r]
  have h3 := hη.unique (HasFDerivAt.comp_hasDerivAt_of_eq (l := normalScale) (1 : ℝ)
    (contDiff_normalScale.differentiable (by simp) w).hasFDerivAt hl (one_smul ℝ w).symm)
  have hD0 : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hgain : 0 ≤ D * (2 / r - 1) := by
    rcases le_or_gt n 3 with h | h
    · refine mul_nonneg hD0 (sub_nonneg.2 ?_)
      rw [le_div_iff₀ hr, one_mul]
      nlinarith
    · have hD : D = 0 := by
        have hev : smoothTransition =ᶠ[𝓝 (n - 1)] fun _ => (1 : ℝ) :=
          (eventually_gt_nhds (show (1 : ℝ) < n - 1 by linarith)).mono
            fun x hx => smoothTransition.one_of_one_le hx.le
        simp [D, hev.deriv_eq]
      simp [hD]
  have h1 : σ ≤ 1 := smoothTransition.le_one _
  have h0' : 0 ≤ σ := smoothTransition.nonneg _
  have hmain : 0 < (1 - σ) + σ * (2 / r ^ 3) :=
    convex_Ioi (0 : ℝ) (mem_Ioi.2 one_pos) (mem_Ioi.2 (by positivity : (0 : ℝ) < 2 / r ^ 3))
      (sub_nonneg.2 h1) h0' (sub_add_cancel 1 σ) |>.trans_eq (by simp)
  rw [rayDeriv, ← h3, normalScale]
  have hsum : σ * (2 / r) + σ * (-(2 * n) / r ^ 3) = σ * (2 / r ^ 3) := by
    field_simp
    linear_combination σ * hr2
  show 0 < ((1 - σ) + σ * (2 / r)) / 8 + _
  nlinarith [mul_nonneg hn0 hgain, hsum, hmain]

end HandleCalculus.BirthModel

end
