/-
Plane profiles from which the loops on the collar of a thickened ribbon graph are built.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.Exists
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Profiles of the loops on a collar

The collar of a thickened ribbon graph is drawn in the coordinates `(x, 1 + squash Y, squash Z)`
of a vertex chart, which send the whole plane `(Y, Z)` onto a square. An arch joins two vertical
lines of the plane `(x, Y)`; a roll goes round the half axis in the plane `(Y, Z)`; the two blends
continue an arch over an edge and round a corner.

## Main definitions

* `LatticeConjectures.Skein.squash`, `LatticeConjectures.Skein.height`: the squash of the line
  and its inverse.
* `LatticeConjectures.Skein.turning`: the angle of the tangent, constant off `(-1, 1)`.
* `LatticeConjectures.Skein.arch`, `LatticeConjectures.Skein.roll`: the two profiles.
* `LatticeConjectures.Skein.bandTime`, `LatticeConjectures.Skein.rollTime`: the two blends.

## Main results

* `LatticeConjectures.Skein.arch_injective`, `LatticeConjectures.Skein.arch_ne_of_disjoint`,
  `LatticeConjectures.Skein.arch_ne_of_nested`: arches of parallel or nested spans are disjoint.
* `LatticeConjectures.Skein.roll_injective`: rolls of different radius are disjoint.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The diffeomorphism of the line onto the interval from `-1` to `1`. -/
def squash (x : ℝ) : ℝ :=
  2 / π * arctan x

/-- The inverse of `squash`. -/
def height (r : ℝ) : ℝ :=
  tan (π / 2 * r)

/-- The squash is smooth. -/
theorem contDiff_squash {n : ℕ∞} : ContDiff ℝ n squash :=
  contDiff_const.mul contDiff_arctan

/-- The derivative of the squash. -/
theorem hasDerivAt_squash (x : ℝ) : HasDerivAt squash (2 / π * (1 / (1 + x ^ 2))) x :=
  (hasDerivAt_arctan x).const_mul _

/-- The derivative of the squash is positive. -/
theorem squash_deriv_pos (x : ℝ) : 0 < 2 / π * (1 / (1 + x ^ 2)) := by positivity

/-- The squash is strictly increasing. -/
theorem strictMono_squash : StrictMono squash := fun _ _ h =>
  mul_lt_mul_of_pos_left (arctan_strictMono h) (by positivity)

/-- The squash takes its values between `-1` and `1`. -/
theorem squash_mem_Ioo (x : ℝ) : squash x ∈ Ioo (-1 : ℝ) 1 := by
  have h₁ := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two x) (show 0 < 2 / π by positivity)
  have h₂ := mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan x) (show 0 < 2 / π by positivity)
  have h₃ : 2 / π * (π / 2) = 1 := by field_simp
  constructor <;> simp only [squash] <;> linarith

/-- The squash of zero. -/
theorem squash_zero : squash 0 = 0 := by simp [squash]

/-- The squash is odd. -/
theorem squash_neg (x : ℝ) : squash (-x) = -squash x := by simp [squash, arctan_neg]

/-- The squash undoes the height. -/
theorem squash_height {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : squash (height r) = r := by
  have h₁ : π / 2 * r < π / 2 := by nlinarith [pi_pos, hr.2]
  have h₂ : -(π / 2) < π / 2 * r := by nlinarith [pi_pos, hr.1]
  rw [squash, height, arctan_tan h₂ h₁]
  field_simp

/-- The height is continuous. -/
theorem continuousOn_height : ContinuousOn height (Ioo (-1) 1) := fun r hr =>
  ((contDiffAt_tan.2 (cos_pos_of_mem_Ioo
      ⟨by simp only [id_eq]; nlinarith [pi_pos, hr.1],
        by simp only [id_eq]; nlinarith [pi_pos, hr.2]⟩).ne').comp r
    (contDiffAt_const.mul contDiffAt_id) (n := 0)).continuousAt.continuousWithinAt

/-- The height is positive on the positive side. -/
theorem height_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < height r :=
  tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [pi_pos, hr.1]) (by nlinarith [pi_pos, hr.2])

/-- The cosine in the height does not vanish. -/
theorem cos_height_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < cos (π / 2 * r) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hr.1], by nlinarith [pi_pos, hr.2]⟩

/-- The height is smooth. -/
theorem contDiffAt_height {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {n : ℕ∞} :
    ContDiffAt ℝ n height r :=
  (contDiffAt_tan.2 (cos_height_pos hr).ne').comp r (contDiffAt_const.mul contDiffAt_id)

/-- The derivative of the height. -/
theorem hasDerivAt_height {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt height (1 / cos (π / 2 * r) ^ 2 * (π / 2)) r := by
  have h := (hasDerivAt_id r).const_mul (π / 2)
  rw [mul_one] at h
  exact (hasDerivAt_tan (cos_height_pos hr).ne').comp r h

/-- The derivative of the smooth step, between zero and one. -/
theorem hasDerivAt_smoothTransition {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    ∃ c, 0 < c ∧ HasDerivAt smoothTransition c x := by
  have key : ∀ y : ℝ, 0 < y →
      HasDerivAt expNegInvGlue (exp (-y⁻¹) * (y ^ 2)⁻¹) y := fun y hy => by
    simpa [expNegInvGlue, hy.not_ge] using expNegInvGlue_hasDerivAt_of_pos hy
  have hd := (key (1 - x) (by linarith)).comp x ((hasDerivAt_id x).const_sub 1)
  have hq := (key x h₀).div ((key x h₀).add hd) (smoothTransition.pos_denom x).ne'
  refine ⟨_, ?_, hq⟩
  have e₁ := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
  have e₂ := expNegInvGlue.pos_of_pos h₀
  have p₁ : 0 < exp (-x⁻¹) * (x ^ 2)⁻¹ := by positivity
  have p₂ : 0 < exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ := by
    have : 0 < 1 - x := by linarith
    positivity
  refine div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2)
  simp only [Function.comp_apply, Pi.add_apply]
  nlinarith [mul_pos p₁ e₁, mul_pos p₂ e₂]

/-- The angle of the tangent of an arch or a roll. -/
def turning (w : ℝ) : ℝ :=
  π * smoothTransition ((w + 1) / 2)

/-- The angle is zero before `-1`. -/
theorem turning_of_le {w : ℝ} (hw : w ≤ -1) : turning w = 0 := by
  rw [turning, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The angle is a half turn after `1`. -/
theorem turning_of_ge {w : ℝ} (hw : 1 ≤ w) : turning w = π := by
  rw [turning, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angle lies between zero and a half turn. -/
theorem turning_mem_Icc (w : ℝ) : turning w ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
    mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩

/-- The angle is smooth. -/
theorem contDiff_turning {n : ℕ∞} : ContDiff ℝ n turning :=
  contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))

/-- The derivative of the angle. -/
theorem hasDerivAt_turning (w : ℝ) : HasDerivAt turning (deriv turning w) w :=
  ((contDiff_turning (n := ⊤)).differentiable (by simp) w).hasDerivAt

/-- The angle does not decrease. -/
theorem monotone_turning : Monotone turning := fun _ _ h =>
  mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) pi_pos.le

/-- The derivative of the angle is not negative. -/
theorem deriv_turning_nonneg (w : ℝ) : 0 ≤ deriv turning w :=
  monotone_turning.deriv_nonneg

/-- The derivative of the angle is positive between `-1` and `1`. -/
theorem deriv_turning_pos {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) : 0 < deriv turning w := by
  obtain ⟨c, hc, h⟩ := hasDerivAt_smoothTransition (x := (w + 1) / 2) (by linarith [hw.1])
    (by linarith [hw.2])
  have h' : HasDerivAt turning (π * (c * (1 / 2))) w :=
    HasDerivAt.const_mul π (h.comp (h₂ := smoothTransition) w
      (((hasDerivAt_id w).add_const 1).div_const 2))
  rw [h'.deriv]
  positivity

/-- The angle increases strictly between `-1` and `1`. -/
theorem strictMonoOn_turning : StrictMonoOn turning (Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_turning (n := ⊤)).continuous.continuousOn
    fun w hw => deriv_turning_pos (by rwa [interior_Icc] at hw)

/-- The angle turned round. -/
theorem turning_neg (w : ℝ) : turning (-w) = π - turning w := by
  rw [turning, turning, show (-w + 1) / 2 = 1 - (w + 1) / 2 by ring, Real.smoothTransition_one_sub]
  ring

/-- Half way the angle is a right one. -/
theorem turning_zero : turning 0 = π / 2 := by
  have h := turning_neg 0
  rw [neg_zero] at h
  linarith

/-- The sine of the angle is not negative. -/
theorem sin_turning_nonneg (w : ℝ) : 0 ≤ sin (turning w) :=
  sin_nonneg_of_nonneg_of_le_pi (turning_mem_Icc w).1 (turning_mem_Icc w).2

/-- The product of the parameter with the cosine of its angle is negative off zero. -/
theorem mul_cos_turning_neg {w : ℝ} (hw : w ≠ 0) : w * cos (turning w) < 0 := by
  have h₀ := turning_zero
  have key : ∀ u, u < 0 → 0 < cos (turning u) := by
    intro u hu
    refine cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (by linarith [pi_pos]) (turning_mem_Icc u).1, ?_⟩
    rcases le_or_gt u (-1) with h | h
    · rw [turning_of_le h]; linarith [pi_pos]
    · rw [← h₀]
      exact strictMonoOn_turning ⟨h.le, by linarith⟩ (by constructor <;> norm_num) hu
  rcases lt_or_gt_of_ne hw with h | h
  · exact mul_neg_of_neg_of_pos h (key w h)
  · have := key (-w) (by linarith)
    rw [turning_neg, cos_pi_sub] at this
    nlinarith

/-- An arch from `(m - R, ·)` over to `(m + R, ·)` in the plane, of depth `κ R`. -/
def arch (m R κ w : ℝ) : ℝ × ℝ :=
  (m - R * cos (turning w), w ^ 2 - 2 - κ * R * sin (turning w))

/-- The ends of an arch are vertical. -/
theorem arch_of_le {m R κ w : ℝ} (hw : w ≤ -1) : arch m R κ w = (m - R, w ^ 2 - 2) := by
  simp [arch, turning_of_le hw]

/-- The ends of an arch are vertical. -/
theorem arch_of_ge {m R κ w : ℝ} (hw : 1 ≤ w) : arch m R κ w = (m + R, w ^ 2 - 2) := by
  simp [arch, turning_of_ge hw]

/-- An arch stays over its span. -/
theorem abs_arch_fst_sub_le (m R κ w : ℝ) : |(arch m R κ w).1 - m| ≤ |R| := by
  simp only [arch, sub_sub_cancel_left, abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

/-- An arch stays below the height of its parameter. -/
theorem arch_snd_le {m R κ w : ℝ} (h : 0 ≤ κ * R) : (arch m R κ w).2 ≤ w ^ 2 - 2 := by
  simp only [arch]
  nlinarith [mul_nonneg h (sin_turning_nonneg w)]

/-- The middle of an arch is lower than its ends. -/
theorem arch_snd_lt {m R κ w : ℝ} (h : 0 ≤ κ * R) (hw : w ∈ Ioo (-1 : ℝ) 1) :
    (arch m R κ w).2 < -1 := by
  have h' := arch_snd_le (m := m) (w := w) h
  nlinarith [hw.1, hw.2]

/-- Two arches with one middle and one side are equal only when all their data are. -/
theorem arch_injective {m R R' κ w w' : ℝ} (h : 0 < κ * R) (h' : 0 < κ * R')
    (he : arch m R κ w = arch m R' κ w') : R = R' ∧ w = w' := by
  have hR : R ≠ 0 := by rintro rfl; simp at h
  have hsame : 0 < R * R' := by
    rcases lt_or_gt_of_ne hR with hn | hn
    · have hk : κ < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg hn (by nlinarith)
    · have hk : 0 < κ := by nlinarith
      exact mul_pos hn (by nlinarith)
  wlog hle : w ^ 2 ≤ w' ^ 2 generalizing R R' w w'
  · exact And.imp Eq.symm Eq.symm (this h' h he.symm (by rintro rfl; simp at h')
      (by linarith [mul_comm R R']) (le_of_not_ge hle))
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg Prod.snd he
  by_cases hw : w ∈ Ioo (-1 : ℝ) 1
  · by_cases hw' : w' ∈ Ioo (-1 : ℝ) 1
    · simp only [arch] at e₁ e₂
      have e₁' : R * cos (turning w) = R' * cos (turning w') := by linarith
      have hsq : ∀ u, sin (turning u) ^ 2 + cos (turning u) ^ 2 = 1 := fun u => sin_sq_add_cos_sq _
      have hns := sin_turning_nonneg w
      have hns' := sin_turning_nonneg w'
      -- the angle of the smaller parameter is nearer to a right one
      have hcos : cos (turning w) ^ 2 ≤ cos (turning w') ^ 2 := by
        have key : ∀ u, u ∈ Ioo (-1 : ℝ) 1 →
            cos (turning u) ^ 2 = cos (turning (-|u|)) ^ 2 := fun u _ => by
          rcases abs_choice u with h | h <;> rw [h]
          · rw [turning_neg, cos_pi_sub]; ring
          · rw [neg_neg]
        rw [key w hw, key w' hw']
        have hmono : turning (-|w'|) ≤ turning (-|w|) :=
          monotone_turning (neg_le_neg (sq_le_sq.1 hle))
        have h1 := turning_mem_Icc (-|w'|)
        have h2 : turning (-|w|) ≤ π / 2 := by
          rw [← turning_zero]; exact monotone_turning (neg_nonpos.2 (abs_nonneg w))
        have hc := cos_le_cos_of_nonneg_of_le_pi h1.1 (by linarith [pi_pos]) hmono
        have h0 : 0 ≤ cos (turning (-|w|)) :=
          cos_nonneg_of_mem_Icc ⟨by linarith [(turning_mem_Icc (-|w|)).1, pi_pos], h2⟩
        nlinarith
      have hA : 0 ≤ κ * R * sin (turning w) := mul_nonneg h.le hns
      have hB : 0 ≤ κ * R' * sin (turning w') := mul_nonneg h'.le hns'
      have hAB : (κ * R * sin (turning w)) ^ 2 - (κ * R' * sin (turning w')) ^ 2 =
          (κ * R) ^ 2 - (κ * R') ^ 2 := by
        linear_combination (κ * R) ^ 2 * hsq w - (κ * R') ^ 2 * hsq w'
          - κ ^ 2 * (R * cos (turning w) + R' * cos (turning w')) * e₁'
      by_cases hc0 : cos (turning w') = 0
      · have hw0 : w' = 0 := by
          by_contra h0
          exact absurd (mul_cos_turning_neg h0) (by simp [hc0])
        have hw1 : w = 0 := by nlinarith [sq_nonneg w]
        subst hw0 hw1
        have : κ * R = κ * R' := by
          rw [turning_zero, sin_pi_div_two] at e₂; linarith
        refine ⟨mul_left_cancel₀ (fun h0 => by simp [h0] at h) this, rfl⟩
      · have hpos : 0 < cos (turning w') ^ 2 := by positivity
        have hsqR : R' ^ 2 ≤ R ^ 2 := by
          have e : R ^ 2 * cos (turning w) ^ 2 = R' ^ 2 * cos (turning w') ^ 2 := by
            linear_combination (R * cos (turning w) + R' * cos (turning w')) * e₁'
          nlinarith [sq_nonneg R, mul_le_mul_of_nonneg_left hcos (sq_nonneg R)]
        have hAB' : κ * R' * sin (turning w') ≤ κ * R * sin (turning w) := by
          have : (κ * R') ^ 2 ≤ (κ * R) ^ 2 := by nlinarith [sq_nonneg κ]
          nlinarith
        have hww : w ^ 2 = w' ^ 2 := by nlinarith
        have hAB'' : (κ * R) ^ 2 = (κ * R') ^ 2 := by
          have : κ * R * sin (turning w) = κ * R' * sin (turning w') := by nlinarith
          rw [this, sub_self] at hAB
          linarith
        have hκR : κ * R = κ * R' := (pow_left_inj₀ h.le h'.le two_ne_zero).1 hAB''
        have hRR : R = R' := mul_left_cancel₀ (fun h0 => by simp [h0] at h) hκR
        subst hRR
        exact ⟨rfl, strictMonoOn_turning.injOn (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hw')
          (injOn_cos (turning_mem_Icc w) (turning_mem_Icc w') (mul_left_cancel₀ hR e₁'))⟩
    · exfalso
      have h1 : -1 ≤ (arch m R' κ w').2 := by
        rcases (not_and_or.1 hw') with h0 | h0
        · rw [arch_of_le (not_lt.1 h0)]; nlinarith [not_lt.1 h0]
        · rw [arch_of_ge (not_lt.1 h0)]; nlinarith [not_lt.1 h0]
      linarith [arch_snd_lt (m := m) h.le hw]
  · have hw' : w' ∉ Ioo (-1 : ℝ) 1 := fun h0 => by
      rcases (not_and_or.1 hw) with h | h <;> nlinarith [h0.1, h0.2, not_lt.1 h]
    have hw0 : ∀ u : ℝ, u ∉ Ioo (-1 : ℝ) 1 → u ≤ -1 ∨ 1 ≤ u := fun u hu =>
      (not_and_or.1 hu).imp not_lt.1 not_lt.1
    rcases hw0 w hw with a | a <;> rcases hw0 w' hw' with b | b
    · rw [arch_of_le a, arch_of_le b] at he
      simp only [Prod.mk.injEq] at he
      exact ⟨by linarith [he.1], by nlinarith [he.2]⟩
    · rw [arch_of_le a, arch_of_ge b] at he
      simp only [Prod.mk.injEq] at he
      have : R = -R' := by linarith [he.1]
      subst this
      nlinarith
    · rw [arch_of_ge a, arch_of_le b] at he
      simp only [Prod.mk.injEq] at he
      have : R = -R' := by linarith [he.1]
      subst this
      nlinarith
    · rw [arch_of_ge a, arch_of_ge b] at he
      simp only [Prod.mk.injEq] at he
      exact ⟨by linarith [he.1], by nlinarith [he.2]⟩

/-- Arches over disjoint spans are disjoint. -/
theorem arch_ne_of_disjoint {m m' R R' κ κ' w w' : ℝ} (h : |R| + |R'| < |m - m'|) :
    arch m R κ w ≠ arch m' R' κ' w' := by
  intro he
  have h₁ := abs_arch_fst_sub_le m R κ w
  have h₂ := abs_arch_fst_sub_le m' R' κ' w'
  rw [he] at h₁
  have := abs_sub_le m (arch m' R' κ' w').1 m'
  rw [abs_sub_comm m (arch m' R' κ' w').1] at this
  linarith

/-- Two sides whose squares differ by `g` times a bound differ by half of `g`. -/
private theorem half_gap_le {g N A B : ℝ} (hg : 0 < g) (hN : 0 < N) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsum : A + B ≤ 2 * N) (h : g * N ≤ A ^ 2 - B ^ 2) : g / 2 ≤ A - B := by
  rcases le_or_gt A B with hle | hlt
  · nlinarith [mul_le_mul hle hle hA hB, mul_pos hg hN]
  · nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hlt.le)]

/-- Arches over nested spans are disjoint when they are deep enough for the gap between the
spans. -/
theorem arch_ne_of_nested {m m' R R' κ κ' K g w w' : ℝ} (hκ : κ * R = K * |R|)
    (hκ' : κ' * R' = K * |R'|) (hg : 0 < g) (hK : 2 < K * g)
    (h : |m - m'| + |R| ≤ |R'| - g) : arch m R κ w ≠ arch m' R' κ' w' := by
  intro he
  have hK0 : 0 < K := by
    by_contra h0
    nlinarith [not_lt.1 h0]
  have hR' : g ≤ |R'| := by linarith [abs_nonneg (m - m'), abs_nonneg R]
  have hX : |(arch m' R' κ' w').1 - m'| ≤ |R'| - g := by
    rw [← he]
    linarith [abs_sub_le (arch m R κ w).1 m m', abs_arch_fst_sub_le m R κ w]
  have hout : w' ∈ Ioo (-1 : ℝ) 1 := by
    by_contra h0
    rcases (not_and_or.1 h0) with h1 | h1
    · rw [arch_of_le (not_lt.1 h1)] at hX
      simp only [sub_sub_cancel_left, abs_neg] at hX
      linarith
    · rw [arch_of_ge (not_lt.1 h1)] at hX
      simp only [add_sub_cancel_left] at hX
      linarith
  have hk' : 0 ≤ κ' * R' := hκ' ▸ mul_nonneg hK0.le (abs_nonneg _)
  have hlow := arch_snd_lt (m := m') hk' hout
  have hin : w ∈ Ioo (-1 : ℝ) 1 := by
    by_contra h0
    rcases (not_and_or.1 h0) with h1 | h1
    · have := congrArg Prod.snd he
      rw [arch_of_le (not_lt.1 h1)] at this
      nlinarith [not_lt.1 h1]
    · have := congrArg Prod.snd he
      rw [arch_of_ge (not_lt.1 h1)] at this
      nlinarith [not_lt.1 h1]
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg Prod.snd he
  simp only [arch, hκ, hκ'] at e₁ e₂
  set A := |R'| * sin (turning w') with hA
  set B := |R| * sin (turning w) with hB
  have hA0 : 0 ≤ A := mul_nonneg (abs_nonneg _) (sin_turning_nonneg w')
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg _) (sin_turning_nonneg w)
  have hA1 : A ≤ |R'| := mul_le_of_le_one_right (abs_nonneg _) (sin_le_one _)
  have hB1 : B ≤ |R| := mul_le_of_le_one_right (abs_nonneg _) (sin_le_one _)
  have hsqA : A ^ 2 = R' ^ 2 - (R' * cos (turning w')) ^ 2 := by
    rw [hA, mul_pow, sq_abs, sin_sq]; ring
  have hsqB : B ^ 2 = R ^ 2 - (R * cos (turning w)) ^ 2 := by
    rw [hB, mul_pow, sq_abs, sin_sq]; ring
  set u := R * cos (turning w)
  have hu : |u| ≤ |R| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hu' : R' * cos (turning w') = u + (m' - m) := by linarith
  have hmix : |u * (m' - m)| ≤ |R| * |m - m'| := by
    rw [abs_mul, abs_sub_comm m m']
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hdiff : g * |R'| ≤ A ^ 2 - B ^ 2 := by
    rw [hsqA, hsqB, hu']
    have h₁ : (|m - m'| + |R|) ^ 2 ≤ (|R'| - g) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) h 2
    have h₂ : g * g ≤ g * |R'| := mul_le_mul_of_nonneg_left hR' hg.le
    have h₃ := (abs_le.1 hmix).2
    linarith [sq_abs R, sq_abs R', sq_abs (m - m')]
  have hAB : g / 2 ≤ A - B :=
    half_gap_le hg (hg.trans_le hR') hA0 hB0 (by linarith [abs_nonneg (m - m')]) hdiff
  have e₂' : w ^ 2 - K * B = w' ^ 2 - K * A := by rw [hA, hB]; linarith
  have hw := hout.1
  have hw₂ := hout.2
  nlinarith [mul_le_mul_of_nonneg_left hAB hK0.le, sq_nonneg w]

/-- The roll round the half axis in the plane, at distance `ρ`. -/
def roll (ρ v : ℝ) : ℝ × ℝ :=
  (4 - v ^ 2 + ρ * sin (turning v), ρ * cos (turning v))

/-- The ends of a roll are flat. -/
theorem roll_of_le {ρ v : ℝ} (hv : v ≤ -1) : roll ρ v = (4 - v ^ 2, ρ) := by
  simp [roll, turning_of_le hv]

/-- The ends of a roll are flat. -/
theorem roll_of_ge {ρ v : ℝ} (hv : 1 ≤ v) : roll ρ v = (4 - v ^ 2, -ρ) := by
  simp [roll, turning_of_ge hv]

/-- A roll stays right of the height of its parameter. -/
theorem le_roll_fst {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℝ) : 4 - v ^ 2 ≤ (roll ρ v).1 := by
  simp only [roll]
  nlinarith [mul_nonneg hρ (sin_turning_nonneg v)]

/-- A roll turned round is the mirrored roll. -/
theorem roll_neg (ρ v : ℝ) : roll ρ (-v) = ((roll ρ v).1, -(roll ρ v).2) := by
  simp [roll, turning_neg, sin_pi_sub, cos_pi_sub]

/-- Two rolls are equal only when radius and parameter are. -/
theorem roll_injective {ρ ρ' v v' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (he : roll ρ v = roll ρ' v') : ρ = ρ' ∧ v = v' := by
  have hsign : ∀ {ρ v : ℝ}, 0 < ρ → (0 < (roll ρ v).2 ↔ v < 0) ∧ ((roll ρ v).2 = 0 ↔ v = 0) := by
    intro ρ v hρ
    rcases lt_trichotomy v 0 with h | rfl | h
    · have hc : 0 < cos (turning v) := by nlinarith [mul_cos_turning_neg h.ne]
      simp [roll, hρ, hρ.ne', hc, hc.ne', h, h.ne]
    · simp [roll, turning_zero]
    · have hc : cos (turning v) < 0 := by nlinarith [mul_cos_turning_neg h.ne']
      simp [roll, hρ, hρ.ne', hc.ne, hc.not_gt, h.not_gt, h.ne']
  have hneg : ∀ {ρ ρ' v v' : ℝ}, 0 < ρ → 0 < ρ' → v ≤ v' → v' < 0 →
      roll ρ v = roll ρ' v' → ρ = ρ' ∧ v = v' := by
    intro ρ ρ' v v' hρ hρ' hle hv' he
    rcases hle.lt_or_eq with hlt | rfl
    · exfalso
      have e₁ := congrArg Prod.fst he
      have e₂ := congrArg Prod.snd he
      simp only [roll] at e₁ e₂
      have hc : 0 < cos (turning v') := by nlinarith [mul_cos_turning_neg hv'.ne]
      have hc' : cos (turning v') ≤ cos (turning v) :=
        cos_le_cos_of_nonneg_of_le_pi (turning_mem_Icc v).1 (turning_mem_Icc v').2
          (monotone_turning hle)
      have hs : sin (turning v) ≤ sin (turning v') := by
        refine sin_le_sin_of_le_of_le_pi_div_two (by linarith [(turning_mem_Icc v).1, pi_pos]) ?_
          (monotone_turning hle)
        rw [← turning_zero]
        exact monotone_turning hv'.le
      have hρle : ρ ≤ ρ' := by nlinarith
      nlinarith [mul_le_mul hρle hs (sin_turning_nonneg v) hρ'.le]
    · have e₂ := congrArg Prod.snd he
      have hc : cos (turning v) ≠ 0 := fun h0 => by
        simpa [h0] using mul_cos_turning_neg hv'.ne
      exact ⟨mul_right_cancel₀ hc e₂, rfl⟩
  rcases lt_trichotomy v 0 with h | rfl | h
  · have h' : v' < 0 := by rwa [← (hsign hρ').1, ← he, (hsign hρ).1]
    rcases le_total v v' with hl | hl
    · exact hneg hρ hρ' hl h' he
    · exact And.imp Eq.symm Eq.symm (hneg hρ' hρ hl h he.symm)
  · have h' : v' = 0 := by rw [← (hsign hρ').2, ← he, (hsign hρ).2]
    subst h'
    have := congrArg Prod.fst he
    simp only [roll, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      turning_zero, sin_pi_div_two, mul_one, cos_pi_div_two, mul_zero, add_right_inj] at this
    exact ⟨this, rfl⟩
  · have he' : roll ρ (-v) = roll ρ' (-v') := by rw [roll_neg, roll_neg, he]
    have h' : -v' < 0 := by rw [← (hsign hρ').1, ← he', (hsign hρ).1]; linarith
    rcases le_total (-v) (-v') with hl | hl
    · exact And.imp id (fun e => neg_injective e) (hneg hρ hρ' hl h' he')
    · exact And.imp Eq.symm (fun e => neg_injective e.symm)
        (hneg hρ' hρ hl (by linarith) he'.symm)

/-- A wider roll is further right at each level. -/
theorem roll_fst_lt {ρ ρ' v v' : ℝ} (hρ : 0 < ρ) (hlt : ρ < ρ')
    (he : (roll ρ v).2 = (roll ρ' v').2) : (roll ρ v).1 < (roll ρ' v').1 := by
  have key : ∀ {v v' : ℝ}, v' < 0 → (roll ρ v).2 = (roll ρ' v').2 →
      (roll ρ v).1 < (roll ρ' v').1 := by
    intro v v' hv' he
    simp only [roll] at he ⊢
    have hc' : 0 < cos (turning v') := by nlinarith [mul_cos_turning_neg hv'.ne]
    have hc : cos (turning v') < cos (turning v) := by nlinarith
    have hT : turning v < turning v' := lt_of_not_ge fun h =>
      (cos_le_cos_of_nonneg_of_le_pi (turning_mem_Icc v').1 (turning_mem_Icc v).2 h).not_gt hc
    have hv : v < v' := lt_of_not_ge fun h => (monotone_turning h).not_gt hT
    have hs : sin (turning v) ≤ sin (turning v') := by
      refine sin_le_sin_of_le_of_le_pi_div_two (by linarith [(turning_mem_Icc v).1, pi_pos]) ?_
        hT.le
      rw [← turning_zero]
      exact monotone_turning hv'.le
    nlinarith [mul_le_mul hlt.le hs (sin_turning_nonneg v) (hρ.trans hlt).le]
  rcases lt_trichotomy v' 0 with h | rfl | h
  · exact key h he
  · have hv : v = 0 := by
      by_contra h0
      simp only [roll, turning_zero, cos_pi_div_two, mul_zero] at he
      rcases mul_eq_zero.1 he with h' | h'
      · exact hρ.ne' h'
      · simpa [h'] using mul_cos_turning_neg h0
    subst hv
    simpa [roll, turning_zero] using hlt
  · simpa [roll_neg] using key (v := -v) (v' := -v') (by linarith) (by rw [roll_neg, roll_neg, he])

/-- The parameters at which a loop may leave its arch. -/
def window : Set ℝ :=
  Ioo (19 / 10) (11 / 5)

/-- The window is symmetrical. -/
theorem sub_mem_window {w : ℝ} (hw : w ∈ window) : 41 / 10 - w ∈ window := by
  constructor <;> simp only [window, mem_Ioo] at hw ⊢ <;> linarith

/-- The weight of the arriving arch. -/
def mixing (w : ℝ) : ℝ :=
  smoothTransition (20 * w - 81 / 2)

/-- Only the leaving arch counts up to `81 / 40`. -/
theorem mixing_of_le {w : ℝ} (hw : w ≤ 81 / 40) : mixing w = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Only the arriving arch counts from `83 / 40`. -/
theorem mixing_of_ge {w : ℝ} (hw : 83 / 40 ≤ w) : mixing w = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The weight is smooth. -/
theorem contDiff_mixing {n : ℕ∞} : ContDiff ℝ n mixing :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- A blend of two increasing functions, the first below the second, increases. -/
theorem exists_hasDerivAt_blend {A B : ℝ → ℝ} {w a b : ℝ} (hA : HasDerivAt A a w)
    (hB : HasDerivAt B b w) (ha : 0 < a) (hb : 0 < b) (hAB : A w ≤ B w) :
    ∃ c, 0 < c ∧ HasDerivAt (fun u => (1 - mixing u) * A u + mixing u * B u) c w := by
  have hl : HasDerivAt mixing (deriv mixing w) w :=
    ((contDiff_mixing (n := ⊤)).differentiable (by simp) w).hasDerivAt
  refine ⟨_, ?_, ((hl.const_sub 1).mul hA).add (hl.mul hB)⟩
  have h₀ : 0 ≤ deriv mixing w := Monotone.deriv_nonneg fun _ _ h =>
    smoothTransition.monotone (by linarith)
  have h₁ : 0 ≤ mixing w := smoothTransition.nonneg _
  have h₂ : mixing w ≤ 1 := smoothTransition.le_one _
  rcases h₁.lt_or_eq with h | h
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 h₂) ha.le, mul_nonneg h₀ (sub_nonneg.2 hAB)]
  · rw [← h]
    nlinarith [mul_nonneg h₀ (sub_nonneg.2 hAB)]

/-- The position along an edge of a loop that leaves its arch at the start of the edge. -/
def bandTime (w : ℝ) : ℝ :=
  (1 - mixing w) * (squash (w ^ 2 - 2) / 4) +
    mixing w * (1 - squash ((41 / 10 - w) ^ 2 - 2) / 4)

/-- The parameter on a roll of a loop that leaves its arch at a corner. -/
def rollTime (w : ℝ) : ℝ :=
  (1 - mixing w) * -√(6 - w ^ 2) + mixing w * √(6 - (41 / 10 - w) ^ 2)

/-- The edge blend is smooth. -/
theorem contDiff_bandTime {n : ℕ∞} : ContDiff ℝ n bandTime :=
  ((contDiff_const.sub contDiff_mixing).mul
    ((contDiff_squash.comp ((contDiff_id.pow 2).sub contDiff_const)).div_const 4)).add
  (contDiff_mixing.mul (contDiff_const.sub ((contDiff_squash.comp
    (((contDiff_const.sub contDiff_id).pow 2).sub contDiff_const)).div_const 4)))

/-- The root under the corner blend is positive. -/
theorem six_sub_sq_pos {w : ℝ} (hw : w ∈ window) : 0 < 6 - w ^ 2 := by
  have h₁ := hw.1
  have h₂ := hw.2
  nlinarith

/-- The corner blend is smooth. -/
theorem contDiffAt_rollTime {w : ℝ} (hw : w ∈ window) {n : ℕ∞} : ContDiffAt ℝ n rollTime w :=
  ((contDiffAt_const.sub contDiff_mixing.contDiffAt).mul
    (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (six_sub_sq_pos hw).ne').neg)).add
  (contDiff_mixing.contDiffAt.mul
    ((contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).pow 2)).sqrt
      (six_sub_sq_pos (sub_mem_window hw)).ne'))

/-- The edge blend increases between the middles of the chords. -/
theorem exists_hasDerivAt_bandTime {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (41 / 10)) :
    ∃ c, 0 < c ∧ HasDerivAt bandTime c w := by
  have hA := ((hasDerivAt_squash (w ^ 2 - 2)).comp w
    (((hasDerivAt_id w).pow 2).sub_const 2)).div_const 4
  have hB := (((hasDerivAt_squash ((41 / 10 - w) ^ 2 - 2)).comp w
    ((((hasDerivAt_id w).const_sub (41 / 10)).pow 2).sub_const 2)).div_const 4).const_sub 1
  have hw₁ := hw.1
  have hw₂ := hw.2
  have p₁ := squash_deriv_pos (w ^ 2 - 2)
  have p₂ := squash_deriv_pos ((41 / 10 - w) ^ 2 - 2)
  refine exists_hasDerivAt_blend hA hB ?_ ?_ ?_
  · simp only [id_eq, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one]
    nlinarith
  · simp only [id_eq, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
    nlinarith
  · linarith [(squash_mem_Ioo (w ^ 2 - 2)).2, (squash_mem_Ioo ((41 / 10 - w) ^ 2 - 2)).2]

/-- The corner blend increases. -/
theorem exists_hasDerivAt_rollTime {w : ℝ} (hw : w ∈ window) :
    ∃ c, 0 < c ∧ HasDerivAt rollTime c w := by
  have hA := ((((hasDerivAt_id w).pow 2).const_sub 6).sqrt (six_sub_sq_pos hw).ne').neg
  have hB := ((((hasDerivAt_id w).const_sub (41 / 10)).pow 2).const_sub 6).sqrt
    (six_sub_sq_pos (sub_mem_window hw)).ne'
  have hw₁ := hw.1
  have hw₂ := hw.2
  have s₁ := sqrt_pos.2 (six_sub_sq_pos hw)
  have s₂ := sqrt_pos.2 (six_sub_sq_pos (sub_mem_window hw))
  refine exists_hasDerivAt_blend hA hB ?_ ?_ ?_
  · simp only [id_eq, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one, ← neg_div]
    exact div_pos (by linarith) (mul_pos two_pos (by assumption))
  · simp only [id_eq, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
    exact div_pos (by linarith) (mul_pos two_pos (by assumption))
  · linarith

/-- The edge blend increases strictly. -/
theorem strictMonoOn_bandTime : StrictMonoOn bandTime window :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _) (contDiff_bandTime (n := ⊤)).continuous.continuousOn
    fun w hw => by
      replace hw : w ∈ window := interior_subset hw
      obtain ⟨c, hc, h⟩ := exists_hasDerivAt_bandTime
        (Ioo_subset_Ioo (by norm_num) (by norm_num) hw)
      rwa [h.deriv]

/-- The corner blend increases strictly. -/
theorem strictMonoOn_rollTime : StrictMonoOn rollTime window :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun w hw => (contDiffAt_rollTime (n := ⊤) hw).continuousAt.continuousWithinAt)
    fun w hw => by
      replace hw : w ∈ window := interior_subset hw
      obtain ⟨c, hc, h⟩ := exists_hasDerivAt_rollTime hw
      rwa [h.deriv]

/-- The edge blend near its start. -/
theorem bandTime_of_le {w : ℝ} (hw : w ≤ 81 / 40) : bandTime w = squash (w ^ 2 - 2) / 4 := by
  simp [bandTime, mixing_of_le hw]

/-- The edge blend near its end. -/
theorem bandTime_of_ge {w : ℝ} (hw : 83 / 40 ≤ w) :
    bandTime w = 1 - squash ((41 / 10 - w) ^ 2 - 2) / 4 := by
  simp [bandTime, mixing_of_ge hw]

/-- The corner blend near its start. -/
theorem rollTime_of_le {w : ℝ} (hw : w ≤ 81 / 40) : rollTime w = -√(6 - w ^ 2) := by
  simp [rollTime, mixing_of_le hw]

/-- The corner blend near its end. -/
theorem rollTime_of_ge {w : ℝ} (hw : 83 / 40 ≤ w) : rollTime w = √(6 - (41 / 10 - w) ^ 2) := by
  simp [rollTime, mixing_of_ge hw]

/-- An edge blend is a position on the edge. -/
theorem bandTime_mem_Ioo {w : ℝ} (hw : w ∈ window) : bandTime w ∈ Ioo (0 : ℝ) 1 := by
  have hw₁ := hw.1
  have hw₂ := hw.2
  have p₁ : 0 < squash (w ^ 2 - 2) := squash_zero ▸ strictMono_squash (by nlinarith)
  have p₂ : 0 < squash ((41 / 10 - w) ^ 2 - 2) := squash_zero ▸ strictMono_squash (by nlinarith)
  have q₁ := (squash_mem_Ioo (w ^ 2 - 2)).2
  have q₂ := (squash_mem_Ioo ((41 / 10 - w) ^ 2 - 2)).2
  have h₁ : 0 ≤ mixing w := smoothTransition.nonneg _
  have h₂ : mixing w ≤ 1 := smoothTransition.le_one _
  constructor <;> simp only [bandTime] <;> nlinarith

end LatticeConjectures.Skein
