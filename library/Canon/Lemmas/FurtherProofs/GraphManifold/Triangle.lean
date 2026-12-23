/-
Homeomorphisms of the line from hyperbolic triangles.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LinearLifts

/-!
# Rotations about the corners of a hyperbolic triangle

Three numbers with sum less than one are, in units of `π`, the angles of a hyperbolic triangle.
The rotations about its corners through twice the angles have the product one.  On the line they are
homeomorphisms whose translation numbers are the three numbers and whose product is the translation
by one.

## Main result

* `GraphManifold.exists_mul_mul_eq_translate`
-/

noncomputable section

open Complex CircleDeg1Lift ComplexConjugate Function
open Real (pi)

namespace FurtherProofs.GraphManifold

variable {s s₁ s₂ s₃ b : ℝ}

/-- The homeomorphism `f` of the line has the translation number `s` and is, for `s ≠ 0`, conjugate
to a translation. -/
def IsRotationAbout (f : CircleDeg1Liftˣ) (s : ℝ) : Prop :=
  translationNumber f = s ∧ (s ≠ 0 → ∃ h : CircleDeg1Liftˣ, f = h * translate (.ofAdd s) * h⁻¹)

theorem isRotationAbout_conj (h : CircleDeg1Liftˣ) (s : ℝ) :
    IsRotationAbout (h * translate (.ofAdd s) * h⁻¹) s :=
  ⟨by rw [Units.val_mul, Units.val_mul, translationNumber_conj_eq, translationNumber_translate],
    fun _ => ⟨h, rfl⟩⟩

/-- The conformal part of a rotation through the angle `2 π s`, with the antilinear part `b`. -/
def rotationPart (s b : ℝ) : ℂ :=
  ⟨Real.cos (pi * s), √(Real.sin (pi * s) ^ 2 + b ^ 2)⟩

theorem norm_rotationPart_sq (s b : ℝ) : ‖rotationPart s b‖ ^ 2 = 1 + b ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, rotationPart, Real.mul_self_sqrt (by positivity)]
  nlinarith [Real.sin_sq_add_cos_sq (pi * s)]

theorem le_rotationPart_im (s b : ℝ) : b ≤ (rotationPart s b).im :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (Real.sin (pi * s))])

/-- Rotations. -/
theorem exists_isRotationAbout (hs : 0 ≤ s) (hs' : s < 1) (hb : 0 < b) {β : ℂ} (hβ : ‖β‖ = b) :
    ∃ f : CircleDeg1Liftˣ, IsLift (rotationPart s b) β f ∧ (∀ x, x ≤ f x ∧ f x ≤ x + 1) ∧
      IsRotationAbout f s := by
  have him := le_rotationPart_im s b
  have hdet : ‖rotationPart s b‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
    rw [norm_rotationPart_sq, hβ]
    ring
  obtain ⟨f, hf, hfd⟩ := exists_isLift (hβ.trans_le him) (hb.trans_le him)
    (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith))
  refine ⟨f, hf, hfd, ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · obtain ⟨x, r, hr, h1⟩ := hf.exists_map_eq (hβ.trans (by
      simp [rotationPart, Real.sqrt_sq hb.le])) (hb.trans_le him)
    have h2 : x = f x := eq_of_mul_direction_eq one_pos hr (by
      simpa [rotationPart] using h1) (by
        rw [abs_lt]
        constructor <;> linarith [hfd x])
    refine ⟨?_, fun h => (h rfl).elim⟩
    simpa using translationNumber_of_eq_add_int (f := f) (x := x) (m := 0) (by simpa using h2.symm)
  · obtain ⟨h, rfl⟩ := hf.exists_eq_conj hdet hs hs' rfl (hb.trans_le him) fun x =>
      ⟨(hfd x).1, (hfd x).2.trans (by linarith)⟩
    exact isRotationAbout_conj h s

theorem norm_sq_sub_norm_sq (α β α' β' : ℂ) :
    ‖α * α' + β * conj β'‖ ^ 2 - ‖α * β' + β * conj α'‖ ^ 2 =
      (‖α‖ ^ 2 - ‖β‖ ^ 2) * (‖α'‖ ^ 2 - ‖β'‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

theorem translate_one_mul (h : CircleDeg1Liftˣ) :
    translate (.ofAdd 1) * h = h * translate (.ofAdd 1) :=
  Units.ext <| CircleDeg1Lift.ext fun x => ((h : CircleDeg1Lift).map_one_add x).symm

theorem mul_add_mul_pos {c d u v w : ℝ} (hcd : 0 < c + d) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu' : u ^ 2 = w - c ^ 2) (hv' : v ^ 2 = w - d ^ 2) : 0 < c * v + d * u := by
  wlog h : c ≤ d generalizing c d u v
  · rw [add_comm]
    exact this (by linarith) hv hu hv' hu' (not_le.1 h).le
  have hd : 0 < d := by linarith
  rcases le_or_gt 0 c with hc | hc
  · positivity
  · have h1 : -c * v < d * u := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [mul_pow, mul_pow, hu', hv']
      nlinarith [mul_pos hw (mul_pos hcd (by linarith : 0 < d - c))])
    linarith

/-- **The rotations about the corners of a triangle.** -/
theorem exists_mul_mul_eq_translate (h₁ : 0 ≤ s₁) (h₂ : 0 ≤ s₂) (h₃ : 0 ≤ s₃)
    (hs : s₁ + s₂ + s₃ < 1) : ∃ f₁ f₂ f₃ : CircleDeg1Liftˣ,
      f₁ * f₂ * f₃ = translate (.ofAdd 1) ∧ IsRotationAbout f₁ s₁ ∧ IsRotationAbout f₂ s₂ ∧
        IsRotationAbout f₃ s₃ := by
  have hpi := Real.pi_pos
  -- the distance of the first two corners
  obtain ⟨b, hb, hb3⟩ : ∃ b : ℝ, 0 < b ∧ (rotationPart s₁ b * rotationPart s₂ b).re - b ^ 2 =
      -Real.cos (pi * s₃) := by
    have hc : ContinuousOn (fun b => (rotationPart s₁ b * rotationPart s₂ b).re - b ^ 2)
        (Set.Icc 0 1) := by
      simp only [rotationPart, mul_re]
      fun_prop
    have h0 : -Real.cos (pi * s₃) < (rotationPart s₁ 0 * rotationPart s₂ 0).re - 0 ^ 2 := by
      have e1 : (rotationPart s₁ 0 * rotationPart s₂ 0).re - 0 ^ 2 =
          Real.cos (pi * (s₁ + s₂)) := by
        have e2 : ∀ s, 0 ≤ s → s < 1 → √(Real.sin (pi * s) ^ 2 + 0 ^ 2) = Real.sin (pi * s) :=
          fun s hs hs' => by
            rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        rw [mul_add, Real.cos_add, mul_re, rotationPart, rotationPart, e2 s₁ h₁ (by linarith),
          e2 s₂ h₂ (by linarith)]
        ring
      rw [e1, ← Real.cos_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    have h1 : (rotationPart s₁ 1 * rotationPart s₂ 1).re - 1 ^ 2 ≤ -Real.cos (pi * s₃) := by
      have e1 := le_rotationPart_im s₁ 1
      have e2 := le_rotationPart_im s₂ 1
      have e3 : Real.cos (pi * s₁) * Real.cos (pi * s₂) ≤ 1 := by
        nlinarith [Real.cos_sq_le_one (pi * s₁), Real.cos_sq_le_one (pi * s₂),
          sq_nonneg (Real.cos (pi * s₁) - Real.cos (pi * s₂))]
      rw [mul_re]
      change Real.cos (pi * s₁) * Real.cos (pi * s₂) - _ - 1 ^ 2 ≤ _
      nlinarith [Real.cos_le_one (pi * s₃)]
    obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc' zero_le_one hc ⟨h1, h0.le⟩
    exact ⟨b, hb.1.lt_of_ne fun e => h0.ne' (e ▸ hb'), hb'⟩
  obtain ⟨f₁, hf₁, hd₁, hr₁⟩ := exists_isRotationAbout h₁ (by linarith) hb (β := b)
    (by rw [norm_real, Real.norm_of_nonneg hb.le])
  obtain ⟨f₂, hf₂, hd₂, hr₂⟩ := exists_isRotationAbout h₂ (by linarith) hb (β := -b)
    (by rw [norm_neg, norm_real, Real.norm_of_nonneg hb.le])
  have hf := hf₁.mul hf₂
  have hd : ∀ x, x ≤ (f₁ * f₂ : CircleDeg1Liftˣ) x ∧ (f₁ * f₂ : CircleDeg1Liftˣ) x ≤ x + 2 :=
    fun x => by
      change x ≤ f₁ (f₂ x) ∧ f₁ (f₂ x) ≤ x + 2
      constructor <;> linarith [hd₁ (f₂ x), hd₂ x]
  have hdet := norm_sq_sub_norm_sq (rotationPart s₁ b) b (rotationPart s₂ b) (-b)
  set α := rotationPart s₁ b * rotationPart s₂ b + b * conj (-b : ℂ)
  set β := rotationPart s₁ b * -b + b * conj (rotationPart s₂ b)
  have hre : α.re = -Real.cos (pi * s₃) := by
    rw [← hb3]
    simp [α, sq]
    ring
  have hdet1 : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 := by
    rw [hdet, norm_rotationPart_sq, norm_rotationPart_sq, norm_neg, norm_real,
      Real.norm_of_nonneg hb.le]
    ring
  have him : 0 < α.im := by
    have e1 : α.im = Real.cos (pi * s₁) * (rotationPart s₂ b).im +
        Real.cos (pi * s₂) * (rotationPart s₁ b).im := by
      simp [α, rotationPart]
      ring
    have e2 : ∀ s, 0 < (rotationPart s b).im ∧
        (rotationPart s b).im ^ 2 = 1 + b ^ 2 - Real.cos (pi * s) ^ 2 := fun s =>
      ⟨hb.trans_le (le_rotationPart_im s b), by
        rw [rotationPart, Real.sq_sqrt (by positivity), Real.sin_sq]
        ring⟩
    have e3 : -Real.cos (pi * s₂) < Real.cos (pi * s₁) := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    rw [e1]
    exact mul_add_mul_pos (by linarith) (e2 s₁).1 (e2 s₂).1 (by positivity) (e2 s₁).2 (e2 s₂).2
  rcases h₃.eq_or_lt with rfl | h₃
  · have hre' : α.re = -1 := by simpa using hre
    have hβ : ‖β‖ = α.im := by
      rw [← normSq_eq_norm_sq α, normSq_apply, hre'] at hdet1
      exact (pow_left_inj₀ (norm_nonneg _) him.le two_ne_zero).1 (by linarith)
    obtain ⟨x, r, hr, h1⟩ := hf.exists_map_eq hβ him
    have h2 : x + 1 = (f₁ * f₂ : CircleDeg1Liftˣ) x := eq_of_mul_direction_eq one_pos hr (by
      rw [← h1, hre', direction_add, direction_one]
      push_cast
      ring) (by
        rw [abs_lt]
        constructor <;> linarith [hd x])
    refine ⟨f₁, f₂, (f₁ * f₂)⁻¹ * translate (.ofAdd 1), mul_inv_cancel_left _ _, hr₁, hr₂, ?_,
      fun h => (h rfl).elim⟩
    have h3 : ((f₁ * f₂)⁻¹ * translate (.ofAdd 1) : CircleDeg1Liftˣ) x = x := by
      change (f₁ * f₂)⁻¹ (1 + x) = x
      rw [add_comm, h2, units_inv_apply_apply]
    have h4 := translationNumber_of_eq_add_int _ (m := 0) (h3.trans (by simp))
    rwa [Int.cast_zero] at h4
  · obtain ⟨h, hh⟩ := hf.exists_eq_conj hdet1 (s := 1 - s₃) (by linarith) (by linarith) (by
      rw [hre, mul_sub, mul_one, Real.cos_pi_sub]) him hd
    refine ⟨f₁, f₂, h * translate (.ofAdd s₃) * h⁻¹, ?_, hr₁, hr₂, isRotationAbout_conj h s₃⟩
    have h4 : translate (.ofAdd (1 - s₃)) * translate (.ofAdd s₃) = translate (.ofAdd 1) := by
      rw [← map_mul, ← ofAdd_add, sub_add_cancel]
    simp only [hh, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (translate _), h4, translate_one_mul, mul_inv_cancel_left]

end FurtherProofs.GraphManifold
