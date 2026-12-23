/-
A small round circle of the 3-sphere and the standard unknot.
-/
import Canon.Knot.SphereUnknot
import Canon.Lemmas.FloerLinks.Greene.Recognition.RoundCircle
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.CliffordCurves

/-!
# A small round circle of the 3-sphere

The proofs use the circle in which the sphere of `ℝ⁴` meets the plane `y₃ = 0`, `12 y₁ + 5 y₂ = 5`,
as a parametrised knot, `FloerLinks.Greene.roundCircle`.  It is an unknot: a family of Möbius
transformations of the sphere followed by a family of rotations carries the official unknot
`Knot.sphereUnknot`, the great circle `y₂ = y₃ = 0`, to it.

## Main results

* `Published2.Links.ThreeSphere.ambientIsotopic_shiftHomeomorph_image` and
  `Published2.Links.ThreeSphere.ambientIsotopic_turnHomeomorph_image`: the two families.
* `Published2.Links.ThreeSphere.ambientIsotopic_sphereUnknot_roundCircle`: the isotopy.
-/

noncomputable section

open Metric Knot

namespace Published2.Links.ThreeSphere

/-- The sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The denominator of the Möbius transformations below is positive. -/
theorem one_add_mul_pos {a : ℝ} (ha : |a| < 1) (x : S3) : 0 < 1 + a * x.1 2 := by
  have h1 : x.1 2 ^ 2 ≤ 1 := by
    have := sum_sq_apply_sphere x
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
  have h2 := (sq_lt_one_iff_abs_lt_one a).2 ha
  nlinarith [sq_nonneg (a + x.1 2)]

/-- The factor of the Möbius transformations below. -/
theorem sq_sqrt_one_sub {a : ℝ} (ha : |a| < 1) : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 :=
  Real.sq_sqrt (by linarith [(sq_lt_one_iff_abs_lt_one a).2 ha])

/-- The Möbius transformation of the sphere that moves the level `x₂ = 0` to `x₂ = a`. -/
def shift (a : ℝ) (ha : |a| < 1) (x : S3) : S3 :=
  sphereMk (√(1 - a ^ 2) * x.1 0 / (1 + a * x.1 2)) (√(1 - a ^ 2) * x.1 1 / (1 + a * x.1 2))
    ((x.1 2 + a) / (1 + a * x.1 2)) (√(1 - a ^ 2) * x.1 3 / (1 + a * x.1 2)) (by
      have h := (one_add_mul_pos ha x).ne'
      field_simp
      linear_combination (x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 3 ^ 2) * sq_sqrt_one_sub ha +
        (1 - a ^ 2) * sum_sq_apply_sphere x)

/-- The opposite Möbius transformation is the inverse. -/
theorem shift_neg_shift {a : ℝ} (ha : |a| < 1) (ha' : |-a| < 1) (x : S3) :
    shift (-a) ha' (shift a ha x) = x := by
  have h := (one_add_mul_pos ha x).ne'
  have hr := sq_sqrt_one_sub ha
  have hr0 : 1 - a ^ 2 ≠ 0 := by linarith [(sq_lt_one_iff_abs_lt_one a).2 ha]
  have hD : 1 + -a * ((x.1 2 + a) / (1 + a * x.1 2)) = (1 - a ^ 2) / (1 + a * x.1 2) := by
    field_simp
    ring
  have hN : (x.1 2 + a) / (1 + a * x.1 2) + -a = x.1 2 * (1 - a ^ 2) / (1 + a * x.1 2) := by
    rw [div_add' _ _ _ h]
    congr 1
    ring
  apply sphere_ext_apply <;> simp only [shift, sphereMk_apply_zero, sphereMk_apply_one,
    sphereMk_apply_two, sphereMk_apply_three, neg_sq, hD, hN]
  · field_simp
    linear_combination x.1 0 * hr
  · field_simp
    linear_combination x.1 1 * hr
  · rw [div_div_div_cancel_right₀ h, mul_div_cancel_right₀ _ hr0]
  · field_simp
    linear_combination x.1 3 * hr

/-- The Möbius transformations depend continuously on the number and on the point. -/
theorem continuous_shift {T : Type*} [TopologicalSpace T] {a : T → ℝ} (hc : Continuous a)
    (ha : ∀ t, |a t| < 1) {f : T → S3} (hf : Continuous f) :
    Continuous fun t => shift (a t) (ha t) (f t) := by
  have hx : ∀ i : Fin 4, Continuous fun t => (f t).1 i := fun i =>
    (continuous_apply_sphere i).comp hf
  have hD : Continuous fun t => 1 + a t * (f t).1 2 := continuous_const.add (hc.mul (hx 2))
  have h0 : ∀ t, 1 + a t * (f t).1 2 ≠ 0 := fun t => (one_add_mul_pos (ha t) (f t)).ne'
  have hr : Continuous fun t => √(1 - a t ^ 2) := (continuous_const.sub (hc.pow 2)).sqrt
  exact continuous_sphereMk ((hr.mul (hx 0)).div hD h0) ((hr.mul (hx 1)).div hD h0)
    (((hx 2).add hc).div hD h0) ((hr.mul (hx 3)).div hD h0) _

/-- The Möbius transformation as a homeomorphism. -/
def shiftHomeomorph (a : ℝ) (ha : |a| < 1) : S3 ≃ₜ S3 where
  toFun := shift a ha
  invFun := shift (-a) ((abs_neg a).trans_lt ha)
  left_inv x := shift_neg_shift ha _ x
  right_inv x := by
    have h := shift_neg_shift ((abs_neg a).trans_lt ha) (by rwa [neg_neg]) x
    simpa only [neg_neg] using h
  continuous_toFun := continuous_shift continuous_const _ continuous_id
  continuous_invFun := continuous_shift continuous_const _ continuous_id

/-- Every subset of the sphere is ambient isotopic to its images under the Möbius
transformations. -/
theorem ambientIsotopic_shiftHomeomorph_image {a : ℝ} (ha : |a| < 1) (K : Set S3) :
    AmbientIsotopic K (shiftHomeomorph a ha '' K) := by
  have h : ∀ t : unitInterval, |t * a| < 1 := fun t => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg a) t.2.2).trans_lt ha
  have key := AmbientIsotopic.of_family (fun t => shiftHomeomorph (t * a) (h t))
    (continuous_shift (by fun_prop) (fun p : unitInterval × S3 => h p.1) continuous_snd)
    (Homeomorph.ext fun x => by
      apply sphere_ext_apply <;> simp [shiftHomeomorph, shift]) K
  simpa only [Set.Icc.coe_one, one_mul] using key

/-- The rotation of the sphere by the angle `θ` in the plane of `x₁` and `x₂`. -/
def turn (θ : ℝ) (x : S3) : S3 :=
  sphereMk (x.1 0) (Real.cos θ * x.1 1 + Real.sin θ * x.1 2)
    (Real.cos θ * x.1 2 - Real.sin θ * x.1 1) (x.1 3) (by
      linear_combination sum_sq_apply_sphere x +
        (x.1 1 ^ 2 + x.1 2 ^ 2) * Real.sin_sq_add_cos_sq θ)

/-- The opposite rotation is the inverse. -/
theorem turn_neg_turn (θ : ℝ) (x : S3) : turn (-θ) (turn θ x) = x := by
  apply sphere_ext_apply <;> simp only [turn, sphereMk_apply_zero, sphereMk_apply_one,
    sphereMk_apply_two, sphereMk_apply_three, Real.cos_neg, Real.sin_neg]
  · linear_combination x.1 1 * Real.sin_sq_add_cos_sq θ
  · linear_combination x.1 2 * Real.sin_sq_add_cos_sq θ

/-- The rotations depend continuously on the angle and on the point. -/
theorem continuous_turn {T : Type*} [TopologicalSpace T] {θ : T → ℝ} (hθ : Continuous θ)
    {f : T → S3} (hf : Continuous f) : Continuous fun t => turn (θ t) (f t) := by
  have hx : ∀ i : Fin 4, Continuous fun t => (f t).1 i := fun i =>
    (continuous_apply_sphere i).comp hf
  exact continuous_sphereMk (hx 0)
    (((Real.continuous_cos.comp hθ).mul (hx 1)).add ((Real.continuous_sin.comp hθ).mul (hx 2)))
    (((Real.continuous_cos.comp hθ).mul (hx 2)).sub ((Real.continuous_sin.comp hθ).mul (hx 1)))
    (hx 3) _

/-- The rotation as a homeomorphism. -/
def turnHomeomorph (θ : ℝ) : S3 ≃ₜ S3 where
  toFun := turn θ
  invFun := turn (-θ)
  left_inv := turn_neg_turn θ
  right_inv x := by simpa only [neg_neg] using turn_neg_turn (-θ) x
  continuous_toFun := continuous_turn continuous_const continuous_id
  continuous_invFun := continuous_turn continuous_const continuous_id

/-- Every subset of the sphere is ambient isotopic to its images under the rotations. -/
theorem ambientIsotopic_turnHomeomorph_image (θ : ℝ) (K : Set S3) :
    AmbientIsotopic K (turnHomeomorph θ '' K) := by
  have key := AmbientIsotopic.of_family (fun t : unitInterval => turnHomeomorph (t * θ))
    (continuous_turn (by fun_prop) continuous_snd)
    (Homeomorph.ext fun x => by apply sphere_ext_apply <;> simp [turnHomeomorph, turn]) K
  simpa only [Set.Icc.coe_one, one_mul] using key

open FloerLinks.Greene

/-- **The round circle is an unknot.**  The standard unknot of the 3-sphere is ambient isotopic to
the circle `roundCircle` of the proofs. -/
theorem ambientIsotopic_sphereUnknot_roundCircle :
    AmbientIsotopic sphereUnknot roundCircle.carrier := by
  have ha : |(5 / 13 : ℝ)| < 1 := by rw [abs_of_pos] <;> norm_num
  have h := (ambientIsotopic_shiftHomeomorph_image ha sphereUnknot).trans
    (ambientIsotopic_turnHomeomorph_image (Real.arccos (5 / 13)) _)
  convert h using 1
  ext y
  have hc : Real.cos (Real.arccos (5 / 13)) = 5 / 13 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (5 / 13)) = 12 / 13 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (5 / 13) ^ 2 = (12 / 13) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [mem_carrier_roundCircle_iff, (turnHomeomorph _).image_eq_preimage_symm,
    (shiftHomeomorph _ ha).image_eq_preimage_symm]
  set z := turn (-Real.arccos (5 / 13)) y with hz
  have hD := (one_add_mul_pos ((abs_neg _).trans_lt ha) z).ne'
  have hr : √(1 - (-(5 / 13)) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  change _ ↔ (z.1 2 + -(5 / 13)) / (1 + -(5 / 13) * z.1 2) = 0 ∧
    √(1 - (-(5 / 13)) ^ 2) * y.1 3 / (1 + -(5 / 13) * z.1 2) = 0
  rw [div_eq_zero_iff, or_iff_left hD, div_eq_zero_iff, or_iff_left hD, mul_eq_zero,
    or_iff_right hr, roundCoord, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective,
    Prod.mk_eq_zero, hz, turn, sphereMk_apply_two, Real.cos_neg, Real.sin_neg, hc, hs]
  refine and_congr_left fun _ => ?_
  constructor <;> intro h <;> linarith

end Published2.Links.ThreeSphere
