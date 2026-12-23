/-
The closed Milnor fibres of the trefoil are tori with one boundary circle.
-/
import Canon.Lemmas.Knot.MilnorFibration
import Canon.Lemmas.Knot.WeightedRay
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.HexagonTorus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The topological type of the Milnor fibre of the trefoil

In the scaled complex coordinates `Z₁ = √2 z₁`, `Z₂ = √2 z₂` of the three-sphere, the closed
Milnor fibre over `θ` of the polynomial `Z₁³ - Z₂²` (`Knot.Milnor.closedFibre 3 2 θ`) is the set
where `Z₁³ - Z₂²` is a non-negative multiple of `θ`; it contains the trefoil `Z₁³ = Z₂²`.  This
file proves that it is a torus with one boundary circle: a connected orientable surface of genus
one with one boundary circle and no puncture.

The proof is an explicit parametrisation.  The cone `X³ - Y² ≥ 0` of `ℂ²` is invariant under the
weighted dilations `(X, Y) ↦ (λ² X, λ³ Y)`, and each of its weighted rays meets the sphere in one
point of the closed fibre over `1`.  The Joukowski map
`(u, σ) ↦ (X, Y) = (-u² (1 - σ u⁻⁶)^(2/3), -i (u³ + σ u⁻³))`, for `u` on the unit circle and
`0 ≤ σ ≤ 1`, satisfies `X³ - Y² = 4 σ` and meets every weighted ray of the cone; it meets a ray
twice only on the outer circle `σ = 1`, where the circle is folded like the boundary of a
hexagon whose opposite sides are glued by translations.  So the closed fibre is the annulus
`S¹ × [0, 1]` with its outer circle folded in this way, which is a torus with an open disc
removed; the inner circle `σ = 0` is the trefoil.

* `Knot.Milnor.jouk`: the Joukowski map; `Knot.Milnor.jouk_cone`, `Knot.Milnor.continuous_jouk`;
* `Knot.Milnor.jouk_exp_arc`: the outer circle in polar form;
* `Knot.Milnor.jouk_eq_iff`: the fibres of the Joukowski map;
* `Knot.Milnor.eq_one_of_jouk_eq_dilate`: it meets each weighted ray with one factor only;
* `Knot.Milnor.exists_jouk_of_cone`: it meets every weighted ray of the cone;
* `Knot.Milnor.annulusMap`, with its continuity, surjectivity and fibres;
* `Knot.Milnor.isOfType_closedFibre`: every closed Milnor fibre of `Z₁³ - Z₂²` has type
  `(1, 1, 0)`.
-/

open Complex

noncomputable section

namespace Knot.Milnor

open Surface Knot.OpenBook

/-! ### The principal `2/3`-power -/

/-- The principal `2/3`-power of a complex number. -/
def pow23 (z : ℂ) : ℂ := z ^ ((2 : ℂ) / 3)

/-- The cube of the `2/3`-power is the square. -/
theorem pow23_pow_three (z : ℂ) : pow23 z ^ 3 = z ^ 2 := by
  rw [pow23, ← cpow_mul_ofNat, div_mul_cancel₀ _ (three_ne_zero : (3 : ℂ) ≠ 0), cpow_two]

/-- The `2/3`-power vanishes only at zero. -/
theorem pow23_eq_zero_iff {z : ℂ} : pow23 z = 0 ↔ z = 0 := by
  rw [pow23, cpow_eq_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, by norm_num⟩⟩

/-- The `2/3`-power is continuous at the points of the closed right half-plane. -/
theorem continuousAt_pow23 {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt pow23 z :=
  continuousAt_cpow_const_of_re_pos (Or.inl hz) (by norm_num)

/-- The `2/3`-power in polar coordinates. -/
theorem pow23_polar {r : ℝ} (hr : 0 ≤ r) {β : ℝ} (h1 : -Real.pi < β) (h2 : β ≤ Real.pi) :
    pow23 (r * exp (β * I)) = ((r ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * exp ((2 * β / 3 : ℝ) * I) := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [Real.zero_rpow (by norm_num), pow23]
    simp
  · have hne : (r : ℂ) * exp (β * I) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)
    have hlog : log ((r : ℂ) * exp (β * I)) = Real.log r + β * I := by
      rw [log_ofReal_mul hr (exp_ne_zero _), log_exp (by simpa using h1) (by simpa using h2)]
    rw [pow23, cpow_def_of_ne_zero hne, hlog, Real.rpow_def_of_pos hr, add_mul, exp_add,
      ofReal_exp]
    congr 2
    · push_cast
      ring
    · push_cast
      ring

/-! ### The Joukowski parametrisation -/

/-- The Joukowski parametrisation of a cross-section of the cone `X³ - Y² ≥ 0` of `ℂ²`: for `u`
on the unit circle and `σ` in `[0, 1]`, the point `X = -u² (1 - σ u⁻⁶)^(2/3)`,
`Y = -i (u³ + σ u⁻³)`.  It satisfies `X³ - Y² = 4 σ`. -/
def jouk (u : Circle) (σ : ℝ) : ℂ × ℂ :=
  (-((u : ℂ) ^ 2 * pow23 (1 - σ * ((u : ℂ)⁻¹) ^ 6)),
    -(I * ((u : ℂ) ^ 3 + σ * ((u : ℂ)⁻¹) ^ 3)))

/-- The first coordinate of the Joukowski parametrisation. -/
theorem jouk_fst (u : Circle) (σ : ℝ) :
    (jouk u σ).1 = -((u : ℂ) ^ 2 * pow23 (1 - σ * ((u : ℂ)⁻¹) ^ 6)) := rfl

/-- The second coordinate of the Joukowski parametrisation. -/
theorem jouk_snd (u : Circle) (σ : ℝ) :
    (jouk u σ).2 = -(I * ((u : ℂ) ^ 3 + σ * ((u : ℂ)⁻¹) ^ 3)) := rfl

/-- The cube of the first coordinate of the Joukowski parametrisation. -/
theorem jouk_fst_pow_three (u : Circle) (σ : ℝ) :
    (jouk u σ).1 ^ 3 = -(((u : ℂ) ^ 3 - σ * ((u : ℂ)⁻¹) ^ 3) ^ 2) := by
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  rw [jouk_fst, neg_pow, mul_pow, pow23_pow_three]
  field_simp

/-- The square of the second coordinate of the Joukowski parametrisation. -/
theorem jouk_snd_sq (u : Circle) (σ : ℝ) :
    (jouk u σ).2 ^ 2 = -(((u : ℂ) ^ 3 + σ * ((u : ℂ)⁻¹) ^ 3) ^ 2) := by
  rw [jouk_snd, neg_sq, mul_pow, I_sq]
  ring

/-- The Joukowski parametrisation takes its values in the cone: `X³ - Y² = 4 σ`. -/
theorem jouk_cone (u : Circle) (σ : ℝ) : (jouk u σ).1 ^ 3 - (jouk u σ).2 ^ 2 = 4 * σ := by
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  rw [jouk_fst_pow_three, jouk_snd_sq]
  field_simp
  ring

/-- The Joukowski parametrisation does not pass through the origin. -/
theorem jouk_ne_zero (u : Circle) (σ : ℝ) : jouk u σ ≠ 0 := by
  intro h
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have h1 : (jouk u σ).1 = 0 := by rw [h]; rfl
  have h2 : (jouk u σ).2 = 0 := by rw [h]; rfl
  rw [jouk_fst, neg_eq_zero, mul_eq_zero, pow23_eq_zero_iff] at h1
  rw [jouk_snd, neg_eq_zero, mul_eq_zero] at h2
  have h3 : (1 : ℂ) - σ * ((u : ℂ)⁻¹) ^ 6 = 0 := h1.resolve_left (pow_ne_zero 2 hu)
  have h4 : (u : ℂ) ^ 3 + σ * ((u : ℂ)⁻¹) ^ 3 = 0 := h2.resolve_left I_ne_zero
  have h5 : (u : ℂ) ^ 6 = σ := by
    field_simp at h3
    linear_combination h3
  have h6 : (u : ℂ) ^ 6 = -σ := by
    field_simp at h4
    linear_combination h4
  have h7 : (u : ℂ) ^ 6 = 0 := by linear_combination (h5 + h6) / 2
  exact pow_ne_zero 6 hu h7

/-- The Joukowski parametrisation is continuous on the closed annulus. -/
theorem continuous_jouk : Continuous fun a : Circle × unitInterval => jouk a.1 a.2 := by
  have hc : Continuous fun a : Circle × unitInterval => ((a.1 : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun a : Circle × unitInterval => ((a.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have hinv : Continuous fun a : Circle × unitInterval => ((a.1 : Circle) : ℂ)⁻¹ :=
    hc.inv₀ fun a => Circle.coe_ne_zero a.1
  have hq : Continuous fun a : Circle × unitInterval =>
      (1 : ℂ) - (a.2 : ℝ) * (((a.1 : Circle) : ℂ)⁻¹) ^ 6 :=
    continuous_const.sub (hs.mul (hinv.pow 6))
  have hg : Continuous fun a : Circle × unitInterval =>
      pow23 ((1 : ℂ) - (a.2 : ℝ) * (((a.1 : Circle) : ℂ)⁻¹) ^ 6) := by
    rw [continuous_iff_continuousAt]
    intro a
    refine ContinuousAt.comp (continuousAt_pow23 ?_) hq.continuousAt
    have h1 : ‖((a.2 : ℝ) : ℂ) * (((a.1 : Circle) : ℂ)⁻¹) ^ 6‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow, mul_one, norm_real,
        Real.norm_of_nonneg a.2.2.1]
      exact a.2.2.2
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).2
    rw [sub_re, one_re]
    linarith
  exact ((hc.pow 2).mul hg).neg.prodMk
    (continuous_const.mul ((hc.pow 3).add (hs.mul (hinv.pow 3)))).neg

/-! ### The fold of the outer circle -/

/-- The Joukowski parametrisation at the point of the unit circle of angle `α`. -/
theorem jouk_exp (α σ : ℝ) : jouk (Circle.exp α) σ =
    (-(exp ((2 * α : ℝ) * I) * pow23 (1 - σ * exp ((-(6 * α) : ℝ) * I))),
      -(I * (exp ((3 * α : ℝ) * I) + σ * exp ((-(3 * α) : ℝ) * I)))) := by
  have h2 : ((Circle.exp α : Circle) : ℂ) ^ 2 = exp ((2 * α : ℝ) * I) := by
    rw [Circle.coe_exp, ← exp_nat_mul]
    push_cast
    ring_nf
  have h3 : ((Circle.exp α : Circle) : ℂ) ^ 3 = exp ((3 * α : ℝ) * I) := by
    rw [Circle.coe_exp, ← exp_nat_mul]
    push_cast
    ring_nf
  have hi3 : (((Circle.exp α : Circle) : ℂ)⁻¹) ^ 3 = exp ((-(3 * α) : ℝ) * I) := by
    rw [Circle.coe_exp, ← exp_neg, ← exp_nat_mul]
    push_cast
    ring_nf
  have hi6 : (((Circle.exp α : Circle) : ℂ)⁻¹) ^ 6 = exp ((-(6 * α) : ℝ) * I) := by
    rw [Circle.coe_exp, ← exp_neg, ← exp_nat_mul]
    push_cast
    ring_nf
  rw [jouk, h2, h3, hi3, hi6]

/-- On the unit circle, `1 - e^{-6it} = 2 sin(3t) e^{i(π/2 - 3t)}`. -/
theorem one_sub_exp_eq (t : ℝ) : (1 : ℂ) - exp ((-(6 * t) : ℝ) * I) =
    ((2 * Real.sin (3 * t) : ℝ) : ℂ) * exp ((Real.pi / 2 - 3 * t : ℝ) * I) := by
  apply Complex.ext
  · rw [sub_re, one_re, exp_ofReal_mul_I_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_two_sub, show 6 * t = 2 * (3 * t) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (3 * t)]
  · rw [sub_im, one_im, exp_ofReal_mul_I_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg,
      Real.sin_pi_div_two_sub, show 6 * t = 2 * (3 * t) by ring, Real.sin_two_mul]
    ring

/-- **The outer circle in polar form.**  At the point of angle `k π/3 + t` of the unit circle,
`0 ≤ t ≤ π/3`, and for `σ = 1`, the Joukowski parametrisation has first coordinate
`-(2 sin 3t)^(2/3) e^{i(2k+1)π/3}`, on one of three rays, and second coordinate
`-2i cos(kπ + 3t)`, on the imaginary axis. -/
theorem jouk_exp_arc (k : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi / 3) :
    jouk (Circle.exp (k * (Real.pi / 3) + t)) 1 =
      (-((((2 * Real.sin (3 * t)) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) *
          exp (((2 * k + 1) * (Real.pi / 3) : ℝ) * I)),
        -(I * ((2 * Real.cos (k * Real.pi + 3 * t) : ℝ) : ℂ))) := by
  have hpi := Real.pi_pos
  have hper : ∀ x : ℝ, exp ((-(6 * (k * (Real.pi / 3) + x)) : ℝ) * I) =
      exp ((-(6 * x) : ℝ) * I) := by
    intro x
    have h : ((-(6 * (k * (Real.pi / 3) + x)) : ℝ) : ℂ) * I =
        ((-(6 * x) : ℝ) : ℂ) * I + (-k : ℤ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hs : 0 ≤ 2 * Real.sin (3 * t) :=
    mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [jouk_exp, ofReal_one, one_mul, one_mul, hper, one_sub_exp_eq,
    pow23_polar hs (by linarith) (by linarith)]
  refine Prod.ext ?_ ?_
  · change -(exp _ * (_ * exp _)) = -(_ * exp _)
    rw [mul_left_comm, ← exp_add]
    congr 3
    push_cast
    ring
  · change -(I * (exp _ + exp _)) = -(I * _)
    congr 2
    apply Complex.ext
    · rw [add_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg, ofReal_re]
      rw [show 3 * ((k : ℝ) * (Real.pi / 3) + t) = k * Real.pi + 3 * t by ring]
      ring
    · rw [add_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg, ofReal_im]
      ring

/-- **Folded points have the same image.**  Two points of the outer circle that are identified by
the hexagonal folding have the same image under the Joukowski parametrisation. -/
theorem jouk_eq_of_hexFold {u v : Circle} (h : HexFold u v) : jouk u 1 = jouk v 1 := by
  obtain ⟨k, t, ⟨h0, h1⟩, rfl, rfl⟩ := h
  have hv : ((k : ℝ) + 4) * (Real.pi / 3) - t =
      ((k + 3 : ℤ) : ℝ) * (Real.pi / 3) + (Real.pi / 3 - t) := by
    push_cast
    ring
  rw [hv, jouk_exp_arc k h0 h1, jouk_exp_arc (k + 3) (by linarith) (by linarith)]
  have e1 : Real.sin (3 * (Real.pi / 3 - t)) = Real.sin (3 * t) := by
    rw [show 3 * (Real.pi / 3 - t) = Real.pi - 3 * t by ring, Real.sin_pi_sub]
  have e2 : exp (((2 * ((k + 3 : ℤ) : ℝ) + 1) * (Real.pi / 3) : ℝ) * I) =
      exp (((2 * (k : ℝ) + 1) * (Real.pi / 3) : ℝ) * I) := by
    have h : (((2 * ((k + 3 : ℤ) : ℝ) + 1) * (Real.pi / 3) : ℝ) : ℂ) * I =
        (((2 * (k : ℝ) + 1) * (Real.pi / 3) : ℝ) : ℂ) * I + (1 : ℤ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have e3 : Real.cos (((k + 3 : ℤ) : ℝ) * Real.pi + 3 * (Real.pi / 3 - t)) =
      Real.cos ((k : ℝ) * Real.pi + 3 * t) := by
    have h : ((k + 3 : ℤ) : ℝ) * Real.pi + 3 * (Real.pi / 3 - t) =
        ((k : ℝ) * Real.pi - 3 * t) + (2 : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h, Real.cos_add_int_mul_two_pi, Real.cos_sub, Real.cos_add, Real.sin_int_mul_pi]
    ring
  rw [e1, e2, e3]

/-- Every point of the unit circle lies on one of the six arcs of angles `k π/3 + t`,
`0 ≤ t ≤ π/3`. -/
theorem exists_arc (u : Circle) : ∃ k : ℤ, ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi / 3 ∧
    u = Circle.exp (k * (Real.pi / 3) + t) := by
  have hpi : 0 < Real.pi / 3 := by positivity
  refine ⟨⌊arg (u : ℂ) / (Real.pi / 3)⌋, arg (u : ℂ) - ⌊arg (u : ℂ) / (Real.pi / 3)⌋ *
    (Real.pi / 3), ?_, ?_, ?_⟩
  · have h := Int.floor_le (arg (u : ℂ) / (Real.pi / 3))
    rw [le_div_iff₀ hpi] at h
    linarith
  · have h := Int.lt_floor_add_one (arg (u : ℂ) / (Real.pi / 3))
    rw [div_lt_iff₀ hpi] at h
    linarith
  · rw [add_sub_cancel, Circle.exp_arg]

/-- **The vertices of the hexagon.**  Two sixth roots of unity with the same cube are equal or
identified by the hexagonal folding. -/
theorem eq_or_hexFold_of_pow_six {u v : Circle} (h3 : u ^ 3 = v ^ 3) (h6 : u ^ 6 = 1) :
    u = v ∨ HexFold u v := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ : ∃ n : ℤ, arg (u : ℂ) = n * (Real.pi / 3) := by
    have h : Circle.exp (6 * arg (u : ℂ)) = 1 := by
      rw [show (6 : ℝ) * arg (u : ℂ) = ((6 : ℕ) : ℝ) * arg (u : ℂ) by norm_num,
        Circle.exp_natCast_mul, Circle.exp_arg, h6]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    exact ⟨n, by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, arg (v : ℂ) = arg (u : ℂ) + m * (2 * Real.pi / 3) := by
    have h : Circle.exp (3 * arg (v : ℂ)) = Circle.exp (3 * arg (u : ℂ)) := by
      rw [show (3 : ℝ) * arg (v : ℂ) = ((3 : ℕ) : ℝ) * arg (v : ℂ) by norm_num,
        show (3 : ℝ) * arg (u : ℂ) = ((3 : ℕ) : ℝ) * arg (u : ℂ) by norm_num,
        Circle.exp_natCast_mul, Circle.exp_natCast_mul, Circle.exp_arg, Circle.exp_arg, h3]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, by linarith⟩
  have hu : u = Circle.exp (n * (Real.pi / 3)) := by rw [← hn, Circle.exp_arg]
  have hv : v = Circle.exp (n * (Real.pi / 3) + m * (2 * Real.pi / 3)) := by
    rw [← hn, ← hm, Circle.exp_arg]
  have hdiv : m = 3 * (m / 3) + m % 3 := by omega
  have hcast : (m : ℝ) = 3 * ((m / 3 : ℤ) : ℝ) + ((m % 3 : ℤ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hdiv
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h | h | h
  · left
    rw [hu, hv, Circle.exp_eq_exp]
    refine ⟨-(m / 3), ?_⟩
    rw [hcast, h]
    push_cast
    ring
  · right
    refine ⟨n - 1, Real.pi / 3, ⟨by positivity, le_rfl⟩, ?_, ?_⟩
    · rw [hu]
      congr 1
      push_cast
      ring
    · rw [hv, Circle.exp_eq_exp]
      refine ⟨m / 3, ?_⟩
      rw [hcast, h]
      push_cast
      ring
  · right
    refine ⟨n, 0, ⟨le_rfl, by positivity⟩, ?_, ?_⟩
    · rw [hu, add_zero]
    · rw [hv, Circle.exp_eq_exp]
      refine ⟨m / 3, ?_⟩
      rw [hcast, h]
      push_cast
      ring

/-! ### The fibres of the Joukowski parametrisation -/

/-- Undoing a weighted dilation. -/
theorem dilate_inv_dilate {μ : ℝ} (hμ : μ ≠ 0) (p : ℂ × ℂ) : dilate μ⁻¹ (dilate μ p) = p := by
  have h : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  refine Prod.ext ?_ ?_
  · change ((μ⁻¹ : ℝ) : ℂ) ^ 2 * ((μ : ℂ) ^ 2 * p.1) = p.1
    push_cast
    field_simp
  · change ((μ⁻¹ : ℝ) : ℂ) ^ 3 * ((μ : ℂ) ^ 3 * p.2) = p.2
    push_cast
    field_simp

/-- **The quadratic relation.**  If a point of the Joukowski cross-section is a weighted multiple,
with factor `μ`, of another one, then `σ = μ⁶ σ'`, and the cubes `V = u³`, `W = μ³ u'³` satisfy
`(V - W) (V W - σ) = 0`: they are roots of the same quadratic equation `T + σ / T = i Y`. -/
theorem jouk_eq_dilate_key {u u' : Circle} {σ σ' μ : ℝ}
    (h : jouk u σ = dilate μ (jouk u' σ')) :
    σ = μ ^ 6 * σ' ∧ ((u : ℂ) ^ 3 - (μ : ℂ) ^ 3 * (u' : ℂ) ^ 3) *
      ((u : ℂ) ^ 3 * ((μ : ℂ) ^ 3 * (u' : ℂ) ^ 3) - σ) = 0 := by
  have h1 : (jouk u σ).1 = (μ : ℂ) ^ 2 * (jouk u' σ').1 := congrArg Prod.fst h
  have h2 : (jouk u σ).2 = (μ : ℂ) ^ 3 * (jouk u' σ').2 := congrArg Prod.snd h
  have hc : (4 : ℂ) * σ = (μ : ℂ) ^ 6 * (4 * σ') := by
    have e := jouk_cone u σ
    rw [h1, h2] at e
    have e' := jouk_cone u' σ'
    linear_combination (-1 : ℂ) * e + (μ : ℂ) ^ 6 * e'
  have hs : (σ : ℂ) = (μ : ℂ) ^ 6 * σ' := by linear_combination hc / 4
  have hσ : σ = μ ^ 6 * σ' := by exact_mod_cast hs
  refine ⟨hσ, ?_⟩
  have hV : (u : ℂ) ^ 3 * ((u : ℂ)⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero u), one_pow]
  have hV' : (u' : ℂ) ^ 3 * ((u' : ℂ)⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero u'), one_pow]
  rw [jouk_snd, jouk_snd] at h2
  have hI : I * I = -1 := I_mul_I
  have e1 : (u : ℂ) ^ 3 + σ * ((u : ℂ)⁻¹) ^ 3 =
      (μ : ℂ) ^ 3 * ((u' : ℂ) ^ 3 + σ' * ((u' : ℂ)⁻¹) ^ 3) := by
    linear_combination I * h2 + ((u : ℂ) ^ 3 + σ * ((u : ℂ)⁻¹) ^ 3 -
      (μ : ℂ) ^ 3 * ((u' : ℂ) ^ 3 + σ' * ((u' : ℂ)⁻¹) ^ 3)) * hI
  linear_combination ((μ : ℂ) ^ 3 * (u : ℂ) ^ 3 * (u' : ℂ) ^ 3) * e1 -
    (σ * (μ : ℂ) ^ 3 * (u' : ℂ) ^ 3) * hV + ((μ : ℂ) ^ 6 * σ' * (u : ℂ) ^ 3) * hV' -
    (u : ℂ) ^ 3 * hs

/-- A point of the Joukowski cross-section is not a weighted multiple of another one with a
factor greater than one. -/
theorem le_one_of_jouk_eq_dilate {u u' : Circle} {σ σ' μ : ℝ} (hμ : 0 < μ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (h : jouk u σ = dilate μ (jouk u' σ')) : μ ≤ 1 := by
  have hu : ‖(u : ℂ) ^ 3‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
  have hu' : ‖(μ : ℂ) ^ 3 * (u' : ℂ) ^ 3‖ = μ ^ 3 := by
    rw [norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, mul_one, norm_real,
      Real.norm_of_nonneg hμ.le]
  have h3 : μ ^ 3 ≤ 1 := by
    rcases mul_eq_zero.1 (jouk_eq_dilate_key h).2 with h0 | h0
    · rw [sub_eq_zero] at h0
      rw [← hu', ← h0, hu]
    · rw [sub_eq_zero] at h0
      have := congrArg norm h0
      rw [norm_mul, hu, hu', one_mul, norm_real, Real.norm_of_nonneg hσ0] at this
      rw [this]
      exact hσ1
  exact (pow_le_one_iff_of_nonneg hμ.le three_ne_zero).1 h3

/-- **No two points of the Joukowski cross-section lie on the same weighted ray** with a factor
other than one. -/
theorem eq_one_of_jouk_eq_dilate {u u' : Circle} {σ σ' μ : ℝ} (hμ : 0 < μ) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hσ0' : 0 ≤ σ') (hσ1' : σ' ≤ 1) (h : jouk u σ = dilate μ (jouk u' σ')) :
    μ = 1 := by
  refine le_antisymm (le_one_of_jouk_eq_dilate hμ hσ0 hσ1 h) ?_
  have h' : jouk u' σ' = dilate μ⁻¹ (jouk u σ) := by
    rw [h, dilate_inv_dilate hμ.ne']
  have := le_one_of_jouk_eq_dilate (inv_pos.2 hμ) hσ0' hσ1' h'
  exact (inv_le_one₀ hμ).1 this

/-- Two points of the unit circle with the same cube and the same first Joukowski coordinate are
equal, unless that coordinate vanishes. -/
theorem eq_of_jouk_fst_eq {u v : Circle} {σ : ℝ} (h3 : u ^ 3 = v ^ 3)
    (hX : (jouk u σ).1 = (jouk v σ).1) (hne : (1 : ℂ) - σ * ((u : ℂ)⁻¹) ^ 6 ≠ 0) : u = v := by
  have h3c : (u : ℂ) ^ 3 = (v : ℂ) ^ 3 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow, h3]
  have h6 : ((v : ℂ)⁻¹) ^ 6 = ((u : ℂ)⁻¹) ^ 6 := by
    rw [inv_pow, inv_pow, show 6 = 3 * 2 by norm_num, pow_mul, pow_mul, h3c]
  rw [jouk_fst, jouk_fst, h6, neg_inj] at hX
  have h2c : (u : ℂ) ^ 2 = (v : ℂ) ^ 2 :=
    mul_right_cancel₀ (fun h0 => hne (pow23_eq_zero_iff.1 h0)) hX
  have h2 : u ^ 2 = v ^ 2 := Circle.ext (by rw [Circle.coe_pow, Circle.coe_pow, h2c])
  calc u = u ^ 3 * (u ^ 2)⁻¹ := by group
    _ = v ^ 3 * (v ^ 2)⁻¹ := by rw [h3, h2]
    _ = v := by group

/-- **The fibres of the Joukowski parametrisation.**  Two points of the closed annulus have the
same image exactly when they are equal or lie on the outer circle `σ = 1` and are identified by
the hexagonal folding. -/
theorem jouk_eq_iff {u v : Circle} {σ τ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) :
    jouk u σ = jouk v τ ↔ (u = v ∧ σ = τ) ∨ (σ = 1 ∧ τ = 1 ∧ HexFold u v) := by
  constructor
  · intro h
    have h' : jouk u σ = dilate 1 (jouk v τ) := by
      rw [h]
      refine Prod.ext ?_ ?_
      · change _ = ((1 : ℝ) : ℂ) ^ 2 * _
        rw [ofReal_one, one_pow, one_mul]
      · change _ = ((1 : ℝ) : ℂ) ^ 3 * _
        rw [ofReal_one, one_pow, one_mul]
    obtain ⟨hστ, hkey⟩ := jouk_eq_dilate_key h'
    rw [one_pow, one_mul] at hστ
    subst hστ
    rw [ofReal_one, one_pow, one_mul] at hkey
    have hu : ‖(u : ℂ) ^ 3‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
    have hv : ‖(v : ℂ) ^ 3‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
    rcases mul_eq_zero.1 hkey with h0 | h0
    · have h3 : u ^ 3 = v ^ 3 :=
        Circle.ext (by rw [Circle.coe_pow, Circle.coe_pow]; exact sub_eq_zero.1 h0)
      by_cases hG : (1 : ℂ) - σ * ((u : ℂ)⁻¹) ^ 6 = 0
      · have hG' : (σ : ℂ) * ((u : ℂ)⁻¹) ^ 6 = 1 := (sub_eq_zero.1 hG).symm
        have hσ : σ = 1 := by
          have := congrArg norm hG'
          rwa [norm_mul, norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow, mul_one,
            norm_real, Real.norm_of_nonneg hσ0, norm_one] at this
        have h6 : u ^ 6 = 1 := by
          apply Circle.ext
          rw [hσ, ofReal_one, one_mul, inv_pow, inv_eq_one] at hG'
          rw [Circle.coe_pow, hG', Circle.coe_one]
        rcases eq_or_hexFold_of_pow_six h3 h6 with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨hσ, hσ, h⟩
      · exact Or.inl ⟨eq_of_jouk_fst_eq h3 (congrArg Prod.fst h) hG, rfl⟩
    · rw [sub_eq_zero] at h0
      have hσ : σ = 1 := by
        have := congrArg norm h0
        rw [norm_mul, hu, hv, one_mul, norm_real, Real.norm_of_nonneg hσ0] at this
        exact this.symm
      subst hσ
      have huv : u ^ 3 * v ^ 3 = 1 := by
        apply Circle.ext
        rw [Circle.coe_mul, Circle.coe_pow, Circle.coe_pow, h0, ofReal_one, Circle.coe_one]
      by_cases h6 : u ^ 6 = 1
      · have h3 : u ^ 3 = v ^ 3 := by
          have e : u ^ 3 * u ^ 3 = 1 := by rw [← pow_add]; exact h6
          exact mul_left_cancel (e.trans huv.symm)
        rcases eq_or_hexFold_of_pow_six h3 h6 with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨rfl, rfl, h⟩
      · refine Or.inr ⟨rfl, rfl, ?_⟩
        obtain ⟨k, t, ht0, ht1, rfl⟩ := exists_arc u
        set w : Circle := Circle.exp ((k + 4) * (Real.pi / 3) - t) with hw
        have hfold : HexFold (Circle.exp (k * (Real.pi / 3) + t)) w :=
          ⟨k, t, ⟨ht0, ht1⟩, rfl, rfl⟩
        have hJ : jouk w 1 = jouk v 1 := (jouk_eq_of_hexFold hfold).symm.trans h
        have hw3 : Circle.exp (k * (Real.pi / 3) + t) ^ 3 * w ^ 3 = 1 := by
          rw [hw, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul, ← Circle.exp_add,
            Circle.exp_eq_one]
          refine ⟨k + 2, ?_⟩
          push_cast
          ring
        have hwv : w ^ 3 = v ^ 3 := mul_left_cancel (hw3.trans huv.symm)
        have hne : (1 : ℂ) - (1 : ℝ) * ((w : ℂ)⁻¹) ^ 6 ≠ 0 := by
          intro h0
          apply h6
          have e1 : ((w : ℂ)⁻¹) ^ 6 = 1 := by
            rw [ofReal_one, one_mul] at h0
            exact (sub_eq_zero.1 h0).symm
          have e2 : w ^ 6 = 1 := by
            apply Circle.ext
            rw [inv_pow, inv_eq_one] at e1
            rw [Circle.coe_pow, e1, Circle.coe_one]
          have e3 : w ^ 3 * w ^ 3 = 1 := by rw [← pow_add]; exact e2
          have e4 : Circle.exp (k * (Real.pi / 3) + t) ^ 3 = w ^ 3 :=
            mul_right_cancel (hw3.trans e3.symm)
          rw [show 6 = 3 + 3 by norm_num, pow_add, e4]
          exact e3
        have hwv' : w = v := eq_of_jouk_fst_eq hwv (congrArg Prod.fst hJ) hne
        rw [← hwv']
        exact hfold
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩)
    · rfl
    · exact jouk_eq_of_hexFold h

/-! ### Surjectivity -/

/-- Multiplying a point of the unit circle by the square of a cube root of unity `w` multiplies
its first Joukowski coordinate by `w`. -/
theorem jouk_fst_mul_sq {w : Circle} (hw : w ^ 3 = 1) (u : Circle) (σ : ℝ) :
    (jouk (u * w ^ 2) σ).1 = (w : ℂ) * (jouk u σ).1 := by
  have hwc : (w : ℂ) ^ 3 = 1 := by rw [← Circle.coe_pow, hw, Circle.coe_one]
  have hw6 : (((w : ℂ) ^ 2)⁻¹) ^ 6 = 1 := by
    rw [inv_pow, ← pow_mul, show 2 * 6 = 3 * 4 by norm_num, pow_mul, hwc, one_pow, inv_one]
  have h6 : (((u * w ^ 2 : Circle) : ℂ)⁻¹) ^ 6 = ((u : ℂ)⁻¹) ^ 6 := by
    rw [Circle.coe_mul, Circle.coe_pow, mul_inv, mul_pow, hw6, mul_one]
  have h2 : ((u * w ^ 2 : Circle) : ℂ) ^ 2 = (w : ℂ) * (u : ℂ) ^ 2 := by
    rw [Circle.coe_mul, Circle.coe_pow]
    linear_combination ((u : ℂ) ^ 2 * (w : ℂ)) * hwc
  rw [jouk_fst, jouk_fst, h6, h2]
  ring

/-- **The Joukowski cross-section meets every weighted ray of the cone.**  Every point
`(X, Y) ≠ 0` of `ℂ²` with `X³ - Y²` real and non-negative is a weighted multiple of a point of
the Joukowski cross-section. -/
theorem exists_jouk_of_cone {p : ℂ × ℂ} (hp : p ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : p.1 ^ 3 - p.2 ^ 2 = c) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ u : Circle, ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ p = dilate μ (jouk u σ) := by
  obtain ⟨X, Y⟩ := p
  change X ^ 3 - Y ^ 2 = c at h
  have hI : I * I = -1 := I_mul_I
  -- the two roots of `T² - i Y T + c / 4 = 0`, the one of larger modulus first
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = -X ^ 3 :=
    ⟨(-X ^ 3) ^ (((2 : ℕ) : ℂ)⁻¹), cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨T, T', hsum, hprod, hle⟩ : ∃ T T' : ℂ, T + T' = I * Y ∧ T * T' = c / 4 ∧
      ‖T'‖ ≤ ‖T‖ := by
    rcases le_total ‖(I * Y - δ) / 2‖ ‖(I * Y + δ) / 2‖ with hle | hle
    · exact ⟨(I * Y + δ) / 2, (I * Y - δ) / 2, by ring,
        by linear_combination (Y ^ 2 / 4) * hI - hδ / 4 + h / 4, hle⟩
    · exact ⟨(I * Y - δ) / 2, (I * Y + δ) / 2, by ring,
        by linear_combination (Y ^ 2 / 4) * hI - hδ / 4 + h / 4, hle⟩
  have hT : T ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hle
    have hT' : T' = 0 := norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
    rw [hT', add_zero] at hsum
    rw [zero_mul] at hprod
    have hY : Y = 0 := by
      rcases mul_eq_zero.1 hsum.symm with h0 | h0
      · exact absurd h0 I_ne_zero
      · exact h0
    have hc0 : (c : ℂ) = 0 := by linear_combination -4 * hprod
    rw [hY, hc0] at h
    have hX : X = 0 := by
      have : X ^ 3 = 0 := by linear_combination h
      exact pow_eq_zero_iff (three_ne_zero) |>.1 this
    exact hp (by rw [hX, hY]; rfl)
  have hm : 0 < ‖T‖ := norm_pos_iff.2 hT
  have hmc : ((‖T‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  -- the factor, the parameter `σ` and the point of the circle
  have hμ3 : (‖T‖ ^ (((3 : ℕ) : ℝ)⁻¹)) ^ 3 = ‖T‖ :=
    Real.rpow_inv_natCast_pow hm.le three_ne_zero
  have hμ : 0 < ‖T‖ ^ (((3 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hm _
  set μ : ℝ := ‖T‖ ^ (((3 : ℕ) : ℝ)⁻¹) with hμdef
  have hμ3c : (μ : ℂ) ^ 3 = (‖T‖ : ℝ) := by rw [← ofReal_pow, hμ3]
  have hcn : c / 4 = ‖T‖ * ‖T'‖ := by
    have := congrArg norm hprod
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg hc] at this
    rw [this]
    norm_num
  have hσ0 : 0 ≤ c / (4 * ‖T‖ ^ 2) := div_nonneg hc (by positivity)
  have hσ1 : c / (4 * ‖T‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [norm_nonneg T']
  set σ : ℝ := c / (4 * ‖T‖ ^ 2) with hσdef
  have hσc : (σ : ℂ) * ((‖T‖ : ℝ) : ℂ) ^ 2 = c / 4 := by
    rw [hσdef]
    push_cast
    field_simp
  obtain ⟨V, hV⟩ : ∃ V : Circle, (V : ℂ) = T / (‖T‖ : ℝ) :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, norm_real, Real.norm_of_nonneg hm.le, div_self hm.ne'])⟩, rfl⟩
  set u₀ : Circle := Circle.exp (arg (V : ℂ) / 3) with hu₀
  have hu₀3 : u₀ ^ 3 = V := by
    rw [hu₀, ← Circle.exp_natCast_mul]
    rw [show ((3 : ℕ) : ℝ) * (arg (V : ℂ) / 3) = arg (V : ℂ) by push_cast; ring, Circle.exp_arg]
  -- what holds for every cube root `u` of `V`
  have hA : ∀ u : Circle, u ^ 3 = V → (μ : ℂ) ^ 3 * (jouk u σ).2 = Y ∧
      ((μ : ℂ) ^ 2 * (jouk u σ).1) ^ 3 = X ^ 3 := by
    intro u hu
    have hu3 : (u : ℂ) ^ 3 = T / (‖T‖ : ℝ) := by rw [← Circle.coe_pow, hu, hV]
    have hui3 : ((u : ℂ)⁻¹) ^ 3 = (‖T‖ : ℝ) / T := by rw [inv_pow, hu3, inv_div]
    have e1 : ((‖T‖ : ℝ) : ℂ) * (T / (‖T‖ : ℝ)) = T := by field_simp
    have e2 : ((‖T‖ : ℝ) : ℂ) * ((σ : ℂ) * ((‖T‖ : ℝ) / T)) = T' := by
      have : T' = c / 4 / T := by
        field_simp
        linear_combination 4 * hprod
      rw [this, ← hσc]
      field_simp
    constructor
    · rw [jouk_snd, hu3, hui3, hμ3c]
      linear_combination (-I) * e1 - I * e2 - I * hsum - Y * hI
    · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hμ3c, jouk_fst_pow_three,
        hu3, hui3]
      have e3 : ((‖T‖ : ℝ) : ℂ) ^ 2 * -((T / (‖T‖ : ℝ) - σ * ((‖T‖ : ℝ) / T)) ^ 2) =
          -((T - T') ^ 2) := by
        rw [← e2, ← neg_mul_eq_mul_neg, ← mul_pow, mul_sub, e1]
      rw [e3]
      linear_combination (-1 : ℂ) * (T + T' + I * Y) * hsum + 4 * hprod + (-Y ^ 2) * hI - h
  by_cases hX : X = 0
  · refine ⟨μ, hμ, u₀, σ, hσ0, hσ1, Prod.ext ?_ ?_⟩
    · obtain ⟨-, hB⟩ := hA u₀ hu₀3
      rw [hX, zero_pow three_ne_zero] at hB
      rw [hX]
      exact (pow_eq_zero_iff three_ne_zero).1 hB |>.symm
    · exact (hA u₀ hu₀3).1.symm
  · obtain ⟨-, hB⟩ := hA u₀ hu₀3
    have hX₀ : (μ : ℂ) ^ 2 * (jouk u₀ σ).1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow three_ne_zero] at hB
      exact hX ((pow_eq_zero_iff three_ne_zero).1 hB.symm)
    have hζ3 : (X / ((μ : ℂ) ^ 2 * (jouk u₀ σ).1)) ^ 3 = 1 := by
      rw [div_pow, hB, div_self (pow_ne_zero 3 hX)]
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = X / ((μ : ℂ) ^ 2 * (jouk u₀ σ).1) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
        have := congrArg norm hζ3
        rw [norm_pow, norm_one] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 this)⟩, rfl⟩
    have hζc : ζ ^ 3 = 1 := Circle.ext (by rw [Circle.coe_pow, hζ, hζ3, Circle.coe_one])
    have hu3 : (u₀ * ζ ^ 2) ^ 3 = V := by
      rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hζc, one_pow, mul_one, hu₀3]
    refine ⟨μ, hμ, u₀ * ζ ^ 2, σ, hσ0, hσ1, Prod.ext ?_ ?_⟩
    · change X = (μ : ℂ) ^ 2 * (jouk (u₀ * ζ ^ 2) σ).1
      rw [jouk_fst_mul_sq hζc, hζ, mul_left_comm, div_mul_cancel₀ _ hX₀]
    · exact (hA _ hu3).1.symm

/-! ### The closed Milnor fibre over `1` as a folded annulus -/

/-- The polynomial `Z₁³ - Z₂²` in the scaled coordinates. -/
theorem poly_eq_coords (x : EuclideanSpace ℝ (Fin 4)) :
    poly 3 2 x = (coords x).1 ^ 3 - (coords x).2 ^ 2 := rfl

/-- The weighted ray of a point of the Joukowski cross-section meets the three-sphere in a point
of the closed Milnor fibre over `1`. -/
theorem rayPoint_jouk_mem (u : Circle) {σ : ℝ} (hσ : 0 ≤ σ) :
    rayPoint (jouk u σ) ∈ closedFibre 3 2 1 := by
  obtain ⟨lam, hlam, h⟩ := exists_coords_rayPoint (jouk_ne_zero u σ)
  refine ⟨lam ^ 6 * (4 * σ), by positivity, ?_⟩
  rw [poly_eq_coords, h, Circle.coe_one, mul_one]
  change ((lam : ℂ) ^ 2 * (jouk u σ).1) ^ 3 - ((lam : ℂ) ^ 3 * (jouk u σ).2) ^ 2 = _
  push_cast
  linear_combination (lam : ℂ) ^ 6 * jouk_cone u σ

/-- **The annulus map**: the closed annulus `S¹ × [0, 1]` mapped to the closed Milnor fibre over
`1` of `Z₁³ - Z₂²`, by the Joukowski parametrisation followed by the weighted radial projection
to the three-sphere.  The inner circle `σ = 0` goes to the trefoil. -/
def annulusMap (a : Circle × unitInterval) : ↥(closedFibre 3 2 1) :=
  ⟨rayPoint (jouk a.1 a.2), rayPoint_jouk_mem a.1 a.2.2.1⟩

/-- The annulus map is continuous. -/
theorem continuous_annulusMap : Continuous annulusMap :=
  Continuous.subtype_mk
    (continuousOn_rayPoint.comp_continuous continuous_jouk fun a => jouk_ne_zero a.1 a.2) _

/-- The annulus map is onto the closed Milnor fibre. -/
theorem surjective_annulusMap : Function.Surjective annulusMap := by
  rintro ⟨x, c, hc, hx⟩
  rw [poly_eq_coords, Circle.coe_one, mul_one] at hx
  obtain ⟨μ, hμ, u, σ, hσ0, hσ1, h⟩ := exists_jouk_of_cone (coords_ne_zero x) hc hx
  refine ⟨(u, ⟨σ, hσ0, hσ1⟩), Subtype.ext ?_⟩
  change rayPoint (jouk u σ) = x
  rw [← rayPoint_coords x]
  exact ((rayPoint_eq_iff (coords_ne_zero x) (jouk_ne_zero u σ)).2 ⟨μ, hμ, h⟩).symm

/-- **The fibres of the annulus map.**  Two points of the closed annulus have the same image in
the closed Milnor fibre exactly when they are equal or lie on the outer circle and are identified
by the hexagonal folding. -/
theorem annulusMap_eq_iff (a b : Circle × unitInterval) :
    annulusMap a = annulusMap b ↔ a = b ∨ (a.2 = 1 ∧ b.2 = 1 ∧ HexFold a.1 b.1) := by
  have h1 : annulusMap a = annulusMap b ↔ jouk a.1 a.2 = jouk b.1 b.2 := by
    rw [Subtype.ext_iff]
    change rayPoint (jouk a.1 a.2) = rayPoint (jouk b.1 b.2) ↔ _
    rw [rayPoint_eq_iff (jouk_ne_zero _ _) (jouk_ne_zero _ _)]
    constructor
    · rintro ⟨lam, hlam, h⟩
      have h1 := eq_one_of_jouk_eq_dilate hlam a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2 h
      rw [h1, dilate_one] at h
      exact h
    · intro h
      exact ⟨1, one_pos, by rw [dilate_one, h]⟩
  rw [h1, jouk_eq_iff a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2]
  constructor
  · rintro (⟨h2, h3⟩ | ⟨h2, h3, h4⟩)
    · exact Or.inl (Prod.ext h2 (Subtype.ext h3))
    · exact Or.inr ⟨Subtype.ext h2, Subtype.ext h3, h4⟩
  · rintro (h | ⟨h2, h3, h4⟩)
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg (fun x => (x.2 : ℝ)) h⟩
    · exact Or.inr ⟨congrArg Subtype.val h2, congrArg Subtype.val h3, h4⟩

/-- **The closed Milnor fibre over `1` of `Z₁³ - Z₂²` is a torus with one boundary circle.** -/
theorem isOfType_closedFibre_one : Surface.IsOfType ↥(closedFibre 3 2 1) 1 1 0 :=
  Surface.isOfType_of_hexFold annulusMap continuous_annulusMap surjective_annulusMap
    annulusMap_eq_iff

/-! ### All closed Milnor fibres -/

/-- **Every closed Milnor fibre of `Z₁³ - Z₂²` is a torus with one boundary circle**: a connected
orientable surface of genus one with one boundary circle. -/
theorem isOfType_closedFibre (θ : Circle) : Surface.IsOfType ↥(closedFibre 3 2 θ) 1 1 0 := by
  obtain ⟨e⟩ := nonempty_closedFibre_homeomorph (a := 3) (b := 2) (by norm_num) (by norm_num) 1 θ
  exact isOfType_closedFibre_one.of_homeomorph e

end Knot.Milnor
