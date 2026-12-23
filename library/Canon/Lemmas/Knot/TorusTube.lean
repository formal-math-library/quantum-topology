/-
Explicit solid tori around the torus knots of the 3-sphere.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Knot.StandardTube

/-!
# Tubes around torus knots

The torus knot `T(p, q)` of the `3`-sphere lies on the Clifford torus `|z₁| = |z₂|` of
`S³ ⊂ ℂ² = ℝ⁴`.  The sphere is swept out by the points `(cos φ · α, sin φ · β)` with `α`, `β` on
the unit circle, and moving `φ` and moving along the tori `φ = const` perpendicularly to the knot
gives an explicit solid torus around the knot.

* `Knot.hopfPoint φ α β`: the point `(cos φ · α, sin φ · β)` of the unit sphere of `ℝ⁴`.
* `Knot.torusTube p q`: a map of the solid torus `Circle × D²` into the `3`-sphere; it is
  continuous, for coprime `p`, `q` it is injective, and it maps the core circle onto the torus
  knot `T(p, q)` (`Knot.continuous_torusTube`, `Knot.injective_torusTube`,
  `Knot.torusTube_image_core`).
-/

open Set Real

namespace Knot

/-- The half-width, in the angle coordinates of the sphere, of the explicit tube around the torus
knot `T(p, q)`: the number `π / (8 (p² + q² + 1))`. -/
noncomputable def torusTubeWidth (p q : ℤ) : ℝ := π / (8 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 + 1))

/-- The width of the tube around a torus knot is positive. -/
theorem torusTubeWidth_pos (p q : ℤ) : 0 < torusTubeWidth p q := by
  unfold torusTubeWidth
  positivity

/-- The width of the tube around a torus knot is at most `π / 8`. -/
theorem torusTubeWidth_le (p q : ℤ) : torusTubeWidth p q ≤ π / 8 := by
  unfold torusTubeWidth
  rw [div_le_div_iff_of_pos_left pi_pos (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]

/-- The width of the tube around the torus knot `T(p, q)`, multiplied by `p² + q²`, is less than
`π / 8`. -/
theorem sq_add_sq_mul_torusTubeWidth_lt (p q : ℤ) :
    ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * torusTubeWidth p q < π / 8 := by
  unfold torusTubeWidth
  have h : 0 < 8 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 + 1) := by positivity
  rw [← mul_div_assoc, div_lt_div_iff₀ h (by norm_num)]
  nlinarith [pi_pos, sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]

/-- The point `(cos φ · α, sin φ · β)` of `ℂ² = ℝ⁴`, for an angle `φ` and two points `α`, `β` of
the unit circle.  These points fill the unit sphere; for fixed `φ` strictly between `0` and `π / 2`
they form a torus, the Clifford torus for `φ = π / 4`. -/
noncomputable def hopfPoint (φ : ℝ) (α β : Circle) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos φ * (α : ℂ).re, cos φ * (α : ℂ).im, sin φ * (β : ℂ).re, sin φ * (β : ℂ).im]

/-- Every point `hopfPoint φ α β` has norm one. -/
theorem norm_hopfPoint (φ : ℝ) (α β : Circle) : ‖hopfPoint φ α β‖ = 1 := by
  rw [hopfPoint, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hα := circle_re_sq_add_im_sq α
  have hβ := circle_re_sq_add_im_sq β
  have hφ := Real.sin_sq_add_cos_sq φ
  nlinarith

/-- For angles strictly between `0` and `π / 2`, the point `hopfPoint φ α β` determines `φ`, `α`
and `β`. -/
theorem hopfPoint_inj {φ φ' : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) (hφ' : φ' ∈ Ioo 0 (π / 2))
    {α α' β β' : Circle} (h : hopfPoint φ α β = hopfPoint φ' α' β') :
    φ = φ' ∧ α = α' ∧ β = β' := by
  have h0 : cos φ * (α : ℂ).re = cos φ' * (α' : ℂ).re := by
    simpa [hopfPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 : cos φ * (α : ℂ).im = cos φ' * (α' : ℂ).im := by
    simpa [hopfPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 : sin φ * (β : ℂ).re = sin φ' * (β' : ℂ).re := by
    simpa [hopfPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 : sin φ * (β : ℂ).im = sin φ' * (β' : ℂ).im := by
    simpa [hopfPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have hc' : 0 < cos φ' := cos_pos_of_mem_Ioo ⟨by linarith [hφ'.1, pi_pos], hφ'.2⟩
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, pi_pos])
  have hs' : 0 < sin φ' := sin_pos_of_pos_of_lt_pi hφ'.1 (by linarith [hφ'.2, pi_pos])
  have hα := circle_re_sq_add_im_sq α
  have hα' := circle_re_sq_add_im_sq α'
  have hsq : cos φ ^ 2 = cos φ' ^ 2 := by
    have e1 : cos φ ^ 2 = (cos φ * (α : ℂ).re) ^ 2 + (cos φ * (α : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hα, mul_one]
    have e2 : cos φ' ^ 2 = (cos φ' * (α' : ℂ).re) ^ 2 + (cos φ' * (α' : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hα', mul_one]
    rw [e1, e2, h0, h1]
  have hcc : cos φ = cos φ' := by nlinarith [hsq, hc, hc']
  have hφφ : φ = φ' :=
    injOn_cos ⟨hφ.1.le, by linarith [hφ.2, pi_pos]⟩ ⟨hφ'.1.le, by linarith [hφ'.2, pi_pos]⟩ hcc
  subst hφφ
  refine ⟨rfl, Circle.ext (Complex.ext (mul_left_cancel₀ hc.ne' h0) (mul_left_cancel₀ hc.ne' h1)),
    Circle.ext (Complex.ext (mul_left_cancel₀ hs.ne' h2) (mul_left_cancel₀ hs.ne' h3))⟩

/-- An explicit tube around the torus knot `T(p, q)` of the `3`-sphere.  In `ℂ² = ℝ⁴` the point
`(z, w)` of the solid torus goes to `(cos φ · z^q e^{-i p ε Im w}, sin φ · z^p e^{i q ε Im w})`
with `φ = π / 4 + ε Re w` and `ε = torusTubeWidth p q`: the real part of `w` moves across the
tori `|z₁| = cos φ`, and the imaginary part moves on each of them perpendicularly to the knot. -/
noncomputable def torusTube (p q : ℤ) (x : Circle × Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨hopfPoint (π / 4 + torusTubeWidth p q * (x.2 : ℂ).re)
      (x.1 ^ q * Circle.exp (-(p * (torusTubeWidth p q * (x.2 : ℂ).im))))
      (x.1 ^ p * Circle.exp (q * (torusTubeWidth p q * (x.2 : ℂ).im))), by
    rw [mem_sphere_zero_iff_norm]
    exact norm_hopfPoint _ _ _⟩

/-- The point `hopfPoint φ α β` depends continuously on `φ`, `α` and `β`. -/
theorem continuous_hopfPoint {X : Type*} [TopologicalSpace X] {φ : X → ℝ} {α β : X → Circle}
    (hφ : Continuous φ) (hα : Continuous α) (hβ : Continuous β) :
    Continuous fun x => hopfPoint (φ x) (α x) (β x) := by
  have hα' : Continuous fun x => ((α x : Circle) : ℂ) := continuous_subtype_val.comp hα
  have hβ' : Continuous fun x => ((β x : Circle) : ℂ) := continuous_subtype_val.comp hβ
  unfold hopfPoint
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (Real.continuous_cos.comp hφ).mul (Complex.continuous_re.comp hα')
  · exact (Real.continuous_cos.comp hφ).mul (Complex.continuous_im.comp hα')
  · exact (Real.continuous_sin.comp hφ).mul (Complex.continuous_re.comp hβ')
  · exact (Real.continuous_sin.comp hφ).mul (Complex.continuous_im.comp hβ')

/-- The tube around a torus knot is continuous. -/
theorem continuous_torusTube (p q : ℤ) : Continuous (torusTube p q) := by
  unfold torusTube
  refine Continuous.subtype_mk ?_ _
  have hre : Continuous fun x : Circle × Metric.closedBall (0 : ℂ) 1 => (x.2 : ℂ).re := by
    fun_prop
  have him : Continuous fun x : Circle × Metric.closedBall (0 : ℂ) 1 => (x.2 : ℂ).im := by
    fun_prop
  refine continuous_hopfPoint (by fun_prop) ?_ ?_
  · exact (continuous_fst.zpow q).mul (Circle.exp.continuous.comp (by fun_prop))
  · exact (continuous_fst.zpow p).mul (Circle.exp.continuous.comp (by fun_prop))

/-- The tube around the torus knot `T(p, q)`, for coprime `p` and `q`, is injective. -/
theorem injective_torusTube {p q : ℤ} (h : Int.gcd p q = 1) :
    Function.Injective (torusTube p q) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ hzw
  have hzw' := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4))) hzw
  simp only [torusTube] at hzw'
  have hε0 : 0 < torusTubeWidth p q := torusTubeWidth_pos p q
  have hε8 : torusTubeWidth p q ≤ π / 8 := torusTubeWidth_le p q
  have hpq : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * torusTubeWidth p q < π / 8 :=
    sq_add_sq_mul_torusTubeWidth_lt p q
  generalize torusTubeWidth p q = ε at hzw' hε0 hε8 hpq
  obtain ⟨hu1, hu2⟩ := closedBall_re_bounds w
  obtain ⟨hu1', hu2'⟩ := closedBall_re_bounds w'
  obtain ⟨hv1, hv2⟩ := closedBall_im_bounds w
  obtain ⟨hv1', hv2'⟩ := closedBall_im_bounds w'
  have hφ : π / 4 + ε * (w : ℂ).re ∈ Ioo 0 (π / 2) :=
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hφ' : π / 4 + ε * (w' : ℂ).re ∈ Ioo 0 (π / 2) :=
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  obtain ⟨h1, h2, h3⟩ := hopfPoint_inj hφ hφ' hzw'
  have hre : (w : ℂ).re = (w' : ℂ).re := mul_left_cancel₀ hε0.ne' (by linarith)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t', rfl⟩ := Circle.exp_surjective z'
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add, ← Circle.exp_intCast_mul, ← Circle.exp_add,
    Circle.exp_eq_exp] at h2 h3
  obtain ⟨m, hm⟩ := h2
  obtain ⟨n, hn⟩ := h3
  have e1 : (q : ℝ) * (t - t') - p * (ε * ((w : ℂ).im - (w' : ℂ).im)) = m * (2 * π) := by
    linarith
  have e2 : (p : ℝ) * (t - t') + q * (ε * ((w : ℂ).im - (w' : ℂ).im)) = n * (2 * π) := by
    linarith
  have e3 : ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (ε * ((w : ℂ).im - (w' : ℂ).im)) =
      ((q * n - p * m : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linear_combination (q : ℝ) * e2 - (p : ℝ) * e1
  have hsq : 0 ≤ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by positivity
  have hk : q * n - p * m = 0 := by
    have hlt : |((q * n - p * m : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor
      · by_contra hcon
        rw [not_lt] at hcon
        nlinarith [pi_pos]
      · by_contra hcon
        rw [not_lt] at hcon
        nlinarith [pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  have hpos : 0 < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    rcases eq_or_ne p 0 with hp | hp
    · have hq : q ≠ 0 := by
        rintro rfl
        rw [hp] at h
        simp at h
      have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      positivity
    · have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      positivity
  have him : (w : ℂ).im = (w' : ℂ).im := by
    rw [hk, Int.cast_zero, zero_mul] at e3
    rcases mul_eq_zero.1 e3 with h0 | h0
    · exact absurd h0 hpos.ne'
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 hε0.ne'
      · linarith
  have hab : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
    have := Int.gcd_eq_gcd_ab p q
    rw [h] at this
    exact_mod_cast this.symm
  have hab' : (p : ℝ) * (Int.gcdA p q : ℝ) + (q : ℝ) * (Int.gcdB p q : ℝ) = 1 := by
    exact_mod_cast hab
  rw [him, sub_self, mul_zero, mul_zero] at e1 e2
  have hD : t = t' + ((Int.gcdA p q * n + Int.gcdB p q * m : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linear_combination (Int.gcdA p q : ℝ) * e2 + (Int.gcdB p q : ℝ) * e1 - (t - t') * hab'
  have hz : Circle.exp t = Circle.exp t' := Circle.exp_eq_exp.2 ⟨_, hD⟩
  have hw : w = w' := Subtype.ext (Complex.ext hre him)
  rw [hz, hw]

/-- The tube around the torus knot `T(p, q)`, for coprime `p` and `q`, maps the core circle of
the solid torus onto the knot. -/
theorem torusTube_image_core {p q : ℤ} (h : Int.gcd p q = 1) :
    torusTube p q '' {x | (x.2 : ℂ) = 0} = (torusKnot p q h).carrier := by
  have hcurve : ∀ t : ℝ, torusCurve p q 0 t =
      torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
    intro t
    simp [torusCurve, h]
  have hpt : ∀ t : ℝ, hopfPoint (π / 4) (Circle.exp t ^ q) (Circle.exp t ^ p) =
      torusPoint (1 / √2) (1 / √2) (q * t) (p * t) := by
    intro t
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have h2' : (√2 : ℝ) / 2 = 1 / √2 := by
      field_simp
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
    simp only [hopfPoint, torusPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_four, Real.sin_pi_div_four, h2']
  have hcar : (torusKnot p q h).carrier = Set.range fun t : ℝ =>
      (⟨torusCurve p q 0 t, torusCurve_mem_sphere p q 0 t⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [hcar]
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    refine ⟨Complex.arg z, Subtype.ext ?_⟩
    simp only [torusTube, hw', hcurve]
    rw [← hpt, Circle.exp_arg]
    simp
  · rintro ⟨t, rfl⟩
    refine ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, Subtype.ext ?_⟩
    simp only [torusTube, hcurve]
    rw [← hpt]
    simp

end Knot
