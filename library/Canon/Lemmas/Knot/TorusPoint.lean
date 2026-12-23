/-
Points of the four-dimensional Euclidean space in polar coordinates of the two complex lines,
and curves drawn on the tori `|z₁| = r₁`, `|z₂| = r₂`.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polar points of `ℝ⁴ = ℂ²` and torus curves

`Knot.torusPoint r₁ r₂ θ ψ` is the point `(r₁ e^{iθ}, r₂ e^{iψ})` of `ℂ²`, written in the real
coordinates of `EuclideanSpace ℝ (Fin 4)`.  For `r₁² + r₂² = 1` it lies on the unit sphere, on the
torus `|z₁| = r₁`, `|z₂| = r₂`; a torus knot or link is traced by letting `θ` and `ψ` be linear
functions of a parameter.

The file proves, for plain real functions and without any notion of link,

* the norm of a polar point and its membership in the unit sphere;
* when two polar points with the same radii coincide (angles agree modulo `2π`);
* smoothness in all parameters and the velocity of a curve of polar points;
* the arithmetic behind the injectivity of a curve with coprime winding numbers.
-/

open Real

namespace Knot

/-- The point of `ℝ⁴ = ℂ²` whose complex coordinates are `r₁ e^{iθ}` and `r₂ e^{iψ}`. -/
noncomputable def torusPoint (r₁ r₂ θ ψ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[r₁ * cos θ, r₁ * sin θ, r₂ * cos ψ, r₂ * sin ψ]

/-- Two real numbers have the same cosine and the same sine exactly when they differ by an integer
multiple of `2π`. -/
theorem cos_sin_eq_iff {θ θ' : ℝ} :
    (cos θ = cos θ' ∧ sin θ = sin θ') ↔ ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  constructor
  · rintro ⟨hc, hs⟩
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
  · rintro ⟨k, hk⟩
    have h : θ = θ' + k * (2 * π) := by linarith
    rw [h]
    exact ⟨cos_add_int_mul_two_pi _ _, sin_add_int_mul_two_pi _ _⟩

/-- If `a * u` and `b * u` are integer multiples of `2π` for coprime integers `a`, `b`, then `u`
is an integer multiple of `2π`. -/
theorem exists_int_mul_two_pi_of_isCoprime {a b : ℤ} (hab : IsCoprime a b) {u : ℝ}
    (ha : ∃ k : ℤ, (a : ℝ) * u = k * (2 * π)) (hb : ∃ l : ℤ, (b : ℝ) * u = l * (2 * π)) :
    ∃ m : ℤ, u = m * (2 * π) := by
  obtain ⟨x, y, hxy⟩ := hab
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨x * k + y * l, ?_⟩
  have h1 : ((x * a + y * b : ℤ) : ℝ) = 1 := by rw [hxy]; simp
  push_cast at h1 ⊢
  calc u = (x * a + y * b) * u := by rw [h1, one_mul]
    _ = x * (a * u) + y * (b * u) := by ring
    _ = (x * k + y * l) * (2 * π) := by rw [hk, hl]; ring

/-- Two points of `ℝ⁴` are equal when their four coordinates are. -/
theorem euclidean_four_ext_iff {x y : EuclideanSpace ℝ (Fin 4)} :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i <;> assumption

namespace torusPoint

variable (r₁ r₂ θ ψ : ℝ)

@[simp] theorem apply_zero : torusPoint r₁ r₂ θ ψ 0 = r₁ * cos θ := rfl

@[simp] theorem apply_one : torusPoint r₁ r₂ θ ψ 1 = r₁ * sin θ := rfl

@[simp] theorem apply_two : torusPoint r₁ r₂ θ ψ 2 = r₂ * cos ψ := rfl

@[simp] theorem apply_three : torusPoint r₁ r₂ θ ψ 3 = r₂ * sin ψ := rfl

/-- The squared norm of a polar point is the sum of the squares of its two radii. -/
theorem norm_sq : ‖torusPoint r₁ r₂ θ ψ‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, apply_zero, apply_one, apply_two, apply_three, Real.norm_eq_abs,
    sq_abs]
  nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq ψ]

variable {r₁ r₂}

/-- A polar point whose radii have squares adding up to one lies on the unit sphere. -/
theorem mem_sphere (h : r₁ ^ 2 + r₂ ^ 2 = 1) :
    torusPoint r₁ r₂ θ ψ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h1 := norm_sq r₁ r₂ θ ψ
  rw [h] at h1
  have h2 : (‖torusPoint r₁ r₂ θ ψ‖ - 1) * (‖torusPoint r₁ r₂ θ ψ‖ + 1) = 0 := by
    ring_nf; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith [norm_nonneg (torusPoint r₁ r₂ θ ψ)]

variable {θ ψ}

/-- A polar point is the origin only if both radii vanish. -/
theorem eq_zero_iff : torusPoint r₁ r₂ θ ψ = 0 ↔ r₁ = 0 ∧ r₂ = 0 := by
  constructor
  · intro h
    have h1 := norm_sq r₁ r₂ θ ψ
    rw [h, norm_zero] at h1
    constructor <;> nlinarith [sq_nonneg r₁, sq_nonneg r₂]
  · rintro ⟨rfl, rfl⟩
    rw [euclidean_four_ext_iff]
    simp

/-- Two polar points with the same radii coincide exactly when, in each complex line whose radius
is not zero, the two angles differ by an integer multiple of `2π`. -/
theorem eq_iff {θ' ψ' : ℝ} :
    torusPoint r₁ r₂ θ ψ = torusPoint r₁ r₂ θ' ψ' ↔
      (r₁ = 0 ∨ ∃ k : ℤ, θ - θ' = k * (2 * π)) ∧ (r₂ = 0 ∨ ∃ l : ℤ, ψ - ψ' = l * (2 * π)) := by
  rw [euclidean_four_ext_iff]
  simp only [apply_zero, apply_one, apply_two, apply_three, ← cos_sin_eq_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · by_cases hr : r₁ = 0
      · exact Or.inl hr
      · exact Or.inr ⟨mul_left_cancel₀ hr h0, mul_left_cancel₀ hr h1⟩
    · by_cases hr : r₂ = 0
      · exact Or.inl hr
      · exact Or.inr ⟨mul_left_cancel₀ hr h2, mul_left_cancel₀ hr h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases h1 with h | h
      · simp [h]
      · rw [h.1]
    · rcases h1 with h | h
      · simp [h]
      · rw [h.2]
    · rcases h2 with h | h
      · simp [h]
      · rw [h.1]
    · rcases h2 with h | h
      · simp [h]
      · rw [h.2]

/-- A polar point depends smoothly on its radii and angles. -/
theorem contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f₁ f₂ g₁ g₂ : X → ℝ} (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) (h₃ : ContDiff ℝ n g₁)
    (h₄ : ContDiff ℝ n g₂) : ContDiff ℝ n fun x => torusPoint (f₁ x) (f₂ x) (g₁ x) (g₂ x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h₁.mul (contDiff_cos.comp h₃)
  · exact h₁.mul (contDiff_sin.comp h₃)
  · exact h₂.mul (contDiff_cos.comp h₄)
  · exact h₂.mul (contDiff_sin.comp h₄)

/-- The velocity of the curve `s ↦ (r₁ e^{i f(s)}, r₂ e^{i g(s)})` with constant radii: it is the
polar point with radii `r₁ f'`, `r₂ g'` and both angles advanced by a quarter turn. -/
theorem hasDerivAt {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => torusPoint r₁ r₂ (f s) (g s))
      (torusPoint (r₁ * f') (r₂ * g') (f t + π / 2) (g t + π / 2)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa [cos_add_pi_div_two, mul_assoc, mul_comm, mul_left_comm] using (hf.cos.const_mul r₁)
  · simpa [sin_add_pi_div_two, mul_assoc, mul_comm, mul_left_comm] using (hf.sin.const_mul r₁)
  · simpa [cos_add_pi_div_two, mul_assoc, mul_comm, mul_left_comm] using (hg.cos.const_mul r₂)
  · simpa [sin_add_pi_div_two, mul_assoc, mul_comm, mul_left_comm] using (hg.sin.const_mul r₂)

/-- The velocity of a curve of polar points with constant radii does not vanish as soon as one of
the two angles moves in a complex line of non-zero radius. -/
theorem deriv_ne_zero {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (h : r₁ * f' ≠ 0 ∨ r₂ * g' ≠ 0) : deriv (fun s => torusPoint r₁ r₂ (f s) (g s)) t ≠ 0 := by
  rw [(hasDerivAt hf hg).deriv, Ne, eq_zero_iff]
  tauto

/-- Adding integer multiples of `2π` to the angles does not move a polar point. -/
theorem add_int_mul_two_pi (r₁ r₂ θ ψ : ℝ) (k l : ℤ) :
    torusPoint r₁ r₂ (θ + k * (2 * π)) (ψ + l * (2 * π)) = torusPoint r₁ r₂ θ ψ := by
  rw [eq_iff]
  exact ⟨Or.inr ⟨k, by ring⟩, Or.inr ⟨l, by ring⟩⟩

end torusPoint

end Knot
