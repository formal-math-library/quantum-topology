/-
The holonomy around the axis of a hyperbolic cone: polar coordinates and the rotation.
-/
import Canon.Lemmas.Hyperbolic.ConeModel
import Canon.Lemmas.Hyperbolic.MoebiusAction

/-!
# The holonomy around the singular axis of a hyperbolic cone

Off its axis the model cone of cone angle `α` is locally isometric to hyperbolic 3-space: in
polar coordinates `(r, θ, ζ)` about the axis, with the angle `θ` counted modulo `α`, a sector of
the cone is carried isometrically to the sector of hyperbolic space with the same cylindrical
coordinates about the vertical geodesic. Going once around the axis adds `α` to the angle, and
on hyperbolic space this is the rotation through `α` about the vertical geodesic, the Möbius
transformation of the diagonal matrix with entries `exp (iα/2)` and `exp (-iα/2)`. So the
hyperbolic structure on the complement of the axis has that rotation as the holonomy of a loop
around the axis.

## Main statements

* `Hyperbolic.ConeModel.conePolar`: the point of the model cone with given polar coordinates;
  `conePolar_add`: it does not change when the cone angle is added to the angle.
* `Hyperbolic.ConeModel.rawDist_conePolar`: in polar coordinates the distance of the cone is the
  hyperbolic distance of the points with the same cylindrical coordinates, for two points whose
  angles differ by at most `π` and at most half the cone angle.
* `Hyperbolic.ConeModel.axisRotation`: the diagonal matrix of the rotation through `α`;
  `moebius_axisRotation_fermiPolar`: it adds `α` to the angle of cylindrical coordinates.
* `Hyperbolic.ConeModel.HasConeChart.exists_polar`: polar coordinates about a singular point of
  a cone manifold.
-/

open Real ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

namespace ConeModel

/-- The point of the model cone of cone angle `α` with polar coordinates `(r, θ, ζ)`: it lies at
the distance `r` from the axis, at the angle `θ` about the axis, counted modulo `α`, and at the
height `ζ` along the axis. -/
def conePolar (α r θ ζ : ℝ) : ℂ × ℝ :=
  ((r : ℂ) * Complex.exp (((2 * π * θ / α : ℝ) : ℂ) * Complex.I), ζ)

/-- The height of the point with polar coordinates `(r, θ, ζ)` is `ζ`. -/
theorem conePolar_snd (α r θ ζ : ℝ) : (conePolar α r θ ζ).2 = ζ :=
  rfl

/-- The distance from the axis of the point with polar coordinates `(r, θ, ζ)` is `r`. -/
theorem norm_conePolar_fst (α : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ ζ : ℝ) :
    ‖(conePolar α r θ ζ).1‖ = r := by
  rw [conePolar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]

/-- The point with polar coordinates `(r, θ, ζ)` lies on the axis exactly when `r = 0`. -/
theorem conePolar_fst_eq_zero_iff (α r θ ζ : ℝ) : (conePolar α r θ ζ).1 = 0 ↔ r = 0 := by
  rw [conePolar, mul_eq_zero, Complex.ofReal_eq_zero]
  exact or_iff_left (Complex.exp_ne_zero _)

/-- Adding the cone angle to the angle gives the same point of the cone. -/
theorem conePolar_add {α : ℝ} (hα : α ≠ 0) (r θ ζ : ℝ) :
    conePolar α r (θ + α) ζ = conePolar α r θ ζ := by
  unfold conePolar
  have h : (2 * π * (θ + α) / α : ℝ) = 2 * π * θ / α + 2 * π := by
    field_simp
  rw [h]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Every point of `ℂ × ℝ` has polar coordinates in the model cone, with a non-negative distance
from the axis. -/
theorem exists_conePolar_eq {α : ℝ} (hα : 0 < α) (c : ℂ × ℝ) :
    ∃ θ : ℝ, conePolar α ‖c.1‖ θ c.2 = c := by
  refine ⟨α / (2 * π) * Complex.arg c.1, ?_⟩
  unfold conePolar
  have h : (2 * π * (α / (2 * π) * Complex.arg c.1) / α : ℝ) = Complex.arg c.1 := by
    have hπ := pi_pos
    field_simp
  rw [h, Complex.norm_mul_exp_arg_mul_I]

/-- The absolute value of the argument of a positive multiple of `exp (iφ)` is `|φ|`, for
`|φ| ≤ π`. -/
theorem abs_arg_ofReal_mul_exp {ρ : ℝ} (hρ : 0 < ρ) {φ : ℝ} (hφ : |φ| ≤ π) :
    |Complex.arg ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))| = |φ| := by
  rcases eq_or_lt_of_le (neg_le_of_abs_le hφ) with h | h
  · have hφ' : φ = -π := by linarith
    rw [hφ', Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi, Complex.sin_pi]
    have e : (ρ : ℂ) * (-1 + -0 * Complex.I) = ((-ρ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.arg_ofReal_of_neg (by linarith), abs_neg]
  · rw [Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hρ ⟨h, le_of_abs_le hφ⟩]

/-- In polar coordinates the distance of the model cone is the hyperbolic distance of the points
with the same cylindrical coordinates about the vertical geodesic, for two points whose angles
differ by at most `π` and by at most half the cone angle: a sector of the cone off its axis is
isometric to a sector of hyperbolic space. -/
theorem rawDist_conePolar {α : ℝ} (hα : 0 < α) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {θ θ' : ℝ} (h : |θ - θ'| ≤ α / 2) (hπ : |θ - θ'| ≤ π) (ζ ζ' : ℝ) :
    rawDist α (conePolar α r θ ζ) (conePolar α r' θ' ζ') =
      dist (fermiPolar r θ ζ) (fermiPolar r' θ' ζ') := by
  rw [dist_fermiPolar]
  unfold rawDist coshDist
  rw [norm_conePolar_fst α hr, norm_conePolar_fst α hr', conePolar_snd, conePolar_snd]
  congr 1
  rcases eq_or_lt_of_le hr with h0 | h0
  · unfold cylCosh
    rw [← h0]
    simp
  rcases eq_or_lt_of_le hr' with h0' | h0'
  · unfold cylCosh
    rw [← h0']
    simp
  have hφ : |2 * π * (θ - θ') / α| ≤ π := by
    rw [abs_div, abs_mul, abs_of_pos hα, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      div_le_iff₀ hα]
    nlinarith [pi_pos]
  have hprod : (conePolar α r θ ζ).1 * conj (conePolar α r' θ' ζ').1 =
      ((r * r' : ℝ) : ℂ) * Complex.exp (((2 * π * (θ - θ') / α : ℝ) : ℂ) * Complex.I) := by
    unfold conePolar
    simp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have e : (2 * π * (θ - θ') / α : ℝ) = 2 * π * θ / α - 2 * π * θ' / α := by ring
    rw [e]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    have hne := Complex.exp_ne_zero (2 * (π : ℂ) * θ' / α * Complex.I)
    have e2 : Complex.exp (2 * (π : ℂ) * θ' / α * -Complex.I) =
        (Complex.exp (2 * (π : ℂ) * θ' / α * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [e2]
    field_simp
  have hangle : angle α (conePolar α r θ ζ).1 (conePolar α r' θ' ζ').1 = |θ - θ'| := by
    unfold angle
    rw [hprod, abs_arg_ofReal_mul_exp (mul_pos h0 h0') hφ, abs_div, abs_mul, abs_of_pos hα,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have e : α / (2 * π) * (2 * π * |θ - θ'| / α) = |θ - θ'| := by
      have hπ' := pi_pos
      field_simp
    rw [e, min_eq_left hπ]
  rw [hangle]
  unfold cylCosh
  rw [cos_abs]

/-- The diagonal matrix with entries `exp (iα/2)` and `exp (-iα/2)`: its Möbius transformation is
the rotation through the angle `α` about the vertical geodesic of the upper half-space. -/
def axisRotation (α : ℝ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I), 0;
      0, Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I))], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]⟩

/-- The entries of the matrix of the rotation through `α`. -/
theorem coe_axisRotation (α : ℝ) :
    (axisRotation α : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I), 0;
        0, Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I))] :=
  rfl

/-- The rotation through `α` about the vertical geodesic adds `α` to the angle of the cylindrical
coordinates. -/
theorem moebius_axisRotation_fermiPolar (α r θ ζ : ℝ) :
    moebius (axisRotation α) (fermiPolar r θ ζ) = fermiPolar r (θ + α) ζ := by
  rw [moebius_apply]
  have h00 : (axisRotation α) 0 0 = Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) := rfl
  have h01 : (axisRotation α) 0 1 = 0 := rfl
  have h10 : (axisRotation α) 1 0 = 0 := rfl
  have h11 : (axisRotation α) 1 1 = Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I)) := rfl
  have hn : Complex.normSq (Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  have hd : UpperHalfSpace.denom (axisRotation α) (fermiPolar r θ ζ) = 1 := by
    unfold UpperHalfSpace.denom
    rw [h10, h11, zero_mul, zero_add, map_zero, zero_mul, add_zero, hn]
  apply UpperHalfSpace.ext
  · rw [UpperHalfSpace.smul_z, hd, h00, h01, h10, h11, fermiPolar_z, fermiPolar_z]
    simp only [zero_mul, zero_add, add_zero, map_zero, mul_zero, Complex.ofReal_one, div_one]
    rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have e : ((θ + α : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + ((α / 2 : ℝ) : ℂ) * Complex.I +
          -(((α / 2 : ℝ) : ℂ) * -Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_add]
    ring
  · rw [UpperHalfSpace.smul_t, hd, div_one, fermiPolar_t, fermiPolar_t]

/-- **Polar coordinates about a singular point of a cone manifold.** Let `y` be a point of the
singular locus `Sing` that is the centre of a ball of radius `ε` isometric to a ball about an
axis point of the model cone of cone angle `α`. Then there is a family of points `γ r θ ζ`, for
`0 ≤ r` and `cosh ζ * cosh r < cosh ε`, with `γ 0 0 0 = y`, which fills the ball, lies on `Sing`
exactly for `r = 0`, does not change when `α` is added to the angle `θ`, and is locally
isometric to hyperbolic space off the singular locus: the distance of two of its points whose
angles differ by at most `π` and at most `α / 2` is the hyperbolic distance of the points with
the same cylindrical coordinates about the vertical geodesic. -/
theorem HasConeChart.exists_polar {Y : Type*} [MetricSpace Y] {Sing : Set Y} {α : ℝ}
    (hα : 0 < α) {y : Y} (hy : y ∈ Sing) (h : HasConeChart Y Sing α y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → ℝ → ℝ → Y, γ 0 0 0 = y ∧
      (∀ r θ ζ : ℝ, 0 ≤ r → cosh ζ * cosh r < cosh ε →
        dist (γ r θ ζ) y < ε ∧ (γ r θ ζ ∈ Sing ↔ r = 0)) ∧
      (∀ r θ ζ : ℝ, γ r (θ + α) ζ = γ r θ ζ) ∧
      (∀ x : Y, dist x y < ε →
        ∃ r θ ζ : ℝ, 0 ≤ r ∧ cosh ζ * cosh r < cosh ε ∧ γ r θ ζ = x) ∧
      ∀ r θ ζ r' θ' ζ' : ℝ, 0 ≤ r → 0 ≤ r' → cosh ζ * cosh r < cosh ε →
        cosh ζ' * cosh r' < cosh ε → |θ - θ'| ≤ α / 2 → |θ - θ'| ≤ π →
        dist (γ r θ ζ) (γ r' θ' ζ') = dist (fermiPolar r θ ζ) (fermiPolar r' θ' ζ') := by
  obtain ⟨ε, hε, ψ, hSing, hiso, himg⟩ := h
  have hyb : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
  have hψy : ψ y = ((0 : ℂ), (ψ y).2) := Prod.ext ((hSing y hyb).2 hy) rfl
  set ζ₀ : ℝ := (ψ y).2 with hζ₀
  -- the cone point with polar coordinates `(r, θ, ζ)` about `ψ y`
  set c : ℝ → ℝ → ℝ → ℂ × ℝ := fun r θ ζ => conePolar α r θ (ζ₀ + ζ) with hc
  have hdist : ∀ r θ ζ : ℝ, 0 ≤ r → rawDist α (ψ y) (c r θ ζ) = arcosh (cosh ζ * cosh r) := by
    intro r θ ζ hr
    rw [rawDist_comm, hψy, rawDist, coshDist_axis_right, hc]
    simp only
    rw [conePolar_snd, norm_conePolar_fst α hr, add_sub_cancel_left]
  have hlt : ∀ r θ ζ : ℝ, 0 ≤ r → cosh ζ * cosh r < cosh ε →
      rawDist α (ψ y) (c r θ ζ) < ε := by
    intro r θ ζ hr hlt
    rw [hdist r θ ζ hr]
    have h1 : (1 : ℝ) ≤ cosh ζ * cosh r := by
      nlinarith [one_le_cosh ζ, one_le_cosh r]
    by_contra hcon
    have h2 : cosh ε ≤ cosh (arcosh (cosh ζ * cosh r)) :=
      cosh_le_cosh.2 (by rw [abs_of_pos hε, abs_of_nonneg (arcosh_nonneg h1)]; linarith)
    rw [cosh_arcosh h1] at h2
    linarith
  have hex : ∀ r θ ζ : ℝ, 0 ≤ r → cosh ζ * cosh r < cosh ε →
      ∃ a ∈ Metric.ball y ε, ψ a = c r θ ζ := by
    intro r θ ζ hr hl
    have hmem : c r θ ζ ∈ ψ '' Metric.ball y ε := by
      rw [himg]
      exact hlt r θ ζ hr hl
    obtain ⟨a, ha, hae⟩ := hmem
    exact ⟨a, ha, hae⟩
  classical
  set γ : ℝ → ℝ → ℝ → Y := fun r θ ζ =>
    if hh : ∃ a ∈ Metric.ball y ε, ψ a = c r θ ζ then hh.choose else y with hγ
  have hγmem : ∀ r θ ζ : ℝ, 0 ≤ r → cosh ζ * cosh r < cosh ε →
      γ r θ ζ ∈ Metric.ball y ε ∧ ψ (γ r θ ζ) = c r θ ζ := by
    intro r θ ζ hr hl
    have hh := hex r θ ζ hr hl
    simp only [hγ, dif_pos hh]
    exact hh.choose_spec
  have hinj : ∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, ψ a = ψ b → a = b := by
    intro a ha b hb hab
    have h1 := hiso a ha b hb
    rw [hab, rawDist_self] at h1
    exact dist_eq_zero.1 h1.symm
  have h00 : (1 : ℝ) < cosh ε := one_lt_cosh.2 hε.ne'
  refine ⟨ε, hε, γ, ?_, ?_, ?_, ?_, ?_⟩
  · -- the centre
    have h1 := hγmem 0 0 0 le_rfl (by simpa using h00)
    refine hinj _ h1.1 _ hyb ?_
    rw [h1.2, hc, hψy]
    simp only
    unfold conePolar
    simp
  · intro r θ ζ hr hl
    obtain ⟨h1, h2⟩ := hγmem r θ ζ hr hl
    refine ⟨h1, ?_⟩
    rw [← hSing _ h1, h2, hc]
    exact conePolar_fst_eq_zero_iff α r θ (ζ₀ + ζ)
  · intro r θ ζ
    have e : c r (θ + α) ζ = c r θ ζ := conePolar_add hα.ne' r θ (ζ₀ + ζ)
    simp only [hγ, e]
  · intro x hx
    have hxb : x ∈ Metric.ball y ε := hx
    obtain ⟨θ, hθ⟩ := exists_conePolar_eq hα (ψ x)
    have hr : (0 : ℝ) ≤ ‖(ψ x).1‖ := norm_nonneg _
    have hcx : c ‖(ψ x).1‖ θ ((ψ x).2 - ζ₀) = ψ x := by
      rw [hc]
      simp only
      rw [add_sub_cancel, hθ]
    have hd : rawDist α (ψ y) (ψ x) < ε := by
      rw [hiso y hyb x hxb, dist_comm]
      exact hx
    have hl : cosh ((ψ x).2 - ζ₀) * cosh ‖(ψ x).1‖ < cosh ε := by
      rw [← hcx, hdist _ θ _ hr] at hd
      have h1 : (1 : ℝ) ≤ cosh ((ψ x).2 - ζ₀) * cosh ‖(ψ x).1‖ := by
        nlinarith [one_le_cosh ((ψ x).2 - ζ₀), one_le_cosh ‖(ψ x).1‖]
      have h2 : cosh (arcosh (cosh ((ψ x).2 - ζ₀) * cosh ‖(ψ x).1‖)) < cosh ε :=
        cosh_lt_cosh.2 (by rw [abs_of_nonneg (arcosh_nonneg h1), abs_of_pos hε]; exact hd)
      rwa [cosh_arcosh h1] at h2
    obtain ⟨h1, h2⟩ := hγmem _ θ _ hr hl
    exact ⟨_, θ, _, hr, hl, hinj _ h1 _ hxb (h2.trans hcx)⟩
  · intro r θ ζ r' θ' ζ' hr hr' hl hl' hθ hθπ
    obtain ⟨h1, h2⟩ := hγmem r θ ζ hr hl
    obtain ⟨h1', h2'⟩ := hγmem r' θ' ζ' hr' hl'
    rw [← hiso _ h1 _ h1', h2, h2', hc]
    simp only
    rw [rawDist_conePolar hα hr hr' hθ hθπ, dist_fermiPolar, dist_fermiPolar]
    congr 2
    ring

end ConeModel

end Hyperbolic
