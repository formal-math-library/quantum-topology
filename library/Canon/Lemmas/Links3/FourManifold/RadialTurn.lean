/-
Diffeomorphisms of four-space that turn the spheres about a line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Turning spheres about a line

In four-space with the coordinates `((t, u, v), r)` the spheres about the points of the `t`-axis are
turned through an angle that depends on `t`, about an axis that depends on the radius: small spheres
about the `u`-axis, large ones about the `r`-axis.  This is a diffeomorphism, with which Whitney
discs are twisted.

## Main definitions and results

* `Published3.FourManifold.radialTurn α δ`: the turn through the angles `α`.
* `Published3.FourManifold.radialTurnDiffeomorph`: it is a diffeomorphism.
* `Published3.FourManifold.turnAngle j`: an angle that runs through `j` turns.
-/

open Real
open scoped ContDiff Manifold

noncomputable section

namespace Published3.FourManifold

/-- The turn of the plane through the angle `θ`. -/
def planeTurn (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos θ * p.1 - sin θ * p.2, sin θ * p.1 + cos θ * p.2)

theorem planeTurn_zero (p : ℝ × ℝ) : planeTurn 0 p = p := by simp [planeTurn]

/-- Turns of the plane add up. -/
theorem planeTurn_planeTurn (θ η : ℝ) (p : ℝ × ℝ) :
    planeTurn θ (planeTurn η p) = planeTurn (θ + η) p := by
  simp only [planeTurn, cos_add, sin_add]
  exact Prod.ext (by ring) (by ring)

/-- A turn of the plane keeps the length. -/
theorem sq_planeTurn (θ : ℝ) (p : ℝ × ℝ) :
    (planeTurn θ p).1 ^ 2 + (planeTurn θ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp only [planeTurn]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * sin_sq_add_cos_sq θ

/-- The turn of three-space through `α` about the axis `(sin φ, cos φ, 0)`: the second axis, tilted
through `φ` towards the first. -/
def axisTurn (φ α : ℝ) (y : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (planeTurn (-φ) ((planeTurn (-α) ((planeTurn φ y.1).1, y.2)).1, (planeTurn φ y.1).2),
    (planeTurn (-α) ((planeTurn φ y.1).1, y.2)).2)

/-- The turn through the opposite angle is the inverse. -/
theorem axisTurn_neg_axisTurn (φ α : ℝ) (y : (ℝ × ℝ) × ℝ) :
    axisTurn φ (-α) (axisTurn φ α y) = y := by
  simp only [axisTurn, planeTurn_planeTurn, add_neg_cancel, planeTurn_zero, neg_neg, Prod.mk.eta,
    neg_add_cancel]

/-- The turn keeps the length. -/
theorem sq_axisTurn (φ α : ℝ) (y : (ℝ × ℝ) × ℝ) :
    (axisTurn φ α y).1.1 ^ 2 + (axisTurn φ α y).1.2 ^ 2 + (axisTurn φ α y).2 ^ 2 =
      y.1.1 ^ 2 + y.1.2 ^ 2 + y.2 ^ 2 := by
  have h1 := sq_planeTurn φ y.1
  have h2 := sq_planeTurn (-α) ((planeTurn φ y.1).1, y.2)
  have h3 := sq_planeTurn (-φ)
    ((planeTurn (-α) ((planeTurn φ y.1).1, y.2)).1, (planeTurn φ y.1).2)
  simp only [axisTurn] at h1 h2 h3 ⊢
  linarith

/-- The tilt of the axis at the square `s` of the radius. -/
def radialTilt (δ s : ℝ) : ℝ := π / 2 * smoothTransition (2 * s / δ ^ 2 - 1)

/-- The turn of four-space through the angle `α t` at the point `t` of the first axis. -/
def radialTurn (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  let y := axisTurn (radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2)) (α z.1.1)
    ((z.2, z.1.2.1), z.1.2.2)
  ((z.1.1, y.1.2, y.2), y.1.1)

variable {α : ℝ → ℝ} {δ : ℝ}

/-- The turn through the opposite angles is the inverse. -/
theorem radialTurn_neg_radialTurn (α : ℝ → ℝ) (δ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) :
    radialTurn (fun t => -α t) δ (radialTurn α δ z) = z := by
  simp only [radialTurn, sq_axisTurn, Prod.mk.eta, axisTurn_neg_axisTurn]

/-- The turn is smooth. -/
theorem contDiff_radialTurn (hα : ContDiff ℝ ∞ α) (δ : ℝ) : ContDiff ℝ ∞ (radialTurn α δ) := by
  have h := smoothTransition.contDiff (n := ⊤)
  have hφ : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ =>
      radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) :=
    contDiff_const.mul (h.comp (by fun_prop))
  have hα' : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => α z.1.1 := hα.comp (by fun_prop)
  unfold radialTurn axisTurn planeTurn
  fun_prop

/-- The turn as a diffeomorphism. -/
def radialTurnDiffeomorph (hα : ContDiff ℝ ∞ α) (δ : ℝ) :
    ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) where
  toFun := radialTurn α δ
  invFun := radialTurn (fun t => -α t) δ
  left_inv := radialTurn_neg_radialTurn α δ
  right_inv z := by simpa using radialTurn_neg_radialTurn (fun t => -α t) δ z
  contMDiff_toFun := (contDiff_radialTurn hα δ).contMDiff
  contMDiff_invFun := (contDiff_radialTurn hα.neg δ).contMDiff

/-- If the angle is a whole number of turns, nothing happens. -/
theorem radialTurn_of_eq {z : (ℝ × ℝ × ℝ) × ℝ} {k : ℤ} (h : α z.1.1 = k * (2 * π)) :
    radialTurn α δ z = z := by
  have h1 : ∀ p : ℝ × ℝ, planeTurn (-(k * (2 * π))) p = p := fun p => by
    simp [planeTurn, cos_int_mul_two_pi, show sin (k * (2 * π)) = 0 by
      simpa using sin_add_int_mul_two_pi 0 k]
  simp only [radialTurn, axisTurn, h, h1, planeTurn_planeTurn, neg_add_cancel, Prod.mk.eta,
    planeTurn_zero]

/-- An injective map is injective on the half-plane `u = v = 0`, `r ≤ 0`. -/
theorem injOn_disc {X : Type*} {T : (ℝ × ℝ × ℝ) × ℝ → X} (hT : Function.Injective T) :
    Set.InjOn (fun z : ℝ × ℝ => T ((z.1, 0, 0), z.2)) {z | z.2 ≤ 0} := fun z _ w _ h => by
  have h1 := hT h
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1.1 h1.2

/-- Near the first axis the plane `v = 0`, `r = 0` is fixed, and no other point goes to it. -/
theorem radialTurn_eq_iff {z : (ℝ × ℝ × ℝ) × ℝ}
    (h : z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2 < δ ^ 2 / 2) (s u : ℝ) :
    radialTurn α δ z = ((s, u, 0), 0) ↔ z = ((s, u, 0), 0) := by
  have hδ : 0 < δ ^ 2 := by nlinarith [sq_nonneg z.2, sq_nonneg z.1.2.1, sq_nonneg z.1.2.2]
  have hφ : radialTilt δ (z.2 ^ 2 + z.1.2.1 ^ 2 + z.1.2.2 ^ 2) = 0 := by
    rw [radialTilt, smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, div_le_one hδ]
    linarith
  obtain ⟨⟨t, u', v⟩, r⟩ := z
  simp only [radialTurn, hφ, axisTurn, neg_zero, planeTurn_zero, Prod.mk.injEq]
  have h1 := sq_planeTurn (-α t) (r, v)
  constructor
  · rintro ⟨⟨h2, h3, h4⟩, h5⟩
    rw [h4, h5] at h1
    simp only at h1
    exact ⟨⟨h2, h3, by nlinarith [sq_nonneg r, sq_nonneg v]⟩,
      by nlinarith [sq_nonneg r, sq_nonneg v]⟩
  · rintro ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    simp [planeTurn]

/-- Far from the first axis the spheres are turned about the last one. -/
theorem radialTurn_of_le {t u v r : ℝ} (hδ : 0 < δ) (hr : r ≤ -δ) :
    radialTurn α δ ((t, u, v), r) =
      ((t, cos (α t) * u - sin (α t) * v, sin (α t) * u + cos (α t) * v), r) := by
  have hφ : radialTilt δ (r ^ 2 + u ^ 2 + v ^ 2) = π / 2 := by
    rw [radialTilt, smoothTransition.one_of_one_le, mul_one]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg u, sq_nonneg v]
  simp only [radialTurn, hφ, axisTurn, planeTurn, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_ <;> simp only <;> ring

/-- The map that turns all planes parallel to the `(u, v)`-plane. -/
def normalTurn (α : ℝ → ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  ((z.1.1, planeTurn (α z.1.1) z.1.2), z.2)

/-- It is smooth. -/
theorem contDiff_normalTurn (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (normalTurn α) := by
  have hα' : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × ℝ => α z.1.1 := hα.comp (by fun_prop)
  unfold normalTurn planeTurn
  fun_prop

/-- It is a diffeomorphism. -/
def normalTurnDiffeomorph (hα : ContDiff ℝ ∞ α) : ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ × ℝ) × ℝ) where
  toFun := normalTurn α
  invFun := normalTurn fun t => -α t
  left_inv z := by simp [normalTurn, planeTurn_planeTurn, planeTurn_zero]
  right_inv z := by simp [normalTurn, planeTurn_planeTurn, planeTurn_zero]
  contMDiff_toFun := (contDiff_normalTurn hα).contMDiff
  contMDiff_invFun := (contDiff_normalTurn hα.neg).contMDiff

/-- An angle that runs through `j` turns over the interval from `-1 / 4` to `1 / 4`. -/
def turnAngle (j : ℤ) (t : ℝ) : ℝ := 2 * π * j * smoothTransition (2 * t + 1 / 2)

/-- The angle is smooth. -/
theorem contDiff_turnAngle (j : ℤ) : ContDiff ℝ ∞ (turnAngle j) :=
  contDiff_const.mul ((smoothTransition.contDiff (n := ⊤)).comp (by fun_prop))

/-- Before the interval there is no turn. -/
theorem turnAngle_of_le (j : ℤ) {t : ℝ} (ht : t ≤ -(1 / 4)) : turnAngle j t = 0 := by
  rw [turnAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- After the interval there are `j` turns. -/
theorem turnAngle_of_ge (j : ℤ) {t : ℝ} (ht : 1 / 4 ≤ t) : turnAngle j t = 2 * π * j := by
  rw [turnAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

end Published3.FourManifold
