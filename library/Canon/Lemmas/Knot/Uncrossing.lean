/-
Rotations about the first coordinate axis by an angle that depends on the first coordinate, and
the rotation of this kind that flattens two arcs which cross.
-/
import Canon.Lemmas.Knot.BallTangleCurves

/-!
# Flattening a crossing

A whirl rotates every plane perpendicular to the first coordinate axis about that axis, by an
angle that depends on the plane; it is given by the cosine and the sine of the angle as functions
of the first coordinate. A whirl keeps the distance from the origin, so it is a diffeomorphism of
every ball about the origin. The two bridges of a crossing, the arcs `bridge h (-3)` and
`bridge (-h) 3`, lie at every height on one line through the axis; the whirl `uncross h` turns
these lines into the plane of the first two coordinates and so flattens the crossing.
-/

open Set Metric
open scoped ContDiff

namespace Knot.BallCurve

/-! ### Whirls -/

/-- The whirl with cosine `c` and sine `σ`: the point `x` with first coordinate `a` is rotated
about the first coordinate axis by the matrix with rows `(c a, σ a)` and `(-σ a, c a)`. -/
noncomputable def whirl (c σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (x 0) (c (x 0) * x 1 + σ (x 0) * x 2) (-(σ (x 0) * x 1) + c (x 0) * x 2)

/-- A whirl with smooth cosine and sine is smooth. -/
theorem contDiff_whirl {c σ : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (whirl c σ) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_vec (hp 0) (((hc.comp (hp 0)).mul (hp 1)).add ((hσ.comp (hp 0)).mul (hp 2)))
    (((hσ.comp (hp 0)).mul (hp 1)).neg.add ((hc.comp (hp 0)).mul (hp 2)))

/-- A whirl keeps the distance from the origin. -/
theorem norm_whirl {c σ : ℝ → ℝ} (h : ∀ a, c a ^ 2 + σ a ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖whirl c σ x‖ = ‖x‖ := by
  have h2 : ‖whirl c σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [whirl, norm_sq_vec]
    conv_rhs => rw [eq_vec x, norm_sq_vec]
    linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * h (x 0)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A whirl is undone by the whirl with the opposite sine. -/
theorem whirl_neg_whirl {c σ : ℝ → ℝ} (h : ∀ a, c a ^ 2 + σ a ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : whirl c (fun a => -σ a) (whirl c σ x) = x := by
  conv_rhs => rw [eq_vec x]
  rw [whirl]
  simp only [whirl, vec_apply_zero, vec_apply_one, vec_apply_two]
  rw [vec_eq_iff]
  exact ⟨rfl, by linear_combination (x 1) * h (x 0), by linear_combination (x 2) * h (x 0)⟩

/-! ### The whirl that flattens a crossing -/

/-- The distance from the first coordinate axis of the points of the bridges of height `±1` and
slope `±3` over the point `4 s` of the axis. -/
noncomputable def crossNorm (s : ℝ) : ℝ :=
  Real.sqrt (9 * s ^ 2 + (1 - s ^ 2) ^ 2)

/-- The bridges of a crossing do not meet the first coordinate axis. -/
theorem crossNorm_sq_pos (s : ℝ) : 0 < 9 * s ^ 2 + (1 - s ^ 2) ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · norm_num
  · positivity

/-- The bridges of a crossing do not meet the first coordinate axis. -/
theorem crossNorm_pos (s : ℝ) : 0 < crossNorm s :=
  Real.sqrt_pos.2 (crossNorm_sq_pos s)

/-- The square of the distance of the bridges from the axis. -/
theorem crossNorm_sq (s : ℝ) : crossNorm s ^ 2 = 9 * s ^ 2 + (1 - s ^ 2) ^ 2 :=
  Real.sq_sqrt (crossNorm_sq_pos s).le

/-- The distance of the bridges from the axis is a smooth function. -/
theorem contDiff_crossNorm : ContDiff ℝ ∞ crossNorm := by
  unfold crossNorm
  exact ContDiff.sqrt (by fun_prop) fun s => (crossNorm_sq_pos s).ne'

/-- The whirl that flattens the crossing of height `h`: over the point `4 s` of the first
coordinate axis it turns the line through the points `(-3 s, h (1 - s²))` and
`(3 s, -h (1 - s²))` of the two bridges into the second coordinate axis. -/
noncomputable def uncross (h : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  whirl (fun a => -(3 * (a / 4)) / crossNorm (a / 4))
    (fun a => h * (1 - (a / 4) ^ 2) / crossNorm (a / 4))

/-- The cosine and the sine of the whirl `uncross h` are those of an angle when `h = ±1`. -/
theorem uncross_sq_add_sq {h : ℝ} (hh : h ^ 2 = 1) (a : ℝ) :
    (-(3 * (a / 4)) / crossNorm (a / 4)) ^ 2 + (h * (1 - (a / 4) ^ 2) / crossNorm (a / 4)) ^ 2 =
      1 := by
  have hN := crossNorm_sq (a / 4)
  have hp := crossNorm_pos (a / 4)
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_pos hp 2).ne', hN]
  linear_combination (1 - (a / 4) ^ 2) ^ 2 * hh

/-- The whirl `uncross h` is smooth. -/
theorem contDiff_uncross (h : ℝ) : ContDiff ℝ ∞ (uncross h) := by
  have hd : ContDiff ℝ ∞ fun a : ℝ => crossNorm (a / 4) :=
    contDiff_crossNorm.comp (by fun_prop)
  have hne : ∀ a : ℝ, crossNorm (a / 4) ≠ 0 := fun a => (crossNorm_pos _).ne'
  exact contDiff_whirl (ContDiff.div (by fun_prop) hd hne) (ContDiff.div (by fun_prop) hd hne)

/-- The whirl `uncross h` keeps the distance from the origin when `h = ±1`. -/
theorem norm_uncross {h : ℝ} (hh : h ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖uncross h x‖ = ‖x‖ :=
  norm_whirl (uncross_sq_add_sq hh) x

/-- The whirl `uncross (-h)` with the opposite sine undoes `uncross h`. -/
theorem uncross_neg_uncross {h : ℝ} (hh : h ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 3)) :
    uncross (-h) (uncross h x) = x := by
  have e : uncross (-h) = whirl (fun a => -(3 * (a / 4)) / crossNorm (a / 4))
      (fun a => -(h * (1 - (a / 4) ^ 2) / crossNorm (a / 4))) := by
    unfold uncross
    congr 1
    funext a
    ring
  rw [e]
  exact whirl_neg_whirl (uncross_sq_add_sq hh) x

/-- The whirl `uncross h` moves the upper bridge of the crossing of height `h` into the plane of
the first two coordinates. -/
theorem uncross_bridge (h t : ℝ) : uncross h (bridge h (-3) t) 2 = 0 := by
  have hp := crossNorm_pos ((4 * (2 * t - 1)) / 4)
  simp only [uncross, whirl, bridge, vec_apply_zero, vec_apply_one, vec_apply_two]
  field_simp
  ring

/-- The whirl `uncross h` moves the lower bridge of the crossing of height `h` into the plane of
the first two coordinates. -/
theorem uncross_bridge_neg (h t : ℝ) : uncross h (bridge (-h) 3 t) 2 = 0 := by
  have hp := crossNorm_pos ((4 * (2 * t - 1)) / 4)
  simp only [uncross, whirl, bridge, vec_apply_zero, vec_apply_one, vec_apply_two]
  field_simp
  ring

end Knot.BallCurve
