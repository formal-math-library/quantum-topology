/-
The last coordinate of the 3-sphere along a link of `ℝ³ ⊂ S³`, and the case of an ellipse.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The last coordinate of the 3-sphere along a link of `ℝ³`

On `ℝ³ ⊂ S³` the last coordinate is `(‖x‖² - 1) / (‖x‖² + 1)`, an increasing function of the
distance from the origin.  So its critical points along a link of `ℝ³` are those of the square of
this distance, and they are non-degenerate together.

## Main results

* `Published3.LastCoordinate.deriv_eq_zero_iff`,
  `Published3.LastCoordinate.deriv_deriv_eq_zero_iff`: the comparison of the critical points.
* `Published3.LastCoordinate.exists_ellipse`: the ellipse `(c + a cos t, sin t, 0)` as a knot, with
  the derivatives of the square of the distance along it.
-/

open scoped Manifold ContDiff
open Metric

namespace Published3.LastCoordinate

variable {n : ℕ}

/-- On `ℝ³ ⊂ S³` the last coordinate is `(‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem stereoInv_apply_three (x : EuclideanSpace ℝ (Fin 3)) :
    (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  simp [Knot.stereoInv_apply]

/-- The derivative of `(q - 1) / (q + 1)` is `2 q' / (q + 1)²`. -/
theorem hasDerivAt_ratio {q : ℝ → ℝ} {t a : ℝ} (hq : HasDerivAt q a t) (h0 : 0 ≤ q t) :
    HasDerivAt (fun s => (q s - 1) / (q s + 1)) (2 * a / (q t + 1) ^ 2) t := by
  have h1 : q t + 1 ≠ 0 := by positivity
  refine ((hq.sub_const 1).div (hq.add_const 1) h1).congr_deriv ?_
  field_simp
  ring

section Link

variable (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The square of the distance from the origin along a component of a link is smooth. -/
theorem contDiff_norm_sq (i : Fin n) : ContDiff ℝ ∞ fun s => ‖L i s‖ ^ 2 :=
  (L.contDiff i).norm_sq ℝ

/-- The derivative of the last coordinate along a component of a link of `ℝ³ ⊂ S³`. -/
theorem deriv_eq (i : Fin n) :
    (deriv fun s => (L.toSphere i s : EuclideanSpace ℝ (Fin 4)) 3) =
      fun t => 2 * deriv (fun s => ‖L i s‖ ^ 2) t / (‖L i t‖ ^ 2 + 1) ^ 2 := by
  funext t
  simp only [Knot.Link.toSphere_apply, stereoInv_apply_three]
  exact (hasDerivAt_ratio (((contDiff_norm_sq L i).differentiable (by simp) t).hasDerivAt)
    (by positivity)).deriv

/-- The last coordinate is critical at a point of a link of `ℝ³ ⊂ S³` exactly when the square of
the distance from the origin is. -/
theorem deriv_eq_zero_iff (i : Fin n) (t : ℝ) :
    deriv (fun s => (L.toSphere i s : EuclideanSpace ℝ (Fin 4)) 3) t = 0 ↔
      deriv (fun s => ‖L i s‖ ^ 2) t = 0 := by
  have hpos : (‖L i t‖ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  rw [deriv_eq]
  simp [hpos]

/-- At a critical point the second derivative of the last coordinate vanishes exactly when that of
the square of the distance from the origin does. -/
theorem deriv_deriv_eq_zero_iff (i : Fin n) (t : ℝ) (ht : deriv (fun s => ‖L i s‖ ^ 2) t = 0) :
    deriv (deriv fun s => (L.toSphere i s : EuclideanSpace ℝ (Fin 4)) 3) t = 0 ↔
      deriv (deriv fun s => ‖L i s‖ ^ 2) t = 0 := by
  have hpos : (‖L i t‖ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  have hd := contDiff_norm_sq L i
  have h1 := (hd.differentiable (by simp) t).hasDerivAt
  have h2 := ((contDiff_infty_iff_deriv.1 hd).2.differentiable (by simp) t).hasDerivAt
  have h : HasDerivAt (fun t => 2 * deriv (fun s => ‖L i s‖ ^ 2) t / (‖L i t‖ ^ 2 + 1) ^ 2) _ t :=
    (h2.const_mul 2).div ((h1.add_const 1).pow 2) hpos
  rw [deriv_eq, h.deriv, ht]
  simp [hpos]

/-- Two points of a link of `ℝ³ ⊂ S³` have the same last coordinate exactly when they are at the
same distance from the origin. -/
theorem apply_eq_apply_iff (i j : Fin n) (s t : ℝ) :
    (L.toSphere i s : EuclideanSpace ℝ (Fin 4)) 3 = (L.toSphere j t : EuclideanSpace ℝ (Fin 4)) 3 ↔
      ‖L i s‖ = ‖L j t‖ := by
  simp only [Knot.Link.toSphere_apply, stereoInv_apply_three]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  refine ⟨fun h => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith), fun h => ?_⟩
  rw [h]

/-- No point of a link of `ℝ³ ⊂ S³` has last coordinate `1`, and only the origin has last
coordinate `-1`. -/
theorem apply_ne_iff (i : Fin n) (t : ℝ) :
    ((L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 ∧
      (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 3 ≠ -1) ↔ L i t ≠ 0 := by
  have h1 : ‖L i t‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [Knot.Link.toSphere_apply, stereoInv_apply_three]
  refine ⟨fun h h0 => h.2 (by simp [h0]), fun h => ⟨fun h2 => ?_, fun h2 => h ?_⟩⟩
  · rw [div_eq_iff h1] at h2
    linarith
  · rw [div_eq_iff h1] at h2
    have : ‖L i t‖ ^ 2 = 0 := by linarith
    simpa using this

end Link

/-- The ellipse with centre `(c, 0, 0)` and half axes `a` and `1` in the plane `z = 0`, as a
knot. -/
theorem exists_ellipse (c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ i t, K i t = !₂[c + a * Real.cos t, Real.sin t, 0] := by
  have hs : ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[c + a * Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
    · exact Real.contDiff_sin
    · exact contDiff_const
  refine ⟨Knot.Link.ofContDiff (fun _ t => !₂[c + a * Real.cos t, Real.sin t, 0]) (fun _ => hs)
    (fun _ t => by simp) (fun _ t h => ?_) (fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩),
    fun _ _ => rfl⟩
  · have hd := (hs.differentiable (by simp) t).hasDerivAt
    rw [h] at hd
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      (((Real.hasDerivAt_cos t).const_mul a).const_add c)
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).unique
      (Real.hasDerivAt_sin t)
    simp only [map_zero] at h0 h1
    have h2 : Real.sin t = 0 := by simpa [ha] using h0.symm
    have h3 := Real.sin_sq_add_cos_sq t
    rw [h2, ← h1] at h3
    norm_num at h3
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp [ha] at h0 h1
    exact Knot.unknotCurve_injective (by simp [Knot.unknotCurve, h0, h1])

/-- The square of the distance from the origin along an ellipse. -/
theorem norm_sq_ellipse (c a t : ℝ) :
    ‖(!₂[c + a * Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      (c + a * Real.cos t) ^ 2 + Real.sin t ^ 2 := by
  simp [Knot.norm_sq_eq_sum_three]

/-- The derivative of the square of the distance from the origin along an ellipse. -/
theorem deriv_norm_sq_ellipse (c a : ℝ) :
    deriv (fun t => ‖(!₂[c + a * Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2) =
      fun t => -2 * Real.sin t * (a * c + (a ^ 2 - 1) * Real.cos t) := by
  funext t
  simp only [norm_sq_ellipse]
  have h := ((((Real.hasDerivAt_cos t).const_mul a).const_add c).fun_pow 2).add
    ((Real.hasDerivAt_sin t).fun_pow 2)
  refine h.deriv.trans ?_
  push_cast
  ring

/-- The second derivative of the square of the distance from the origin along an ellipse. -/
theorem deriv_deriv_norm_sq_ellipse (c a t : ℝ) :
    deriv (fun t => -2 * Real.sin t * (a * c + (a ^ 2 - 1) * Real.cos t)) t =
      -2 * Real.cos t * (a * c + (a ^ 2 - 1) * Real.cos t) +
        2 * (a ^ 2 - 1) * Real.sin t ^ 2 := by
  have h := ((Real.hasDerivAt_sin t).const_mul (-2)).mul
    (((Real.hasDerivAt_cos t).const_mul (a ^ 2 - 1)).const_add (a * c))
  refine h.deriv.trans ?_
  ring

end Published3.LastCoordinate
