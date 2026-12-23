/-
A cap of the 3-sphere is a ball: the subsets of the unit sphere of `ℝ⁴` that stay away from the
pole `(1, 0, 0, 0)` lie in an embedded closed 3-ball, and so does the tube around the trefoil.
-/
import Canon.Knot.Satellite
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.SphereTrefoil

/-!
# A cap of the 3-sphere is a ball

* `Knot.capBall`: the inverse of the stereographic projection from the pole `(1, 0, 0, 0)`,
  on the closed ball of radius `4`, rescaled to the closed unit ball of `ℝ³`.
* `Knot.isEmbedding_capBall`: it is an embedding of the closed unit ball in the sphere.
* `Knot.liesInBall_of_apply_zero_lt`: a subset of the sphere on which the first coordinate is
  less than `15 / 17` lies in a ball.
* `Knot.SphereTrefoil.tube_apply_zero_lt`: the first coordinate is less than `15 / 17` on the
  tube around the trefoil.
* `Knot.SphereTrefoil.liesInBall_range_tube_comp`: every curve in the tube around the trefoil lies
  in a ball of the sphere.
-/

namespace Knot

open Topology

/-- The sum of the squares of the coordinates of a point of the closed unit ball of `ℝ³`. -/
noncomputable def capBallSq (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2

/-- The sum of the squares of the coordinates is not negative. -/
theorem capBallSq_nonneg (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 ≤ capBallSq y := by
  unfold capBallSq
  positivity

/-- The sum of the squares of the coordinates is a continuous function on the ball. -/
theorem continuous_capBallSq : Continuous capBallSq := by
  have h : ∀ i : Fin 3, Continuous fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      y.1 i := fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  unfold capBallSq
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

/-- The inverse of the stereographic projection from the pole `(1, 0, 0, 0)` of the 3-sphere, on
the ball of radius `4` rescaled to the unit ball: the point `y` of the closed unit ball of `ℝ³`,
with `s = |y|²`, goes to the point `((16 s - 1) / (16 s + 1), 8 y / (16 s + 1))` of the sphere. -/
noncomputable def capBall (y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk ((16 * capBallSq y - 1) / (16 * capBallSq y + 1)) (8 * y.1 0 / (16 * capBallSq y + 1))
    (8 * y.1 1 / (16 * capBallSq y + 1)) (8 * y.1 2 / (16 * capBallSq y + 1)) (by
      have h := capBallSq_nonneg y
      have hD : 16 * capBallSq y + 1 ≠ 0 := by positivity
      field_simp
      unfold capBallSq
      ring)

/-- The map `capBall` is continuous. -/
theorem continuous_capBall : Continuous capBall := by
  have h : ∀ i : Fin 3, Continuous fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      y.1 i := fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hD : Continuous fun y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      16 * capBallSq y + 1 := (continuous_const.mul continuous_capBallSq).add continuous_const
  have hne : ∀ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      16 * capBallSq y + 1 ≠ 0 := fun y => by
    have h := capBallSq_nonneg y
    positivity
  unfold capBall
  exact continuous_sphereMk
    (((continuous_const.mul continuous_capBallSq).sub continuous_const).div hD hne)
    ((continuous_const.mul (h 0)).div hD hne) ((continuous_const.mul (h 1)).div hD hne)
    ((continuous_const.mul (h 2)).div hD hne) _

/-- The map `capBall` is injective. -/
theorem injective_capBall : Function.Injective capBall := by
  intro y y' h
  have hs := capBallSq_nonneg y
  have hs' := capBallSq_nonneg y'
  have hD : 16 * capBallSq y + 1 ≠ 0 := by positivity
  have hD' : 16 * capBallSq y' + 1 ≠ 0 := by positivity
  have h0 : (16 * capBallSq y - 1) / (16 * capBallSq y + 1) =
      (16 * capBallSq y' - 1) / (16 * capBallSq y' + 1) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 0) h
  have hss : capBallSq y = capBallSq y' := by
    rw [div_eq_div_iff hD hD'] at h0
    linarith
  have h1 : 8 * y.1 0 / (16 * capBallSq y + 1) = 8 * y'.1 0 / (16 * capBallSq y' + 1) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 1) h
  have h2 : 8 * y.1 1 / (16 * capBallSq y + 1) = 8 * y'.1 1 / (16 * capBallSq y' + 1) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2) h
  have h3 : 8 * y.1 2 / (16 * capBallSq y + 1) = 8 * y'.1 2 / (16 * capBallSq y' + 1) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 3) h
  rw [← hss, div_left_inj' hD] at h1 h2 h3
  apply Subtype.ext
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) h1
  · exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) h2
  · exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) h3

/-- The map `capBall` is an embedding of the closed unit ball of `ℝ³` in the 3-sphere. -/
theorem isEmbedding_capBall : IsEmbedding capBall :=
  (continuous_capBall.isClosedEmbedding injective_capBall).isEmbedding

/-- A point of the 3-sphere whose first coordinate is less than `15 / 17` is the image under
`capBall` of a point of the open unit ball. -/
theorem exists_capBall_eq {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x.1 0 < 15 / 17) :
    ∃ y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1 ∧ capBall y = x := by
  have hsph := sum_sq_apply_sphere x
  have ha : 0 < 1 - x.1 0 := by linarith
  have hsq : (x.1 1 / (4 * (1 - x.1 0))) ^ 2 + (x.1 2 / (4 * (1 - x.1 0))) ^ 2 +
      (x.1 3 / (4 * (1 - x.1 0))) ^ 2 = (1 + x.1 0) / (16 * (1 - x.1 0)) := by
    field_simp
    linear_combination 16 * hsph
  have hlt : (1 + x.1 0) / (16 * (1 - x.1 0)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hnorm : ‖(!₂[x.1 1 / (4 * (1 - x.1 0)), x.1 2 / (4 * (1 - x.1 0)),
      x.1 3 / (4 * (1 - x.1 0))] : EuclideanSpace ℝ (Fin 3))‖ < 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow]
    have e : ∀ a b c : ℝ, (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := fun a b c => rfl
    rw [e, hsq]
    exact hlt
  refine ⟨⟨!₂[x.1 1 / (4 * (1 - x.1 0)), x.1 2 / (4 * (1 - x.1 0)),
    x.1 3 / (4 * (1 - x.1 0))], mem_closedBall_zero_iff.2 hnorm.le⟩, hnorm, ?_⟩
  have hS : capBallSq ⟨!₂[x.1 1 / (4 * (1 - x.1 0)), x.1 2 / (4 * (1 - x.1 0)),
      x.1 3 / (4 * (1 - x.1 0))], mem_closedBall_zero_iff.2 hnorm.le⟩ =
      (1 + x.1 0) / (16 * (1 - x.1 0)) := hsq
  have hD : 16 * ((1 + x.1 0) / (16 * (1 - x.1 0))) + 1 = 2 / (1 - x.1 0) := by
    field_simp
    ring
  apply sphere_ext_apply
  · show (16 * capBallSq _ - 1) / (16 * capBallSq _ + 1) = x.1 0
    rw [hS, hD]
    field_simp
    ring
  · show 8 * (x.1 1 / (4 * (1 - x.1 0))) / (16 * capBallSq _ + 1) = x.1 1
    rw [hS, hD]
    field_simp
    ring
  · show 8 * (x.1 2 / (4 * (1 - x.1 0))) / (16 * capBallSq _ + 1) = x.1 2
    rw [hS, hD]
    field_simp
    ring
  · show 8 * (x.1 3 / (4 * (1 - x.1 0))) / (16 * capBallSq _ + 1) = x.1 3
    rw [hS, hD]
    field_simp
    ring

/-- A subset of the 3-sphere on which the first coordinate is less than `15 / 17` lies in a ball:
it is contained in the image of the open unit ball under the embedding `capBall` of the closed
unit ball. -/
theorem liesInBall_of_apply_zero_lt {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : ∀ x ∈ S, x.1 0 < 15 / 17) : LiesInBall S :=
  ⟨capBall, isEmbedding_capBall, fun x hx => by
    obtain ⟨y, hy, hyx⟩ := exists_capBall_eq (h x hx)
    exact ⟨y, hy, hyx⟩⟩

namespace SphereTrefoil

/-- On the tube around the trefoil the first coordinate is less than `15 / 17`: the tube stays
away from the pole `(1, 0, 0, 0)`, which lies on the great circle `z₂ = 0`. -/
theorem tube_apply_zero_lt (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    (tube p).1 0 < 15 / 17 := by
  obtain ⟨c, hc, e1, e2⟩ := (tube_eq_iff p (tube p)).1 rfl
  have hsph := sum_sq_apply_sphere (tube p)
  have hw : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  have hn : ‖1 + (p.2 : ℂ) / 2‖ ≤ 3 / 2 := by
    calc ‖1 + (p.2 : ℂ) / 2‖ ≤ ‖(1 : ℂ)‖ + ‖(p.2 : ℂ) / 2‖ := norm_add_le _ _
      _ = 1 + ‖(p.2 : ℂ)‖ / 2 := by rw [norm_one, norm_div, Complex.norm_ofNat]
      _ ≤ 3 / 2 := by linarith
  have hB : (tube p).1 2 ^ 2 + (tube p).1 3 ^ 2 = c ^ 2 := by
    have h := congrArg Complex.normSq e2
    rw [Complex.normSq_mk, Complex.normSq_mul, Complex.normSq_ofReal, map_pow,
      Complex.normSq_eq_norm_sq, Circle.norm_coe] at h
    nlinarith
  have hA : (tube p).1 0 ^ 2 + (tube p).1 1 ^ 2 ≤ c ^ 2 * (9 / 4) := by
    have h := congrArg Complex.normSq e1
    rw [Complex.normSq_mk, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul, map_pow,
      Complex.normSq_eq_norm_sq (p.1 : ℂ), Circle.norm_coe,
      Complex.normSq_eq_norm_sq (1 + (p.2 : ℂ) / 2)] at h
    have h0 : 0 ≤ ‖1 + (p.2 : ℂ) / 2‖ := norm_nonneg _
    have hsq : ‖1 + (p.2 : ℂ) / 2‖ ^ 2 ≤ 9 / 4 := by nlinarith
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith
  by_contra hlt
  rw [not_lt] at hlt
  have h1 : (15 / 17 : ℝ) ^ 2 ≤ (tube p).1 0 ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((tube p).1 1)]

/-- Every curve in the tube around the trefoil lies in a ball of the 3-sphere. -/
theorem liesInBall_range_tube_comp {X : Type*} (k : X → Circle × Metric.closedBall (0 : ℂ) 1) :
    LiesInBall (Set.range fun z => tube (k z)) :=
  liesInBall_of_apply_zero_lt fun x hx => by
    obtain ⟨z, rfl⟩ := hx
    exact tube_apply_zero_lt (k z)

end SphereTrefoil

end Knot
