import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Homeomorphisms of the line with corners

For a function `g` on the line with Lipschitz constant one the map `x ↦ x + g x / 2` is a
homeomorphism of the line.  So are a map with infinitely many corners and a map that agrees with it
outside the unit interval and is a translation there.

## Main definitions

* `Published2.OpenHandle.wave`: the map `x ↦ x + |sin x| / 2`, with a corner at every multiple of
  `π`.
* `Published2.OpenHandle.flatWave`: the same map, made a translation on `[-1, 1]`.
* `Published2.OpenHandle.hat`: the map `x ↦ x + max (1 - |x|) 0 / 2`, with corners at `-1`, `0`,
  `1`.
* `Published2.OpenHandle.oneHandle`, `Published2.OpenHandle.zeroHandle`: the handles `ℝ¹ × ℝ⁰` and
  `ℝ⁰ × ℝ¹` of dimension one, as lines.
* `Published2.OpenHandle.planeHandle`: the handle `ℝ¹ × ℝ¹` of dimension two, as a plane.
-/

open Filter Topology
open scoped Manifold ContDiff

namespace Published2.OpenHandle

section AddHalf

variable {g : ℝ → ℝ} (hg : ∀ x y, |g x - g y| ≤ |x - y|)

include hg

/-- For `x ≤ y` the map `x ↦ x + g x / 2` grows from `x` to `y` by at least half of `y - x`. -/
theorem le_sub_add_half {x y : ℝ} (h : x ≤ y) :
    (y - x) / 2 ≤ (y + g y / 2) - (x + g x / 2) := by
  have h1 := neg_abs_le (g y - g x)
  have h2 := hg y x
  rw [abs_of_nonneg (sub_nonneg.2 h)] at h2
  linarith

/-- The map `x ↦ x + g x / 2` is continuous. -/
theorem continuous_add_half : Continuous fun x => x + g x / 2 := by
  have h : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using hg x y
  exact continuous_id.add (h.continuous.div_const 2)

/-- The map `x ↦ x + g x / 2` is strictly increasing. -/
theorem strictMono_add_half : StrictMono fun x => x + g x / 2 := fun x y h => by
  have h1 := le_sub_add_half hg h.le
  have h2 : 0 < y - x := sub_pos.2 h
  show x + g x / 2 < y + g y / 2
  linarith

/-- The map `x ↦ x + g x / 2` takes every value. -/
theorem surjective_add_half : Function.Surjective fun x => x + g x / 2 := by
  refine (continuous_add_half hg).surjective ?_ ?_
  · have h1 : Tendsto (fun x : ℝ => x / 2 + g 0 / 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const two_pos)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop 0] with x hx
    linarith [le_sub_add_half hg hx]
  · have h1 : Tendsto (fun x : ℝ => x / 2 + g 0 / 2) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_div_const two_pos)
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [eventually_le_atBot 0] with x hx
    linarith [le_sub_add_half hg hx]

/-- The map `x ↦ x + g x / 2` is a homeomorphism of the line. -/
theorem isHomeomorph_add_half : IsHomeomorph fun x => x + g x / 2 :=
  (StrictMono.orderIsoOfSurjective _ (strictMono_add_half hg)
    (surjective_add_half hg)).toHomeomorph.isHomeomorph

end AddHalf

/-- The map `x ↦ x + |sin x| / 2` of the line, with a corner at every multiple of `π`. -/
noncomputable def wave (x : ℝ) : ℝ := x + |Real.sin x| / 2

/-- The map that is `wave` outside `[-1, 1]` and a translation on `[-1, 1]`. -/
noncomputable def flatWave (x : ℝ) : ℝ := x + |Real.sin (max |x| 1)| / 2

/-- The map `x ↦ x + max (1 - |x|) 0 / 2` of the line, with corners at `-1`, `0` and `1`. -/
noncomputable def hat (x : ℝ) : ℝ := x + max (1 - |x|) 0 / 2

theorem isHomeomorph_wave : IsHomeomorph wave :=
  isHomeomorph_add_half fun x y =>
    (abs_abs_sub_abs_le _ _).trans (Real.abs_sin_sub_sin_le x y)

theorem isHomeomorph_flatWave : IsHomeomorph flatWave :=
  isHomeomorph_add_half fun x y =>
    ((abs_abs_sub_abs_le _ _).trans (Real.abs_sin_sub_sin_le _ _)).trans
      ((abs_max_sub_max_le_abs _ _ _).trans (abs_abs_sub_abs_le x y))

theorem isHomeomorph_hat : IsHomeomorph hat :=
  isHomeomorph_add_half fun x y =>
    (abs_max_sub_max_le_abs _ _ _).trans (by
      rw [sub_sub_sub_cancel_left, abs_sub_comm x y]
      exact abs_abs_sub_abs_le y x)

/-- Outside the interval `[-1, 1]` the two waves agree. -/
theorem flatWave_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : flatWave x = wave x := by
  unfold flatWave wave
  rw [max_eq_left hx]
  rcases abs_choice x with h | h <;> rw [h]
  rw [Real.sin_neg, abs_neg]

/-- On the interval `[-1, 1]` the flat wave is a translation. -/
theorem flatWave_of_le_one {x : ℝ} (hx : |x| ≤ 1) : flatWave x = x + |Real.sin 1| / 2 := by
  unfold flatWave
  rw [max_eq_right hx]

/-- Outside the interval `[-1, 1]` the map with three corners is the identity. -/
theorem hat_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : hat x = x := by
  unfold hat
  rw [max_eq_right (by linarith), zero_div, add_zero]

/-- The wave is not differentiable at the multiples of `2 π`. -/
theorem not_differentiableAt_wave (n : ℤ) : ¬ DifferentiableAt ℝ wave (n * (2 * Real.pi)) := by
  intro h
  have h1 : DifferentiableAt ℝ (fun x => 2 * (wave x - x)) (n * (2 * Real.pi)) :=
    (h.sub differentiableAt_id).const_mul 2
  have h2 : DifferentiableAt ℝ (fun v : ℝ => Real.arcsin v + n * (2 * Real.pi)) 0 :=
    (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩).add_const _
  have h3 : DifferentiableAt ℝ ((fun x => 2 * (wave x - x)) ∘
      fun v : ℝ => Real.arcsin v + n * (2 * Real.pi)) 0 :=
    DifferentiableAt.comp 0 (by simpa using h1) h2
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with v hv
  simp only [Function.comp_apply, wave, Real.sin_add_int_mul_two_pi]
  rw [Real.sin_arcsin hv.1 hv.2]
  ring

/-- The map with three corners is not differentiable at `0`. -/
theorem not_differentiableAt_hat : ¬ DifferentiableAt ℝ hat 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun x => 1 - 2 * (hat x - x)) 0 :=
    ((h.sub differentiableAt_id).const_mul 2).const_sub 1
  refine not_differentiableAt_abs_zero (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with v hv
  have hv' : |v| ≤ 1 := abs_le.2 hv
  simp only [hat]
  rw [max_eq_left (by linarith)]
  ring

/-- The `1`-handle of dimension one is a line. -/
noncomputable def oneHandle : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x.1 0
      invFun := fun t => (WithLp.toLp 2 fun _ => t, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Prod.ext (by ext i; fin_cases i; rfl) (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }

/-- The `0`-handle of dimension one is a line. -/
noncomputable def zeroHandle : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x.2 0
      invFun := fun t => (0, WithLp.toLp 2 fun _ => t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) (by ext i; fin_cases i; rfl)
      right_inv := fun _ => rfl }

/-- The distance from the centre in the first factor of the `1`-handle is the absolute value of the
coordinate. -/
theorem norm_fst_eq (x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) :
    ‖x.1‖ = |oneHandle x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_norm]
  rfl

/-- The `1`-handle of dimension two is a plane. -/
noncomputable def planeHandle :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1 0, x.2 0)
      invFun := fun t => (WithLp.toLp 2 fun _ => t.1, WithLp.toLp 2 fun _ => t.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Prod.ext (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
      right_inv := fun _ => rfl }

section Coordinates

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A map of `Y`, read on the handle through the coordinates `e`, is a diffeomorphism near a point
exactly if it is one near the coordinates of the point. -/
theorem isLocalDiffeomorphAt_comp (e : X ≃L[ℝ] Y) (f : Y → Y) (x : X) :
    IsLocalDiffeomorphAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ (f ∘ e) x ↔
      IsLocalDiffeomorphAt 𝓘(ℝ, Y) 𝓘(ℝ, Y) ∞ f (e x) :=
  Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff e.toDiffeomorph

/-- A translation is a diffeomorphism near every point, and so is a map that agrees with it there.
-/
theorem isLocalDiffeomorphAt_of_eventuallyEq_add {f : Y → Y} {c t : Y}
    (h : ∀ᶠ s in 𝓝 t, f s = s + c) : IsLocalDiffeomorphAt 𝓘(ℝ, Y) 𝓘(ℝ, Y) ∞ f t := by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (f := fun s => s + c) ?_ (h.mono fun _ => Eq.symm)
  exact Diffeomorph.isLocalDiffeomorph
    { toEquiv := Equiv.addRight c
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff } t

end Coordinates

end Published2.OpenHandle
