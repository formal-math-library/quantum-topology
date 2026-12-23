/-
Curves in round balls of three-space and differential rotations of the ball: the calculus behind
the examples of tangles in a ball and of their isotopies.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Curves in a ball and differential rotations

* `Knot.BallCurve.chord c r v`: the diameter of the ball of centre `c` and radius `r` in the
  direction of the unit vector `v`, run from `c - r v` to `c + r v`.
* `Knot.BallCurve.hook`: an arc of the unit ball that is tangent to the unit sphere at its start.
* `Knot.BallCurve.ring ρ`: the circle of radius `ρ` about the origin in the plane of the last two
  coordinates.
* `Knot.BallCurve.spin ω`: the differential rotation `(x, u) ↦` rotation of `x` about the third
  axis by the angle `u ω(‖x‖²)`, a smooth family of diffeomorphisms of every ball about the origin.
* `Knot.BallCurve.screw k`: the screw motion that rotates `x` about the first axis by the angle
  `k x₀`, and `Knot.BallCurve.helix b`: the helix that it makes of a chord.
* `Knot.BallCurve.bridge h b`: an arc of the ball of radius `5` that passes over or under the
  centre.
* `Knot.BallCurve.cusp`: a curve with a cusp in the unit ball.
-/

open Set Metric
open scoped ContDiff

namespace Knot.BallCurve

/-- The vector of `ℝ³` with coordinates `a`, `b`, `d`. -/
noncomputable def vec (a b d : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + d • EuclideanSpace.single 2 1

/-- The first coordinate of `vec a b d`. -/
@[simp] theorem vec_apply_zero (a b d : ℝ) : vec a b d 0 = a := by simp [vec]

/-- The second coordinate of `vec a b d`. -/
@[simp] theorem vec_apply_one (a b d : ℝ) : vec a b d 1 = b := by simp [vec]

/-- The third coordinate of `vec a b d`. -/
@[simp] theorem vec_apply_two (a b d : ℝ) : vec a b d 2 = d := by simp [vec]

/-- Two vectors given by coordinates are equal exactly when their coordinates are. -/
theorem vec_eq_iff {a b d a' b' d' : ℝ} : vec a b d = vec a' b' d' ↔ a = a' ∧ b = b' ∧ d = d' := by
  constructor
  · intro h
    have hi : ∀ i : Fin 3, vec a b d i = vec a' b' d' i := fun i => by rw [h]
    exact ⟨by simpa using hi 0, by simpa using hi 1, by simpa using hi 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Every vector of three-space is given by its three coordinates. -/
theorem eq_vec (x : EuclideanSpace ℝ (Fin 3)) : x = vec (x 0) (x 1) (x 2) := by
  ext i
  fin_cases i <;> simp

/-- The square of the norm of a vector is the sum of the squares of its coordinates. -/
theorem norm_sq_vec (a b d : ℝ) : ‖vec a b d‖ ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The inner product of two vectors in coordinates. -/
theorem inner_vec (a b d a' b' d' : ℝ) :
    inner ℝ (vec a b d) (vec a' b' d') = a * a' + b * b' + d * d' := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- The vector with all coordinates zero is the zero vector. -/
theorem vec_zero : vec 0 0 0 = 0 := by simp [vec]

/-- A scalar multiple of a vector in coordinates. -/
theorem smul_vec (k a b d : ℝ) : k • vec a b d = vec (k * a) (k * b) (k * d) := by
  simp only [vec, smul_add, smul_smul]

/-- A curve given by three differentiable coordinate functions is differentiable, with the
derivatives of the coordinates as the coordinates of its velocity. -/
theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => vec (f t) (g t) (h t)) (vec f' g' h') t :=
  ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

/-- A map into three-space with smooth coordinate functions is smooth. -/
theorem contDiff_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun t => vec (f t) (g t) (h t) :=
  ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

/-- The square of the distance of a vector from the origin in coordinates. -/
theorem dist_vec_zero_sq (a b d : ℝ) : dist (vec a b d) 0 ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 := by
  rw [dist_zero_right, norm_sq_vec]

/-- The open unit ball about the origin in coordinates. -/
theorem vec_mem_ball_iff {a b d : ℝ} : vec a b d ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
    a ^ 2 + b ^ 2 + d ^ 2 < 1 := by
  rw [mem_ball, ← dist_vec_zero_sq]
  constructor
  · intro h; nlinarith [dist_nonneg (x := vec a b d) (y := 0)]
  · intro h; nlinarith [dist_nonneg (x := vec a b d) (y := 0)]

/-- The unit sphere about the origin in coordinates. -/
theorem vec_mem_sphere_iff {a b d : ℝ} : vec a b d ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
    a ^ 2 + b ^ 2 + d ^ 2 = 1 := by
  rw [mem_sphere, ← dist_vec_zero_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have h0 := dist_nonneg (x := vec a b d) (y := 0)
    nlinarith

/-! ### Chords -/

/-- The diameter of the ball of centre `c` and radius `r` in the direction `v`, run from `c - r v`
at `t = 0` to `c + r v` at `t = 1`. -/
def chord (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c + (r * (2 * t - 1)) • v

variable {c v w : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-- The velocity of a chord. -/
theorem hasDerivAt_chord (t : ℝ) : HasDerivAt (chord c r v) ((2 * r) • v) t := by
  have h : HasDerivAt (fun t : ℝ => r * (2 * t - 1)) (2 * r) t := by
    have := (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul r
    simpa [mul_comm] using this
  exact (h.smul_const v).const_add c

/-- The velocity of a chord. -/
theorem deriv_chord (t : ℝ) : deriv (chord c r v) t = (2 * r) • v :=
  (hasDerivAt_chord t).deriv

/-- A chord is a smooth curve. -/
theorem contDiff_chord : ContDiff ℝ ∞ (chord c r v) := by
  unfold chord
  fun_prop

/-- The distance of a point of a chord in a unit direction from the centre. -/
theorem dist_chord (hv : ‖v‖ = 1) (t : ℝ) : dist (chord c r v t) c = |r| * |2 * t - 1| := by
  simp [chord, dist_eq_norm, norm_smul, hv]

/-- A chord of a ball of positive radius is injective. -/
theorem chord_injective (hr : 0 < r) (hv : ‖v‖ = 1) : Function.Injective (chord c r v) := by
  intro t t' h
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv
  have h1 : (r * (2 * t - 1)) • v = (r * (2 * t' - 1)) • v := by simpa [chord] using h
  have h2 : r * (2 * t - 1) = r * (2 * t' - 1) := smul_left_injective ℝ hv0 h1
  have h3 := mul_left_cancel₀ hr.ne' h2
  linarith

/-- The interior points of a chord lie in the open ball. -/
theorem chord_mem_ball (hr : 0 < r) (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    chord c r v t ∈ ball c r := by
  rw [mem_ball, dist_chord hv, abs_of_pos hr]
  have : |2 * t - 1| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  nlinarith

/-- A chord starts on the sphere. -/
theorem chord_zero_mem_sphere (hr : 0 < r) (hv : ‖v‖ = 1) : chord c r v 0 ∈ sphere c r := by
  rw [mem_sphere, dist_chord hv, abs_of_pos hr]; norm_num

/-- A chord ends on the sphere. -/
theorem chord_one_mem_sphere (hr : 0 < r) (hv : ‖v‖ = 1) : chord c r v 1 ∈ sphere c r := by
  rw [mem_sphere, dist_chord hv, abs_of_pos hr]; norm_num

/-- The velocity of a chord at its start against the radius vector. -/
theorem inner_deriv_chord_zero (hv : ‖v‖ = 1) :
    inner ℝ (deriv (chord c r v) 0) (chord c r v 0 - c) = -(2 * r ^ 2) := by
  rw [deriv_chord]
  simp only [chord, add_sub_cancel_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hv]
  simp
  ring

/-- The velocity of a chord at its end against the radius vector. -/
theorem inner_deriv_chord_one (hv : ‖v‖ = 1) :
    inner ℝ (deriv (chord c r v) 1) (chord c r v 1 - c) = 2 * r ^ 2 := by
  rw [deriv_chord]
  simp only [chord, add_sub_cancel_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hv]
  simp
  ring

/-- The chord in the opposite direction is the chord run backwards. -/
theorem chord_neg (t : ℝ) : chord c r (-v) t = chord c r v (1 - t) := by
  simp only [chord, smul_neg, ← neg_smul]
  congr 2
  ring

/-- The chord in the opposite direction has the same points. -/
theorem image_chord_neg : chord c r (-v) '' Icc (0 : ℝ) 1 = chord c r v '' Icc (0 : ℝ) 1 := by
  have key : ∀ w : EuclideanSpace ℝ (Fin 3),
      chord c r (-w) '' Icc (0 : ℝ) 1 ⊆ chord c r w '' Icc (0 : ℝ) 1 := by
    rintro w _ ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (chord_neg t).symm⟩
  refine (key v).antisymm ?_
  have h := key (-v)
  rwa [neg_neg] at h

/-! ### The hook -/

/-- An arc of the unit ball from `(1, 0, 0)` to `(-1, 0, 0)` that is tangent to the unit sphere
at its start. -/
noncomputable def hook (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (1 - 2 * t ^ 2) (2 * t - 2 * t ^ 2) 0

/-- The velocity of the hook. -/
theorem hasDerivAt_hook (t : ℝ) : HasDerivAt hook (vec (-(4 * t)) (2 - 4 * t) 0) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2) (-(4 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul 2).const_sub 1
    exact this.congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => 2 * t - 2 * t ^ 2) (2 - 4 * t) t := by
    have := ((hasDerivAt_id t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 2)
    exact this.congr_deriv (by norm_num; ring)
  exact hasDerivAt_vec h1 h2 (hasDerivAt_const t 0)

/-- The velocity of the hook. -/
theorem deriv_hook (t : ℝ) : deriv hook t = vec (-(4 * t)) (2 - 4 * t) 0 :=
  (hasDerivAt_hook t).deriv

/-- The hook is a smooth curve. -/
theorem contDiff_hook : ContDiff ℝ ∞ hook := by
  unfold hook
  exact contDiff_vec (by fun_prop) (by fun_prop) contDiff_const

/-- The hook is an immersion. -/
theorem deriv_hook_ne_zero (t : ℝ) : deriv hook t ≠ 0 := by
  rw [deriv_hook, ← vec_zero, Ne, vec_eq_iff]
  rintro ⟨h1, h2, -⟩
  have : t = 0 := by linarith
  rw [this] at h2
  norm_num at h2

/-- The hook is injective on `[0, 1]`. -/
theorem hook_injOn : InjOn hook (Icc (0 : ℝ) 1) := by
  intro t ht t' ht' h
  obtain ⟨h1, -, -⟩ := vec_eq_iff.1 h
  have : t ^ 2 = t' ^ 2 := by linarith
  exact (pow_left_inj₀ ht.1 ht'.1 two_ne_zero).1 this

/-- The interior points of the hook lie in the open unit ball. -/
theorem hook_mem_ball {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    hook t ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [hook, vec_mem_ball_iff]
  have h1 : 0 < t ^ 3 * (1 - t) := mul_pos (pow_pos ht.1 3) (by linarith [ht.2])
  nlinarith

/-- The hook starts on the unit sphere. -/
theorem hook_zero_mem_sphere : hook 0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [hook, vec_mem_sphere_iff]; norm_num

/-- The hook ends on the unit sphere. -/
theorem hook_one_mem_sphere : hook 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [hook, vec_mem_sphere_iff]; norm_num

/-- The hook is tangent to the sphere at its start. -/
theorem inner_deriv_hook_zero : inner ℝ (deriv hook 0) (hook 0 - 0) = 0 := by
  rw [deriv_hook, sub_zero, hook, inner_vec]; norm_num

/-! ### Rings -/

/-- The circle of radius `ρ` about the origin in the plane of the last two coordinates, run once
as `t` runs over an interval of length `1`. -/
noncomputable def ring (ρ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec 0 (ρ * Real.cos (2 * Real.pi * t)) (ρ * Real.sin (2 * Real.pi * t))

/-- The velocity of the circle `ring ρ`. -/
theorem hasDerivAt_ring (ρ t : ℝ) : HasDerivAt (ring ρ)
    (vec 0 (-(2 * Real.pi * ρ * Real.sin (2 * Real.pi * t)))
      (2 * Real.pi * ρ * Real.cos (2 * Real.pi * t))) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 := (h0.cos).const_mul ρ
  have h2 := (h0.sin).const_mul ρ
  have h3 := hasDerivAt_vec (hasDerivAt_const t 0) h1 h2
  have h4 : vec 0 (ρ * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)))
      (ρ * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) =
      vec 0 (-(2 * Real.pi * ρ * Real.sin (2 * Real.pi * t)))
        (2 * Real.pi * ρ * Real.cos (2 * Real.pi * t)) := by
    congr 1 <;> ring
  exact h4 ▸ h3

/-- The velocity of the circle `ring ρ`. -/
theorem deriv_ring (ρ t : ℝ) : deriv (ring ρ) t =
    vec 0 (-(2 * Real.pi * ρ * Real.sin (2 * Real.pi * t)))
      (2 * Real.pi * ρ * Real.cos (2 * Real.pi * t)) :=
  (hasDerivAt_ring ρ t).deriv

/-- The circle `ring ρ` is a smooth curve. -/
theorem contDiff_ring (ρ : ℝ) : ContDiff ℝ ∞ (ring ρ) := by
  unfold ring
  exact contDiff_vec contDiff_const (by fun_prop) (by fun_prop)

/-- The circle `ring ρ` has period `1`. -/
theorem ring_periodic (ρ : ℝ) : Function.Periodic (ring ρ) 1 := by
  intro t
  simp only [ring, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A circle of nonzero radius is an immersion. -/
theorem deriv_ring_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) : deriv (ring ρ) t ≠ 0 := by
  rw [deriv_ring, ← vec_zero, Ne, vec_eq_iff]
  rintro ⟨-, h1, h2⟩
  have hp : (2 * Real.pi * ρ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hρ
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · exact absurd h hp
    · exact h
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hp
    · exact h
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at this
  norm_num at this

/-- A circle of nonzero radius is injective on `[0, 1)`. -/
theorem ring_injOn {ρ : ℝ} (hρ : ρ ≠ 0) : InjOn (ring ρ) (Ico (0 : ℝ) 1) := by
  intro t ht t' ht' h
  obtain ⟨-, h1, h2⟩ := vec_eq_iff.1 h
  have hc := mul_left_cancel₀ hρ h1
  have hs := mul_left_cancel₀ hρ h2
  have ha : ((2 * Real.pi * t : ℝ) : Real.Angle) = ((2 * Real.pi * t' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by simpa using hc) (by simpa using hs)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have hpi := Real.pi_pos
  have hk' : t - t' = k := by
    have : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have hlt : |(k : ℝ)| < 1 := by
    rw [← hk', abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.1 this
  rw [hk0] at hk'
  simp at hk'
  linarith

/-- The points of the circle `ring ρ` are at distance `|ρ|` from the origin. -/
theorem dist_ring_sq (ρ t : ℝ) : dist (ring ρ t) 0 ^ 2 = ρ ^ 2 := by
  rw [ring, dist_vec_zero_sq]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  nlinarith

/-- A circle of radius less than `1` lies in the open unit ball. -/
theorem ring_mem_ball {ρ : ℝ} (hρ : |ρ| < 1) (t : ℝ) :
    ring ρ t ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [ring, vec_mem_ball_iff]
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have h2 : ρ ^ 2 < 1 := by
    have := abs_nonneg ρ
    nlinarith [sq_abs ρ]
  nlinarith

/-! ### Differential rotations -/

/-- The differential rotation with angular profile `φ`: the point `x` is rotated about the third
axis by the angle `u φ(‖x‖²)`. -/
noncomputable def spin (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (Real.cos (p.2 * φ (‖p.1‖ ^ 2)) * p.1 0 - Real.sin (p.2 * φ (‖p.1‖ ^ 2)) * p.1 1)
    (Real.sin (p.2 * φ (‖p.1‖ ^ 2)) * p.1 0 + Real.cos (p.2 * φ (‖p.1‖ ^ 2)) * p.1 1) (p.1 2)

variable {φ : ℝ → ℝ}

/-- A differential rotation with a smooth angular profile is smooth in the point and the time. -/
theorem contDiff_spin (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (spin φ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.2 * φ (‖p.1‖ ^ 2) :=
    contDiff_snd.mul (hφ.comp ((contDiff_norm_sq ℝ).comp contDiff_fst))
  exact contDiff_vec (((Real.contDiff_cos.comp ha).mul (hc 0)).sub
    ((Real.contDiff_sin.comp ha).mul (hc 1)))
    (((Real.contDiff_sin.comp ha).mul (hc 0)).add ((Real.contDiff_cos.comp ha).mul (hc 1))) (hc 2)

/-- A differential rotation keeps the distance from the origin. -/
theorem norm_spin (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) : ‖spin φ (x, u)‖ = ‖x‖ := by
  have h : ‖spin φ (x, u)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [spin, norm_sq_vec]
    conv_rhs => rw [eq_vec x, norm_sq_vec]
    have := Real.sin_sq_add_cos_sq (u * φ (‖x‖ ^ 2))
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- A differential rotation is undone by the one with the opposite time. -/
theorem spin_neg_spin (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    spin φ (spin φ (x, u), -u) = x := by
  have hn : ‖spin φ (x, u)‖ = ‖x‖ := norm_spin φ x u
  have h := Real.sin_sq_add_cos_sq (u * φ (‖x‖ ^ 2))
  conv_rhs => rw [eq_vec x]
  rw [spin]
  simp only [hn, neg_mul, Real.cos_neg, Real.sin_neg]
  rw [vec_eq_iff]
  simp only [spin, vec_apply_zero, vec_apply_one, vec_apply_two]
  exact ⟨by linear_combination (x 0) * h, by linear_combination (x 1) * h, trivial⟩

/-- At time `0` a differential rotation is the identity. -/
theorem spin_zero (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : spin φ (x, 0) = x := by
  conv_rhs => rw [eq_vec x]
  simp [spin]

/-- A differential rotation fixes the points where its angular profile vanishes. -/
theorem spin_of_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (h : φ (‖x‖ ^ 2) = 0) (u : ℝ) :
    spin φ (x, u) = x := by
  conv_rhs => rw [eq_vec x]
  simp [spin, h]

/-- The derivative of a time slice of a differential rotation is injective. -/
theorem fderiv_spin_injective (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    Function.Injective (fderiv ℝ (fun x => spin φ (x, u)) x) := by
  have hs : ∀ u : ℝ, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => spin φ (x, u) := fun u =>
    (contDiff_spin hφ).comp (contDiff_id.prodMk contDiff_const)
  have hd : ∀ (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      DifferentiableAt ℝ (fun x => spin φ (x, u)) x := fun u x =>
    ((hs u).differentiable (by simp)).differentiableAt
  have hcomp : (fun x => spin φ (spin φ (x, u), -u)) = id := funext fun x => spin_neg_spin φ x u
  have h1 : fderiv ℝ ((fun y => spin φ (y, -u)) ∘ fun x => spin φ (x, u)) x =
      (fderiv ℝ (fun y => spin φ (y, -u)) (spin φ (x, u))).comp
        (fderiv ℝ (fun x => spin φ (x, u)) x) :=
    fderiv_comp x (hd (-u) _) (hd u x)
  have h2 : (fun y => spin φ (y, -u)) ∘ (fun x => spin φ (x, u)) = id := hcomp
  rw [h2, fderiv_id] at h1
  intro a b hab
  have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L a) h1
  have hb := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L b) h1
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply] at this hb
  rw [this, hb, hab]

/-! ### Balls -/

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-- A closed ball of positive radius has unique derivatives at each of its points. -/
theorem uniqueDiffWithinAt_closedBall (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closedBall c r) : UniqueDiffWithinAt ℝ (closedBall c r) x :=
  uniqueDiffOn_convex (convex_closedBall c r)
    (by rw [interior_closedBall c hr.ne']; exact ⟨c, mem_ball_self hr⟩) x hx

/-- A map of a closed ball into itself that fixes a point `p` of the sphere sends the vectors that
point into the ball at `p` to vectors that do not point out of it. -/
theorem inner_hasFDerivWithinAt_nonpos {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {p v : EuclideanSpace ℝ (Fin 3)} (hmaps : MapsTo h (closedBall c r) (closedBall c r))
    (hp : p ∈ sphere c r) (hfix : h p = p) (hD : HasFDerivWithinAt h D (closedBall c r) p)
    (hv : inner ℝ v (p - c) < 0) : inner ℝ (D v) (p - c) ≤ 0 := by
  have hpc : ‖p - c‖ = r := by rw [← dist_eq_norm]; exact hp
  have hmax : IsLocalMaxOn (fun x => ‖h x - c‖ ^ 2) (closedBall c r) p := by
    refine IsMaxOn.localize (a := p) fun x hx => ?_
    have h1 : ‖h x - c‖ ≤ r := by rw [← dist_eq_norm]; exact hmaps hx
    show ‖h x - c‖ ^ 2 ≤ ‖h p - c‖ ^ 2
    rw [hfix, hpc]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hg := (hD.sub_const c).norm_sq
  set ε : ℝ := -(2 * inner ℝ v (p - c)) / (‖v‖ ^ 2 + 1) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hseg : segment ℝ p (p + ε • v) ⊆ closedBall c r := by
    refine (convex_closedBall c r).segment_subset (sphere_subset_closedBall hp) ?_
    rw [mem_closedBall, dist_eq_norm]
    have h2 : ‖p + ε • v - c‖ ^ 2 ≤ r ^ 2 := by
      have : p + ε • v - c = (p - c) + ε • v := by abel
      rw [this, norm_add_sq_real, hpc, norm_smul, Real.norm_of_nonneg hεpos.le,
        inner_smul_right, real_inner_comm]
      have h3 : ε * (‖v‖ ^ 2 + 1) = -(2 * inner ℝ v (p - c)) := by
        rw [hε]; field_simp
      nlinarith [sq_nonneg ‖v‖, hεpos]
    have hr0 : 0 ≤ r := hpc ▸ norm_nonneg _
    exact abs_le_of_sq_le_sq' h2 hr0 |>.2
  have hy : ε • v ∈ posTangentConeAt (closedBall c r) p :=
    mem_posTangentConeAt_of_segment_subset hseg
  have h4 := hmax.hasFDerivWithinAt_nonpos hg hy
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    hfix, map_smul, smul_eq_mul, nsmul_eq_mul] at h4
  have h5 : ε * (2 * inner ℝ (p - c) (D v)) ≤ 0 := by exact_mod_cast h4
  rw [real_inner_comm]
  by_contra hX
  push Not at hX
  nlinarith [mul_pos hεpos hX]

/-- A curve that stays in a closed ball for the parameters in `[0, 1]` and starts on the sphere
has at `0` a velocity that does not point out of the ball. -/
theorem inner_hasDerivAt_zero_nonpos {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall c r)
    (h0 : γ 0 ∈ sphere c r) (hd : HasDerivAt γ γ' 0) : inner ℝ γ' (γ 0 - c) ≤ 0 := by
  have hmax : IsLocalMaxOn (fun t => ‖γ t - c‖ ^ 2) (Icc (0 : ℝ) 1) 0 := by
    refine IsMaxOn.localize (a := (0 : ℝ)) fun t ht => ?_
    have h1 : ‖γ t - c‖ ≤ r := by rw [← dist_eq_norm]; exact hγ t ht
    have h2 : ‖γ 0 - c‖ = r := by rw [← dist_eq_norm]; exact h0
    show ‖γ t - c‖ ^ 2 ≤ ‖γ 0 - c‖ ^ 2
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hg := ((hd.sub_const c).norm_sq).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
  have h4 := hmax.hasFDerivWithinAt_nonpos hg hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h4
  rw [real_inner_comm]
  linarith

/-- A curve that stays in a closed ball for the parameters in `[0, 1]` and ends on the sphere has
at `1` a velocity that does not point into the ball. -/
theorem inner_hasDerivAt_one_nonneg {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall c r)
    (h1 : γ 1 ∈ sphere c r) (hd : HasDerivAt γ γ' 1) : 0 ≤ inner ℝ γ' (γ 1 - c) := by
  have hmax : IsLocalMaxOn (fun t => ‖γ t - c‖ ^ 2) (Icc (0 : ℝ) 1) 1 := by
    refine IsMaxOn.localize (a := (1 : ℝ)) fun t ht => ?_
    have h3 : ‖γ t - c‖ ≤ r := by rw [← dist_eq_norm]; exact hγ t ht
    have h2 : ‖γ 1 - c‖ = r := by rw [← dist_eq_norm]; exact h1
    show ‖γ t - c‖ ^ 2 ≤ ‖γ 1 - c‖ ^ 2
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hg := ((hd.sub_const c).norm_sq).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [add_neg_cancel, segment_symm, segment_eq_Icc zero_le_one])
  have h4 := hmax.hasFDerivWithinAt_nonpos hg hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul] at h4
  rw [real_inner_comm]
  linarith

/-! ### The swirl: a twisted diameter -/

/-- The unit vector of the first coordinate axis has norm `1`. -/
theorem norm_vec_one_zero_zero : ‖vec 1 0 0‖ = 1 := by
  have h := norm_sq_vec 1 0 0
  have h0 := norm_nonneg (vec 1 0 0)
  nlinarith

/-- The unit vector of the second coordinate axis has norm `1`. -/
theorem norm_vec_zero_one_zero : ‖vec 0 1 0‖ = 1 := by
  have h := norm_sq_vec 0 1 0
  have h0 := norm_nonneg (vec 0 1 0)
  nlinarith

/-- The unit vector of the third coordinate axis has norm `1`. -/
theorem norm_vec_zero_zero_one : ‖vec 0 0 1‖ = 1 := by
  have h := norm_sq_vec 0 0 1
  have h0 := norm_nonneg (vec 0 0 1)
  nlinarith

/-- A chord of the unit ball about the origin in coordinates. -/
theorem chord_zero_one_vec (a b d t : ℝ) :
    chord 0 1 (vec a b d) t = vec ((2 * t - 1) * a) ((2 * t - 1) * b) ((2 * t - 1) * d) := by
  simp [chord, smul_vec]

/-- An angular profile that is `π / 2` on `(-∞, 1 / 4]` and `0` on `[1 / 2, ∞)`. -/
noncomputable def twistProfile (s : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (2 - 4 * s)

/-- The angular profile `twistProfile` is smooth. -/
theorem contDiff_twistProfile : ContDiff ℝ ∞ twistProfile := by
  unfold twistProfile
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The angular profile `twistProfile` is `π / 2` on `(-∞, 1 / 4]`. -/
theorem twistProfile_of_le {s : ℝ} (hs : s ≤ 1 / 4) : twistProfile s = Real.pi / 2 := by
  rw [twistProfile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angular profile `twistProfile` vanishes on `[1 / 2, ∞)`. -/
theorem twistProfile_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : twistProfile s = 0 := by
  rw [twistProfile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The twist: the differential rotation with the profile `twistProfile` at time `1`; it rotates
the ball of radius `1 / 2` by a quarter turn and fixes the points at distance at least
`1 / √2` from the origin. -/
noncomputable def twist (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spin twistProfile (x, 1)

/-- The twist is a smooth map of three-space. -/
theorem contDiff_twist : ContDiff ℝ ∞ twist :=
  (contDiff_spin contDiff_twistProfile).comp (contDiff_id.prodMk contDiff_const)

/-- The swirl: the image of the first diameter of the unit ball under the twist. -/
noncomputable def swirl (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  twist (chord 0 1 (vec 1 0 0) t)

/-- The swirl is a smooth curve. -/
theorem contDiff_swirl : ContDiff ℝ ∞ swirl :=
  contDiff_twist.comp contDiff_chord

/-- The velocity of the swirl is the image of the velocity of the diameter under the derivative
of the twist. -/
theorem deriv_swirl (t : ℝ) : deriv swirl t =
    fderiv ℝ twist (chord 0 1 (vec 1 0 0) t) (deriv (chord 0 1 (vec 1 0 0)) t) :=
  fderiv_comp_deriv t ((contDiff_twist.differentiable (by simp)).differentiableAt)
    (hasDerivAt_chord t).differentiableAt

/-- The swirl is an immersion. -/
theorem deriv_swirl_ne_zero (t : ℝ) : deriv swirl t ≠ 0 := by
  rw [deriv_swirl, deriv_chord]
  intro h
  have h0 := fderiv_spin_injective contDiff_twistProfile (chord 0 1 (vec 1 0 0) t) 1
    (h.trans (map_zero _).symm)
  rw [smul_vec, ← vec_zero, vec_eq_iff] at h0
  norm_num at h0

/-- The swirl is injective. -/
theorem swirl_injective : Function.Injective swirl := by
  intro t t' h
  have h1 : chord 0 1 (vec 1 0 0) t = chord 0 1 (vec 1 0 0) t' := by
    have := congrArg (fun x => spin twistProfile (x, -1)) h
    simpa [swirl, twist, spin_neg_spin] using this
  exact chord_injective one_pos norm_vec_one_zero_zero h1

/-- The swirl stays at the same distance from the origin as the diameter that it twists. -/
theorem dist_swirl (t : ℝ) : dist (swirl t) 0 = dist (chord 0 1 (vec 1 0 0) t) 0 := by
  rw [dist_zero_right, dist_zero_right, swirl, twist, norm_spin]

/-- Near the ends the swirl is the diameter. -/
theorem swirl_eq_chord {t : ℝ} (ht : 1 / 2 ≤ (2 * t - 1) ^ 2) :
    swirl t = chord 0 1 (vec 1 0 0) t := by
  refine spin_of_eq_zero (twistProfile_of_ge ?_) 1
  rw [chord_zero_one_vec, norm_sq_vec]
  nlinarith

/-- At its start the swirl has the velocity of the diameter. -/
theorem deriv_swirl_zero : deriv swirl 0 = deriv (chord 0 1 (vec 1 0 0)) 0 := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have : ∀ᶠ t : ℝ in nhds 0, 1 / 2 < (2 * t - 1) ^ 2 :=
    continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun t : ℝ => (2 * t - 1) ^ 2).continuousAt (by norm_num)
  exact this.mono fun t ht => swirl_eq_chord ht.le

/-- At its end the swirl has the velocity of the diameter. -/
theorem deriv_swirl_one : deriv swirl 1 = deriv (chord 0 1 (vec 1 0 0)) 1 := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have : ∀ᶠ t : ℝ in nhds 1, 1 / 2 < (2 * t - 1) ^ 2 :=
    continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun t : ℝ => (2 * t - 1) ^ 2).continuousAt (by norm_num)
  exact this.mono fun t ht => swirl_eq_chord ht.le

/-- The swirl leaves the first coordinate axis: at `t = 5 / 8` it passes through `(0, 1/4, 0)`. -/
theorem swirl_five_eighths : swirl (5 / 8) = vec 0 (1 / 4) 0 := by
  have hn : ‖chord 0 1 (vec 1 0 0) (5 / 8)‖ ^ 2 ≤ 1 / 4 := by
    rw [chord_zero_one_vec, norm_sq_vec]; norm_num
  rw [swirl, twist, spin]
  simp only [one_mul, twistProfile_of_le hn, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [chord_zero_one_vec, vec_eq_iff]
  simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
  norm_num

/-! ### A reflection -/

/-- The reflection of three-space about the point `c` that exchanges the directions of the first
and of the third coordinate. -/
noncomputable def mirror (c x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  c + vec (x 2 - c 2) (x 1 - c 1) (x 0 - c 0)

/-- The reflection `mirror c` in coordinates. -/
theorem mirror_eq_vec (c x : EuclideanSpace ℝ (Fin 3)) :
    mirror c x = vec (c 0 + (x 2 - c 2)) (c 1 + (x 1 - c 1)) (c 2 + (x 0 - c 0)) := by
  ext i
  fin_cases i <;> simp [mirror]

/-- The reflection `mirror c` is smooth. -/
theorem contDiff_mirror (c : EuclideanSpace ℝ (Fin 3)) : ContDiff ℝ ∞ (mirror c) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i - c i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const
  exact contDiff_const.add (contDiff_vec (hc 2) (hc 1) (hc 0))

/-- The reflection `mirror c` is an involution. -/
theorem mirror_mirror (c x : EuclideanSpace ℝ (Fin 3)) : mirror c (mirror c x) = x := by
  conv_rhs => rw [eq_vec x]
  rw [mirror_eq_vec c (mirror c x), mirror_eq_vec c x, vec_eq_iff]
  simp

/-- The reflection `mirror c` keeps the distance from `c`. -/
theorem dist_mirror (c x : EuclideanSpace ℝ (Fin 3)) : dist (mirror c x) c = dist x c := by
  have h : dist (mirror c x) c ^ 2 = dist x c ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mirror, add_sub_cancel_left, norm_sq_vec, eq_vec (x - c),
      norm_sq_vec]
    simp
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

/-- A chord in coordinates. -/
theorem chord_vec (a b d ρ a' b' d' t : ℝ) :
    chord (vec a b d) ρ (vec a' b' d') t =
      vec (a + ρ * (2 * t - 1) * a') (b + ρ * (2 * t - 1) * b') (d + ρ * (2 * t - 1) * d') := by
  ext i
  fin_cases i <;> simp [chord]

/-- The distance from the origin of a point of a chord in the first coordinate direction whose
centre is on the second coordinate axis. -/
theorem dist_chord_vec_sq (b ρ t : ℝ) :
    dist (chord (vec 0 b 0) ρ (vec 1 0 0) t) 0 ^ 2 = (ρ * (2 * t - 1)) ^ 2 + b ^ 2 := by
  rw [chord_vec, dist_vec_zero_sq]
  ring

/-- The quarter turn about the third axis as a differential rotation with constant profile. -/
theorem spin_const_pi_div_two (x : EuclideanSpace ℝ (Fin 3)) :
    spin (fun _ => Real.pi / 2) (x, 1) = vec (-(x 1)) (x 0) (x 2) := by
  simp [spin]

/-! ### The screw motion and the helix -/

/-- The screw motion of pitch `k`: the point `x` is rotated about the first coordinate axis by the
angle `k x₀`, where `x₀` is its first coordinate. -/
noncomputable def screw (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (x 0) (Real.cos (k * x 0) * x 1 - Real.sin (k * x 0) * x 2)
    (Real.sin (k * x 0) * x 1 + Real.cos (k * x 0) * x 2)

/-- The screw motion is smooth. -/
theorem contDiff_screw (k : ℝ) : ContDiff ℝ ∞ (screw k) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have ha : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => k * x 0 := contDiff_const.mul (hc 0)
  exact contDiff_vec (hc 0) (((Real.contDiff_cos.comp ha).mul (hc 1)).sub
    ((Real.contDiff_sin.comp ha).mul (hc 2)))
    (((Real.contDiff_sin.comp ha).mul (hc 1)).add ((Real.contDiff_cos.comp ha).mul (hc 2)))

/-- The screw motion keeps the distance from the origin. -/
theorem norm_screw (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖screw k x‖ = ‖x‖ := by
  have h : ‖screw k x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [screw, norm_sq_vec]
    conv_rhs => rw [eq_vec x, norm_sq_vec]
    have := Real.sin_sq_add_cos_sq (k * x 0)
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The screw motion is undone by the screw motion of the opposite pitch. -/
theorem screw_neg_screw (k : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : screw (-k) (screw k x) = x := by
  have h := Real.sin_sq_add_cos_sq (k * x 0)
  conv_rhs => rw [eq_vec x]
  rw [screw]
  simp only [screw, vec_apply_zero, vec_apply_one, vec_apply_two, neg_mul, Real.cos_neg,
    Real.sin_neg]
  rw [vec_eq_iff]
  exact ⟨rfl, by linear_combination (x 1) * h, by linear_combination (x 2) * h⟩

/-- The helix of radius `|b|` about the first coordinate axis that makes one full turn between the
points `(-4, -b, 0)` and `(4, -b, 0)`: the image of the chord through `(0, b, 0)` in the first
coordinate direction under the screw motion of pitch `π / 4`. -/
noncomputable def helix (b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (4 * (2 * t - 1)) (b * Real.cos (Real.pi * (2 * t - 1)))
    (b * Real.sin (Real.pi * (2 * t - 1)))

/-- The velocity of the helix. -/
theorem hasDerivAt_helix (b t : ℝ) : HasDerivAt (helix b)
    (vec 8 (-(2 * Real.pi * b * Real.sin (Real.pi * (2 * t - 1))))
      (2 * Real.pi * b * Real.cos (Real.pi * (2 * t - 1)))) t := by
  have h0 : HasDerivAt (fun t : ℝ => Real.pi * (2 * t - 1)) (2 * Real.pi) t := by
    have := (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul Real.pi
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => 4 * (2 * t - 1)) 8 t := by
    have := (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul 4
    exact this.congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => b * Real.cos (Real.pi * (2 * t - 1)))
      (-(2 * Real.pi * b * Real.sin (Real.pi * (2 * t - 1)))) t := by
    have := ((Real.hasDerivAt_cos _).comp t h0).const_mul b
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => b * Real.sin (Real.pi * (2 * t - 1)))
      (2 * Real.pi * b * Real.cos (Real.pi * (2 * t - 1))) t := by
    have := ((Real.hasDerivAt_sin _).comp t h0).const_mul b
    exact this.congr_deriv (by ring)
  exact hasDerivAt_vec h1 h2 h3

/-- The velocity of the helix. -/
theorem deriv_helix (b t : ℝ) : deriv (helix b) t =
    vec 8 (-(2 * Real.pi * b * Real.sin (Real.pi * (2 * t - 1))))
      (2 * Real.pi * b * Real.cos (Real.pi * (2 * t - 1))) :=
  (hasDerivAt_helix b t).deriv

/-- The helix is a smooth curve. -/
theorem contDiff_helix (b : ℝ) : ContDiff ℝ ∞ (helix b) := by
  unfold helix
  exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

/-- The distance of a point of the helix from the origin. -/
theorem dist_helix_sq (b t : ℝ) : dist (helix b t) 0 ^ 2 = (4 * (2 * t - 1)) ^ 2 + b ^ 2 := by
  rw [helix, dist_vec_zero_sq]
  have := Real.sin_sq_add_cos_sq (Real.pi * (2 * t - 1))
  nlinarith

/-- The start of the helix. -/
theorem helix_zero (b : ℝ) : helix b 0 = vec (-4) (-b) 0 := by
  rw [helix, vec_eq_iff]
  have h : Real.pi * (2 * 0 - 1) = -Real.pi := by ring
  rw [h, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The end of the helix. -/
theorem helix_one (b : ℝ) : helix b 1 = vec 4 (-b) 0 := by
  rw [helix, vec_eq_iff]
  have h : Real.pi * (2 * 1 - 1) = Real.pi := by ring
  rw [h, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The velocity of the helix at its start. -/
theorem deriv_helix_zero (b : ℝ) : deriv (helix b) 0 = vec 8 0 (-(2 * Real.pi * b)) := by
  rw [deriv_helix, vec_eq_iff]
  have h : Real.pi * (2 * 0 - 1) = -Real.pi := by ring
  rw [h, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The velocity of the helix at its end. -/
theorem deriv_helix_one (b : ℝ) : deriv (helix b) 1 = vec 8 0 (-(2 * Real.pi * b)) := by
  rw [deriv_helix, vec_eq_iff]
  have h : Real.pi * (2 * 1 - 1) = Real.pi := by ring
  rw [h, Real.cos_pi, Real.sin_pi]
  norm_num

/-- The screw motion of pitch `-π / 4` untwists the helix to a chord. -/
theorem screw_helix (b t : ℝ) :
    screw (-(Real.pi / 4)) (helix b t) = chord (vec 0 b 0) 4 (vec 1 0 0) t := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * (2 * t - 1))
  have ha : -(Real.pi / 4) * (4 * (2 * t - 1)) = -(Real.pi * (2 * t - 1)) := by ring
  rw [chord_vec, screw, helix]
  simp only [vec_apply_zero, vec_apply_one, vec_apply_two, ha, Real.cos_neg, Real.sin_neg]
  rw [vec_eq_iff]
  exact ⟨by ring, by linear_combination b * h, by ring⟩

/-- Halfway between its middle and its end the helix is at the height `b` above the plane of the
first two coordinates. -/
theorem helix_three_quarters (b : ℝ) : helix b (3 / 4) = vec 2 0 b := by
  rw [helix, vec_eq_iff]
  have h : Real.pi * (2 * (3 / 4) - 1) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-! ### The bridge: an arc that passes over or under the centre of the ball -/

/-- The bridge of height `h` and slope `b`: the arc from `(-4, -b, 0)` to `(4, b, 0)` that passes
through the point `(0, 0, h)`, a parabola in the vertical plane through its two ends. -/
noncomputable def bridge (h b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (4 * (2 * t - 1)) (b * (2 * t - 1)) (h * (1 - (2 * t - 1) ^ 2))

/-- The velocity of the bridge. -/
theorem hasDerivAt_bridge (h b t : ℝ) :
    HasDerivAt (bridge h b) (vec 8 (2 * b) (-(4 * h * (2 * t - 1)))) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have h1 : HasDerivAt (fun t : ℝ => 4 * (2 * t - 1)) 8 t := by
    have := h0.const_mul 4
    exact this.congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => b * (2 * t - 1)) (2 * b) t := by
    have := h0.const_mul b
    exact this.congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - (2 * t - 1) ^ 2)) (-(4 * h * (2 * t - 1))) t := by
    have := ((h0.pow 2).const_sub 1).const_mul h
    exact this.congr_deriv (by norm_num; ring)
  exact hasDerivAt_vec h1 h2 h3

/-- The velocity of the bridge. -/
theorem deriv_bridge (h b t : ℝ) :
    deriv (bridge h b) t = vec 8 (2 * b) (-(4 * h * (2 * t - 1))) :=
  (hasDerivAt_bridge h b t).deriv

/-- The bridge is a smooth curve. -/
theorem contDiff_bridge (h b : ℝ) : ContDiff ℝ ∞ (bridge h b) := by
  unfold bridge
  exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

/-- The distance of a point of the bridge from the origin. -/
theorem dist_bridge_sq (h b t : ℝ) : dist (bridge h b t) 0 ^ 2 =
    (16 + b ^ 2) * (2 * t - 1) ^ 2 + h ^ 2 * (1 - (2 * t - 1) ^ 2) ^ 2 := by
  rw [bridge, dist_vec_zero_sq]
  ring

/-- Between its ends a bridge of slope `±3` and height at most `1` lies in the open ball of
radius `5` about the origin. -/
theorem bridge_mem_ball {h b t : ℝ} (hb : b ^ 2 = 9) (hh : h ^ 2 ≤ 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    bridge h b t ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 5 := by
  rw [mem_ball]
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [dist_bridge_sq, hb]
  have h1 : 0 < 1 - (2 * t - 1) ^ 2 := by nlinarith [ht.1, ht.2]
  have h2 : 1 - (2 * t - 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  nlinarith [mul_le_mul hh h2 h1.le zero_le_one, mul_pos h1 h1, sq_nonneg h]

/-- The start of the bridge. -/
theorem bridge_zero (h b : ℝ) : bridge h b 0 = vec (-4) (-b) 0 := by
  rw [bridge, vec_eq_iff]
  norm_num

/-- The end of the bridge. -/
theorem bridge_one (h b : ℝ) : bridge h b 1 = vec 4 b 0 := by
  rw [bridge, vec_eq_iff]
  norm_num

/-- The bridge is an immersion. -/
theorem deriv_bridge_ne_zero (h b t : ℝ) : deriv (bridge h b) t ≠ 0 := by
  rw [deriv_bridge, ← vec_zero, Ne, vec_eq_iff]
  norm_num

/-- The bridge is injective. -/
theorem bridge_injective (h b : ℝ) : Function.Injective (bridge h b) := by
  intro t t' e
  obtain ⟨h1, -, -⟩ := vec_eq_iff.1 e
  linarith

/-- A bridge of slope `±3` starts on the sphere of radius `5` about the origin. -/
theorem bridge_zero_mem_sphere (h : ℝ) {b : ℝ} (hb : b ^ 2 = 9) :
    bridge h b 0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 5 := by
  rw [mem_sphere]
  refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
  rw [dist_bridge_sq, hb]
  norm_num

/-- A bridge of slope `±3` ends on the sphere of radius `5` about the origin. -/
theorem bridge_one_mem_sphere (h : ℝ) {b : ℝ} (hb : b ^ 2 = 9) :
    bridge h b 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 5 := by
  rw [mem_sphere]
  refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
  rw [dist_bridge_sq, hb]
  norm_num

/-- A bridge of slope `±3` enters the ball of radius `5` transversally. -/
theorem inner_deriv_bridge_zero (h : ℝ) {b : ℝ} (hb : b ^ 2 = 9) :
    inner ℝ (deriv (bridge h b) 0) (bridge h b 0 - 0) = -50 := by
  rw [deriv_bridge, bridge_zero, sub_zero, inner_vec]
  linarith

/-- A bridge of slope `±3` leaves the ball of radius `5` transversally. -/
theorem inner_deriv_bridge_one (h : ℝ) {b : ℝ} (hb : b ^ 2 = 9) :
    inner ℝ (deriv (bridge h b) 1) (bridge h b 1 - 0) = 50 := by
  rw [deriv_bridge, bridge_one, sub_zero, inner_vec]
  linarith

/-- The bridges of heights `h` and `-h` and of slopes `-3` and `3` do not meet when `h ≠ 0`. -/
theorem bridge_ne_bridge_neg {h : ℝ} (hh : h ≠ 0) (t t' : ℝ) :
    bridge h (-3) t ≠ bridge (-h) 3 t' := by
  intro e
  obtain ⟨h1, h2, h3⟩ := vec_eq_iff.1 e
  have ht : t = t' := by linarith
  subst ht
  have hs : 2 * t - 1 = 0 := by linarith
  rw [hs] at h3
  norm_num at h3
  exact hh (by linarith)

/-- The start and the end of a chord of half length `4` in the first coordinate direction whose
centre is on the second coordinate axis. -/
theorem chord_vec_zero_one (b : ℝ) :
    chord (vec 0 b 0) 4 (vec 1 0 0) 0 = vec (-4) b 0 ∧
      chord (vec 0 b 0) 4 (vec 1 0 0) 1 = vec 4 b 0 := by
  rw [chord_vec, chord_vec, vec_eq_iff, vec_eq_iff]
  norm_num

/-! ### Diffeomorphisms of a ball keep the sphere -/

/-- A smooth map of a closed ball into itself that has a smooth left inverse on the ball maps the
sphere into the sphere: at a point of the open ball the left inverse could not take its largest
distance from the centre. -/
theorem mem_sphere_of_leftInvOn {h g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ContDiffOn ℝ ∞ h (closedBall c r)) (hm : MapsTo h (closedBall c r) (closedBall c r))
    (hg : ContDiffOn ℝ ∞ g (closedBall c r)) (hgm : MapsTo g (closedBall c r) (closedBall c r))
    (hinv : LeftInvOn g h (closedBall c r)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ sphere c r) : h x ∈ sphere c r := by
  have hxB : x ∈ closedBall c r := sphere_subset_closedBall hx
  by_contra hne
  have hy : h x ∈ ball c r := lt_of_le_of_ne (hm hxB) hne
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hy
  have hnhds : closedBall c r ∈ nhds (h x) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
  have hgd : HasFDerivAt g (fderiv ℝ g (h x)) (h x) :=
    (((hg.differentiableOn (by simp)) (h x) (ball_subset_closedBall hy)).differentiableAt
      hnhds).hasFDerivAt
  have hhd : HasFDerivWithinAt h (fderivWithin ℝ h (closedBall c r) x) (closedBall c r) x :=
    ((hh.differentiableOn (by simp)) x hxB).hasFDerivWithinAt
  -- the derivative of the left inverse is a left inverse of the derivative
  have hcomp := hgd.comp_hasFDerivWithinAt x hhd
  have hid : HasFDerivWithinAt (g ∘ h) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))
      (closedBall c r) x :=
    (hasFDerivWithinAt_id x _).congr (fun z hz => hinv hz) (hinv hxB)
  have hD := (uniqueDiffWithinAt_closedBall hr hxB).eq hcomp hid
  have h4 : fderiv ℝ g (h x) (fderivWithin ℝ h (closedBall c r) x (x - c)) = x - c := by
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L (x - c)) hD
    simpa using this
  -- the distance of the left inverse from the centre is largest at `h x`
  have h2 : ‖g (h x) - c‖ = r := by rw [hinv hxB, ← dist_eq_norm]; exact hx
  have hmax : IsLocalMax (fun z => ‖g z - c‖ ^ 2) (h x) := by
    filter_upwards [hnhds] with z hz
    have h1 : ‖g z - c‖ ≤ r := by rw [← dist_eq_norm]; exact hgm hz
    show ‖g z - c‖ ^ 2 ≤ ‖g (h x) - c‖ ^ 2
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hzero := hmax.hasFDerivAt_eq_zero ((hgd.sub_const c).norm_sq)
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
    L (fderivWithin ℝ h (closedBall c r) x (x - c))) hzero
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    zero_apply, h4, hinv hxB, real_inner_self_eq_norm_sq] at h3
  have h5 : ‖x - c‖ = r := by rw [← dist_eq_norm]; exact hx
  rw [h5] at h3
  have h6 : (2 : ℝ) * r ^ 2 = 0 := by exact_mod_cast h3
  nlinarith

/-! ### A curve with a cusp -/

/-- The cuspidal curve `y² = (80 / 27) x³` in the plane of the first two coordinates, run from
`(3 / 5, -4 / 5, 0)` through its cusp at the origin to `(3 / 5, 4 / 5, 0)`. -/
noncomputable def cusp (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (3 / 5 * (2 * t - 1) ^ 2) (4 / 5 * (2 * t - 1) ^ 3) 0

/-- The velocity of the cuspidal curve. -/
theorem hasDerivAt_cusp (t : ℝ) :
    HasDerivAt cusp (vec (12 / 5 * (2 * t - 1)) (24 / 5 * (2 * t - 1) ^ 2) 0) t := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have h1 : HasDerivAt (fun t : ℝ => 3 / 5 * (2 * t - 1) ^ 2) (12 / 5 * (2 * t - 1)) t := by
    have := (h0.pow 2).const_mul (3 / 5)
    exact this.congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun t : ℝ => 4 / 5 * (2 * t - 1) ^ 3) (24 / 5 * (2 * t - 1) ^ 2) t := by
    have := (h0.pow 3).const_mul (4 / 5)
    exact this.congr_deriv (by norm_num; ring)
  exact hasDerivAt_vec h1 h2 (hasDerivAt_const t 0)

/-- The velocity of the cuspidal curve. -/
theorem deriv_cusp (t : ℝ) :
    deriv cusp t = vec (12 / 5 * (2 * t - 1)) (24 / 5 * (2 * t - 1) ^ 2) 0 :=
  (hasDerivAt_cusp t).deriv

/-- The cuspidal curve is smooth. -/
theorem contDiff_cusp : ContDiff ℝ ∞ cusp := by
  unfold cusp
  exact contDiff_vec (by fun_prop) (by fun_prop) contDiff_const

/-- The cuspidal curve is injective. -/
theorem cusp_injective : Function.Injective cusp := by
  intro t t' h
  obtain ⟨-, h2, -⟩ := vec_eq_iff.1 h
  have h3 : (2 * t - 1) ^ 3 = (2 * t' - 1) ^ 3 := by linarith
  have := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective h3
  linarith

/-- Between its ends the cuspidal curve lies in the open unit ball. -/
theorem cusp_mem_ball {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cusp t ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [cusp, vec_mem_ball_iff]
  have h1 : (2 * t - 1) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h0 : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

/-- The cuspidal curve starts on the unit sphere. -/
theorem cusp_zero_mem_sphere : cusp 0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [cusp, vec_mem_sphere_iff]; norm_num

/-- The cuspidal curve ends on the unit sphere. -/
theorem cusp_one_mem_sphere : cusp 1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [cusp, vec_mem_sphere_iff]; norm_num

/-- The cuspidal curve enters the unit ball transversally. -/
theorem inner_deriv_cusp_zero : inner ℝ (deriv cusp 0) (cusp 0 - 0) = -(132 / 25) := by
  rw [deriv_cusp, sub_zero, cusp, inner_vec]; norm_num

/-- The cuspidal curve leaves the unit ball transversally. -/
theorem inner_deriv_cusp_one : inner ℝ (deriv cusp 1) (cusp 1 - 0) = 132 / 25 := by
  rw [deriv_cusp, sub_zero, cusp, inner_vec]; norm_num

/-- The cusp of the cuspidal curve is the origin. -/
theorem cusp_half : cusp (1 / 2) = 0 := by
  rw [cusp, ← vec_zero, vec_eq_iff]; norm_num

/-- The points of the cuspidal curve lie on the cubic `y² = (80 / 27) x³` in the half plane
`0 ≤ x` of the plane of the first two coordinates. -/
theorem cusp_mem_cubic (t : ℝ) :
    0 ≤ cusp t 0 ∧ cusp t 1 ^ 2 = 80 / 27 * cusp t 0 ^ 3 ∧ cusp t 2 = 0 := by
  simp only [cusp, vec_apply_zero, vec_apply_one, vec_apply_two]
  exact ⟨by positivity, by ring, trivial⟩

/-- A differentiable curve on the cubic `y² = (80 / 27) x³` has velocity zero when it passes
through the cusp of the cubic. -/
theorem deriv_eq_zero_of_mem_cubic {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hγ : DifferentiableAt ℝ γ t₀) (h0 : γ t₀ = 0)
    (hC : ∀ᶠ t in nhds t₀, 0 ≤ γ t 0 ∧ γ t 1 ^ 2 = 80 / 27 * γ t 0 ^ 3 ∧ γ t 2 = 0) :
    deriv γ t₀ = 0 := by
  have hd : ∀ i : Fin 3, HasDerivAt (fun t => γ t i) (deriv γ t₀ i) t₀ := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ hγ.hasDerivAt
  have hz : ∀ i : Fin 3, γ t₀ i = 0 := fun i => by rw [h0]; rfl
  -- the first coordinate has a local minimum
  have h1 : deriv γ t₀ 0 = 0 := by
    have hmin : IsLocalMin (fun t => γ t 0) t₀ := hC.mono fun t ht => by
      show γ t₀ 0 ≤ γ t 0
      rw [hz 0]
      exact ht.1
    exact hmin.hasDerivAt_eq_zero (hd 0)
  -- the third coordinate vanishes
  have h3 : deriv γ t₀ 2 = 0 := by
    have hc : HasDerivAt (fun t => γ t 2) 0 t₀ :=
      (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq (hC.mono fun t ht => ht.2.2)
    exact (hd 2).unique hc
  -- the second coordinate is at most the first near the cusp
  have h2 : deriv γ t₀ 1 = 0 := by
    have hx0 : HasDerivAt (fun t => γ t 0) 0 t₀ := h1 ▸ hd 0
    have hxo : (fun t => γ t 0) =o[nhds t₀] fun t => t - t₀ := by
      have := hasDerivAt_iff_isLittleO.1 hx0
      simpa [hz 0] using this
    have hsmall : ∀ᶠ t in nhds t₀, γ t 0 < 27 / 80 :=
      (hd 0).continuousAt.eventually_lt continuousAt_const (by rw [hz 0]; norm_num)
    have hyO : (fun t => γ t 1) =O[nhds t₀] fun t => γ t 0 := by
      refine Asymptotics.IsBigO.of_bound 1 ((hC.and hsmall).mono fun t ht => ?_)
      obtain ⟨⟨hx, hy, -⟩, hs⟩ := ht
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine sq_le_sq.1 ?_
      have hs' : 0 ≤ 27 / 80 - γ t 0 := by linarith
      nlinarith [mul_nonneg (sq_nonneg (γ t 0)) hs']
    have hyo : HasDerivAt (fun t => γ t 1) 0 t₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [hz 1] using hyO.trans_isLittleO hxo
    exact (hd 1).unique hyo
  ext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

end Knot.BallCurve
