/-
Two straight strands of a loop on the torus which cross, with raised and tilted bands.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Crossing.Ball
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Extend
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Shear

/-!
# A crossing of two straight strands at a scale

In a loop of configurations of the circle times a line two strands are straight near the angle
`θ₀`, cross at the point `Y₀` of the circle, and the other strands keep clear of that point and
the heights between them.  At a small scale `c` the two strands are raised by small hills and
their cross-sections tilted, so that in the ball of the crossing they are the standard picture.

## Main definitions and results

* `Homfly.TorusLoop.CrossingScale`: the data of the crossing at a scale.
* `Homfly.TorusLoop.CrossingScale.isTilt`, `Homfly.TorusLoop.CrossingScale.isWidth`: the tilted
  bands of the raised strands.
-/

noncomputable section

namespace Homfly.TorusLoop

open Skein Set
open scoped ContDiff Topology

variable {n : ℕ}

/-- A crossing at the scale `c` of the straight strands `a` and `b` of slopes `p < q` of a loop:
near the angle `θ₀` they meet at `Y₀` only, their heights are within `B` of `H₀`, and every other
strand near that point is further than `B` from `H₀`. -/
structure CrossingScale (π : Equiv.Perm (Fin n)) (m : Fin n → ℤ) (y h : Fin n → ℝ → ℝ) where
  /-- The strand of smaller slope. -/
  a : Fin n
  /-- The strand of larger slope. -/
  b : Fin n
  /-- The angle of the crossing. -/
  θ₀ : ℝ
  /-- The point of the crossing on the second circle. -/
  Y₀ : ℝ
  /-- The height of the crossing. -/
  H₀ : ℝ
  /-- The smaller slope. -/
  p : ℝ
  /-- The larger slope. -/
  q : ℝ
  /-- The size of the hills. -/
  μ : ℝ
  /-- The heights kept free for the crossing. -/
  B : ℝ
  /-- The scale. -/
  c : ℝ
  /-- The radius of the cut-offs in units of the scale. -/
  R : ℝ
  /-- The loop. -/
  loop : IsLoop π y h
  /-- The lifts with their windings. -/
  lift : ∀ k θ, y k (θ + 2 * Real.pi) = y (π k) θ + 2 * Real.pi * m k
  /-- Two strands cross. -/
  ne : a ≠ b
  /-- The slopes differ. -/
  slope : p < q
  /-- The scale is positive. -/
  pos : 0 < c
  /-- The hills are not flat. -/
  pos_height : 0 < μ
  /-- The radius is large. -/
  radius : 12 ≤ R
  /-- The cut-off varies slowly. -/
  deriv_plateau : ∀ u, |deriv (plateau R) u| < 4
  /-- The window is small. -/
  small : (|p| + |q| + 1) * (5 * R * c) < 1 / 4
  /-- The first strand is straight in the window. -/
  line_a : ∀ θ, |θ - θ₀| ≤ 5 * R * c → y a θ = Y₀ + p * (θ - θ₀)
  /-- The second strand is straight in the window. -/
  line_b : ∀ θ, |θ - θ₀| ≤ 5 * R * c → y b θ = Y₀ + q * (θ - θ₀)
  /-- The heights of the crossing strands in the window. -/
  bound : ∀ θ, |θ - θ₀| ≤ 5 * R * c → |h a θ - H₀| ≤ B ∧ |h b θ - H₀| ≤ B
  /-- The hills fit in the free heights. -/
  bound_height : 3 * μ ≤ B
  /-- The other strands keep clear. -/
  clear : ∀ k, k ≠ a → k ≠ b → ∀ θ τ, |θ - θ₀| ≤ 5 * R * c →
    |τ| ≤ (|p| + |q| + 1) * (5 * R * c) → Circle.exp (y k θ) = Circle.exp (Y₀ + τ) →
      B < |h k θ - H₀|
  /-- The width is good for the loop. -/
  width : IsWidth y h (c * (q - p) / 4)

namespace CrossingScale

variable {π : Equiv.Perm (Fin n)} {m : Fin n → ℤ} {y h : Fin n → ℝ → ℝ}
  (C : CrossingScale π m y h)

/-- The half-width of the bands. -/
def ε : ℝ := C.c * (C.q - C.p) / 4

/-- The start of the turn about the crossing. -/
def σ : ℝ := C.θ₀ - Real.pi

/-- The angle from the crossing in units of the scale. -/
def coord (θ : ℝ) : ℝ := (θ - C.θ₀) / C.c

/-- It is `1` on the strand `a`, `-1` on the strand `b` and `0` on the others. -/
def sgn (k : Fin n) : ℝ := if k = C.a then 1 else if k = C.b then -1 else 0

/-- The tilts near the crossing. -/
def tiltFun (k : Fin n) (θ : ℝ) : ℝ := C.sgn k * (C.c / 4 * plateau C.R (C.coord θ))

/-- The heights near the crossing: hills of height `κ μ` up on `a` and down on `b`. -/
def heightFun (κ : ℝ) (k : Fin n) (θ : ℝ) : ℝ :=
  h k θ + C.sgn k * C.sgn k * plateau (2 * C.R) (C.coord θ) *
    (C.H₀ + κ * C.sgn k * C.μ * hill (C.coord θ) - h k θ)

/-- The tilts. -/
def tilt (k : Fin n) (θ : ℝ) : ℝ := extend π 0 C.σ C.tiltFun k θ

/-- The heights. -/
def height (κ : ℝ) (k : Fin n) (θ : ℝ) : ℝ := extend π 0 C.σ (C.heightFun κ) k θ

theorem R_pos : 0 < C.R := by linarith [C.radius]

theorem sgn_a : C.sgn C.a = 1 := if_pos rfl

theorem sgn_b : C.sgn C.b = -1 := by rw [sgn, if_neg C.ne.symm, if_pos rfl]

theorem sgn_other {k : Fin n} (ha : k ≠ C.a) (hb : k ≠ C.b) : C.sgn k = 0 := by
  rw [sgn, if_neg ha, if_neg hb]

theorem sgn_cases (k : Fin n) : k = C.a ∨ k = C.b ∨ C.sgn k = 0 := by
  by_cases ha : k = C.a
  · exact Or.inl ha
  by_cases hb : k = C.b
  · exact Or.inr (Or.inl hb)
  exact Or.inr (Or.inr (C.sgn_other ha hb))

/-- The sign has absolute value at most `1`. -/
theorem abs_sgn_le (k : Fin n) : |C.sgn k| ≤ 1 := by
  rcases C.sgn_cases k with rfl | rfl | e
  · rw [C.sgn_a, abs_one]
  · rw [C.sgn_b, abs_neg, abs_one]
  · rw [e, abs_zero]
    exact zero_le_one

/-- The window in units of the scale. -/
theorem abs_coord (θ : ℝ) : |C.coord θ| = |θ - C.θ₀| / C.c := by
  rw [coord, abs_div, abs_of_pos C.pos]

/-- The window is short. -/
theorem window_lt : 5 * C.R * C.c < 1 / 4 := by
  have h0 : 0 ≤ (|C.p| + |C.q|) * (5 * C.R * C.c) :=
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by nlinarith [C.radius, C.pos])
  linarith [C.small]

/-- The half-width is at most the scale times the sum of the slopes over `4`. -/
theorem ε_le : C.ε ≤ C.c * (|C.p| + |C.q|) / 4 := by
  rw [ε]
  gcongr
  · exact C.pos.le
  · linarith [neg_abs_le C.p, le_abs_self C.q]

/-- The half-width is positive. -/
theorem ε_pos : 0 < C.ε := C.width.1

/-- Away from the window nothing is changed. -/
theorem fun_eq_of_far (κ : ℝ) (k : Fin n) {θ : ℝ} (hθ : 4 * C.R * C.c ≤ |θ - C.θ₀|) :
    C.tiltFun k θ = 0 ∧ C.heightFun κ k θ = h k θ := by
  have hu : 2 * (2 * C.R) ≤ |C.coord θ| := by
    rw [C.abs_coord, le_div_iff₀ C.pos]
    linarith
  have hR := C.R_pos
  constructor
  · rw [tiltFun, plateau_eq_zero hR (by linarith), mul_zero, mul_zero]
  · rw [heightFun, plateau_eq_zero (by linarith) (by linarith), mul_zero, zero_mul, add_zero]

/-- In the turn about the crossing the tilts and heights are given by the formulas. -/
theorem turn_eq (κ : ℝ) (k : Fin n) {θ : ℝ} (hθ : θ ∈ Ico C.σ (C.σ + 2 * Real.pi)) :
    C.tilt k θ = C.tiltFun k θ ∧ C.height κ k θ = C.heightFun κ k θ :=
  ⟨extend_eq π 0 C.σ _ hθ k, extend_eq π 0 C.σ _ hθ k⟩

/-- A small interval about the crossing lies in its turn. -/
theorem mem_turn {θ : ℝ} (hθ : |θ - C.θ₀| ≤ 1) : θ ∈ Ico C.σ (C.σ + 2 * Real.pi) := by
  rw [abs_le] at hθ
  constructor <;> unfold σ <;> linarith [Real.two_le_pi]

/-- The tilts go on by turns. -/
theorem tilt_add_two_pi (k : Fin n) (θ : ℝ) :
    C.tilt k (θ + 2 * Real.pi) = C.tilt (π k) θ :=
  extend_zero_add_two_pi π C.σ _ k θ

/-- The heights go on by turns. -/
theorem height_add_two_pi (κ : ℝ) (k : Fin n) (θ : ℝ) :
    C.height κ k (θ + 2 * Real.pi) = C.height κ (π k) θ :=
  extend_zero_add_two_pi π C.σ _ k θ

/-- The tilts are smooth. -/
theorem contDiff_tilt (k : Fin n) : ContDiff ℝ ∞ (C.tilt k) := by
  refine contDiff_extend (f := C.tiltFun) (fun k => contDiff_const.mul (contDiff_const.mul
    ((contDiff_plateau _).comp ((contDiff_id.sub contDiff_const).div_const _)))) (fun k => ?_) k
  filter_upwards [Metric.ball_mem_nhds C.σ one_pos] with θ hθ
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
  have hπ := Real.two_le_pi
  have hw := C.window_lt
  have hR := C.R_pos
  have hc := C.pos
  have hcR : 0 ≤ C.R * C.c := by positivity
  unfold σ at hθ
  rw [(C.fun_eq_of_far 0 k (θ := θ + 2 * Real.pi) (le_trans (by linarith) (le_abs_self _))).1,
    (C.fun_eq_of_far 0 (π k) (θ := θ) (le_trans (by linarith) (neg_le_abs _))).1]
  simp

/-- The heights are smooth. -/
theorem contDiff_height (κ : ℝ) (k : Fin n) : ContDiff ℝ ∞ (C.height κ k) := by
  have hu : ContDiff ℝ ∞ C.coord := (contDiff_id.sub contDiff_const).div_const _
  refine contDiff_extend (f := C.heightFun κ) (fun k => (C.loop.contDiff_h k).add
    ((contDiff_const.mul ((contDiff_plateau _).comp hu)).mul
      ((contDiff_const.add (contDiff_const.mul (contDiff_hill.comp hu))).sub
        (C.loop.contDiff_h k)))) (fun k => ?_) k
  filter_upwards [Metric.ball_mem_nhds C.σ one_pos] with θ hθ
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ
  have hπ := Real.two_le_pi
  have hw := C.window_lt
  have hcR : 0 ≤ C.R * C.c := mul_nonneg C.R_pos.le C.pos.le
  unfold σ at hθ
  rw [(C.fun_eq_of_far κ k (θ := θ + 2 * Real.pi) (le_trans (by linarith) (le_abs_self _))).2,
    (C.fun_eq_of_far κ (π k) (θ := θ) (le_trans (by linarith) (neg_le_abs _))).2, C.loop.shift_h]
  simp

/-- The tilts are at most a quarter of the scale. -/
theorem abs_tilt_le (k : Fin n) (θ : ℝ) : |C.tilt k θ| ≤ C.c / 4 := by
  obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn C.σ θ
  rw [shift_zpow (f := C.tilt) C.tilt_add_two_pi, (C.turn_eq 0 _ hθ₁).1, tiltFun, abs_mul,
    abs_mul, abs_of_pos (show (0 : ℝ) < C.c / 4 by linarith [C.pos])]
  have h1 := C.abs_sgn_le ((π ^ j) k)
  have h2 := plateau_mem C.R (C.coord θ₁)
  rw [abs_of_nonneg h2.1]
  calc |C.sgn ((π ^ j) k)| * (C.c / 4 * plateau C.R (C.coord θ₁))
      ≤ 1 * (C.c / 4 * 1) := by
        refine mul_le_mul h1 (mul_le_mul_of_nonneg_left h2.2 (by linarith [C.pos])) ?_ zero_le_one
        exact mul_nonneg (by linarith [C.pos]) h2.1
    _ = C.c / 4 := by ring

/-- The slopes of the tilts are less than `1`. -/
theorem abs_deriv_tilt_lt (k : Fin n) (θ : ℝ) : |deriv (C.tilt k) θ| < 1 := by
  obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn C.σ θ
  have hper : deriv (C.tilt k) (θ₁ + j * (2 * Real.pi)) = deriv (C.tilt ((π ^ j) k)) θ₁ := by
    have e : (fun x => C.tilt k (x + j * (2 * Real.pi))) = C.tilt ((π ^ j) k) :=
      funext fun x => shift_zpow (f := C.tilt) C.tilt_add_two_pi j k x
    rw [← deriv_comp_add_const, e]
  rw [hper]
  set k' := (π ^ j) k
  have hd : ∀ x, HasDerivAt (C.tiltFun k')
      (C.sgn k' * (C.c / 4 * (deriv (plateau C.R) (C.coord x) * (1 / C.c)))) x := fun x =>
    ((((contDiff_plateau C.R).differentiable (by simp) (C.coord x)).hasDerivAt.comp x
      (((hasDerivAt_id x).sub_const C.θ₀).div_const C.c)).const_mul _).const_mul _
  have heq : deriv (C.tilt k') θ₁ = deriv (C.tiltFun k') θ₁ := by
    rcases hθ₁.1.eq_or_lt with e | e
    · -- at the start of the turn both vanish on a neighbourhood
      subst e
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Metric.ball_mem_nhds C.σ one_pos] with x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hπ := Real.two_le_pi
      have hw := C.window_lt
      have hcR : 0 ≤ C.R * C.c := mul_nonneg C.R_pos.le C.pos.le
      have hxσ : x - (C.θ₀ - Real.pi) < 1 := hx.2
      have hxσ' : -1 < x - (C.θ₀ - Real.pi) := hx.1
      rcases le_or_gt C.σ x with hle | hlt
      · exact (C.turn_eq 0 k' ⟨hle, by unfold σ; linarith⟩).1
      · unfold σ at hlt
        have e1 := C.tilt_add_two_pi (π⁻¹ k') x
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at e1
        rw [← e1, (C.turn_eq 0 _ ⟨by unfold σ; linarith, by unfold σ; linarith⟩).1,
          (C.fun_eq_of_far 0 _ (θ := x + 2 * Real.pi) (le_trans (by linarith) (le_abs_self _))).1,
          (C.fun_eq_of_far 0 _ (θ := x) (le_trans (by linarith) (neg_le_abs _))).1]
    · refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds e hθ₁.2] with x hx
      exact (C.turn_eq 0 k' ⟨hx.1.le, hx.2⟩).1
  rw [heq, (hd θ₁).deriv]
  have hc := C.pos
  rw [abs_mul, show C.c / 4 * (deriv (plateau C.R) (C.coord θ₁) * (1 / C.c)) =
    deriv (plateau C.R) (C.coord θ₁) / 4 by field_simp, abs_div, abs_of_pos (four_pos (α := ℝ))]
  have h1 := C.abs_sgn_le k'
  have h2 := C.deriv_plateau (C.coord θ₁)
  nlinarith [abs_nonneg (deriv (plateau C.R) (C.coord θ₁)), abs_nonneg (C.sgn k')]

end CrossingScale

end Homfly.TorusLoop
