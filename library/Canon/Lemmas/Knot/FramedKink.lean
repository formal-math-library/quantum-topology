/-
A kink around an axis adds one turn to the blackboard framing.
-/
import Canon.Lemmas.Knot.ArcReplace
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Braid.Braided

/-!
# A kink around the axis and the blackboard framing

Let `K` be a link in `ℝ³` that is braided about the vertical axis, so that the vertical unit
vector is nowhere tangent to it and defines the blackboard framing of the projection along the
axis.  Suppose that an arc of one component runs on a cylinder around the axis, with strictly
monotone height, and that nothing else of the link lies in the solid cylinder.  Letting the arc
wind once more around the axis gives a new braided link; with its blackboard framing it is
isotopic, as a framed link, to `K` with a field that makes one full turn around `K` relative to
the blackboard framing, in a direction determined by the direction of the height along the arc.

## Main definitions and results

* `Knot.FramedKink.out`: the horizontal vector `(v₁, -v₀, 0)`, the vector product of `v` with
  the vertical unit vector.
* `Knot.FramedKink.exists_kinkLink`: the link with one more turn around the axis.
* `Knot.FramedKink.isotopic_kink`: the framed isotopy described above.
* `Braid.IsKinkWindow.exists_kink`: a kink window of a braided link gives a braided link whose
  vertical field is the vertical field of the given link with one more twist.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace FramedKink

/-! ### Horizontal normals -/

/-- The horizontal vector `(v₁, -v₀, 0)`: the vector product of `v` with the vertical unit
vector.  For the velocity of a curve that runs counterclockwise around the vertical axis it
points away from the axis. -/
noncomputable def out (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 1, -v 0, 0]

/-- The first coordinate of `out v`. -/
theorem out_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : out v 0 = v 1 := rfl

/-- The second coordinate of `out v`. -/
theorem out_apply_one (v : EuclideanSpace ℝ (Fin 3)) : out v 1 = -v 0 := rfl

/-- The third coordinate of `out v`. -/
theorem out_apply_two (v : EuclideanSpace ℝ (Fin 3)) : out v 2 = 0 := rfl

/-- The vector `out (g t)` depends smoothly on `t` if `g t` does. -/
theorem contDiff_out {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → EuclideanSpace ℝ (Fin 3)} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => out (g x) := by
  rw [contDiff_euclidean]
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x => g x j := fun j => (contDiff_euclidean.1 hg) j
  intro i
  fin_cases i
  · exact hp 1
  · exact (hp 0).neg
  · exact contDiff_const

/-- A vector with positive angular velocity about the vertical axis is not horizontal zero: the
squared distance of its base point from the axis is positive. -/
theorem sq_add_sq_pos_of_angular_pos {x y x' y' : ℝ} (h : 0 < x * y' - y * x') :
    0 < x ^ 2 + y ^ 2 := by
  by_contra hcon
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  rw [hx, hy] at h
  simp at h

/-- Let `T` be a velocity at the point `P` with positive angular velocity about the vertical
axis.  A convex combination of the vertical unit vector and of `ε • out P`, with weight `s` on
the second, is not a multiple of `T`, provided the height moves in the direction of the sign
`ε` whenever `s ≠ 0`. -/
theorem lift_ne_smul {P T : EuclideanSpace ℝ (Fin 3)} {s ε : ℝ}
    (hω : 0 < P 0 * T 1 - P 1 * T 0) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq : s ≠ 0 → 0 < ε * T 2)
    (c : ℝ) :
    (1 - s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + (s * ε) • out P ≠ c • T := by
  intro h
  have h0 : s * ε * P 1 = c * T 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [out_apply_zero] using this
  have h1 : -(s * ε * P 0) = c * T 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa [out_apply_one] using this
  have h2 : 1 - s = c * T 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simpa [out_apply_two] using this
  have key : (1 - s) * (P 0 * T 1 - P 1 * T 0) + s * (ε * T 2) * (P 0 ^ 2 + P 1 ^ 2) = 0 := by
    linear_combination (P 0 * T 1 - P 1 * T 0) * h2 - T 2 * P 0 * h1 + T 2 * P 1 * h0
  have hP := sq_add_sq_pos_of_angular_pos hω
  rcases eq_or_lt_of_le hs0 with hs | hs
  · rw [← hs] at key
    simp at key
    linarith
  · have h3 : 0 < s * (ε * T 2) * (P 0 ^ 2 + P 1 ^ 2) :=
      mul_pos (mul_pos hs (hq hs.ne')) hP
    have h4 : 0 ≤ (1 - s) * (P 0 * T 1 - P 1 * T 0) := mul_nonneg (by linarith) hω.le
    linarith

/-- The vertical unit vector is not a multiple of a velocity with positive angular velocity
about the vertical axis. -/
theorem single_ne_smul {P T : EuclideanSpace ℝ (Fin 3)} (hω : 0 < P 0 * T 1 - P 1 * T 0)
    (c : ℝ) : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ c • T := by
  have h := lift_ne_smul (s := 0) (ε := 1) hω le_rfl zero_le_one (fun h => absurd rfl h) c
  simpa using h

/-- Let `T` be a velocity at a point `P` that moves around the vertical axis at constant
distance from it, with positive angular velocity, while the height moves in the direction of the
sign `ε`.  Then no convex combination of `ε • out (rotZ α P)` and of the vector
`cos (ε α) • e + sin (ε α) • out T`, where `e` is the vertical unit vector, is a multiple of
`T`. -/
theorem turn_ne_smul {P T : EuclideanSpace ℝ (Fin 3)} {α ε u : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hω : 0 < P 0 * T 1 - P 1 * T 0) (hr : P 0 * T 0 + P 1 * T 1 = 0) (hq : 0 < ε * T 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (c : ℝ) :
    (1 - u) • (ε • out (rotZ α P)) +
        u • (Real.cos (ε * α) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          Real.sin (ε * α) • out T) ≠ c • T := by
  intro h
  have hcs : Real.cos (ε * α) = Real.cos α := by rcases hε with rfl | rfl <;> simp
  have hsn : Real.sin (ε * α) = ε * Real.sin α := by rcases hε with rfl | rfl <;> simp
  rw [hcs, hsn] at h
  have h0 : (1 - u) * (ε * (Real.sin α * P 0 + Real.cos α * P 1)) + u * (ε * Real.sin α * T 1) =
      c * T 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [out_apply_zero, rotZ_apply_one] using this
  have h1 : (1 - u) * (ε * -(Real.cos α * P 0 - Real.sin α * P 1)) +
      u * (ε * Real.sin α * -T 0) = c * T 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa [out_apply_one, rotZ_apply_zero] using this
  have h2 : u * Real.cos α = c * T 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simpa [out_apply_two] using this
  have e1 : ε * Real.sin α *
      ((1 - u) * (P 0 ^ 2 + P 1 ^ 2) + u * (P 0 * T 1 - P 1 * T 0)) = 0 := by
    linear_combination P 0 * h0 + P 1 * h1 + c * hr
  have e2 : Real.cos α *
      (u * (T 0 ^ 2 + T 1 ^ 2) + (1 - u) * (ε * T 2) * (P 0 * T 1 - P 1 * T 0)) = 0 := by
    linear_combination (T 0 ^ 2 + T 1 ^ 2) * h2 - T 2 * T 0 * h0 - T 2 * T 1 * h1 +
      T 2 * (1 - u) * ε * Real.sin α * hr
  have hP := sq_add_sq_pos_of_angular_pos hω
  have hT : 0 < T 1 ^ 2 + T 0 ^ 2 :=
    sq_add_sq_pos_of_angular_pos (x := T 1) (y := T 0) (x' := P 1) (y' := P 0) (by linarith)
  have b1 : 0 < (1 - u) * (P 0 ^ 2 + P 1 ^ 2) + u * (P 0 * T 1 - P 1 * T 0) := by
    rcases eq_or_lt_of_le hu0 with hu | hu
    · rw [← hu]
      simpa using hP
    · have h3 := mul_pos hu hω
      have h4 := mul_nonneg (sub_nonneg.2 hu1) hP.le
      linarith
  have b2 : 0 < u * (T 0 ^ 2 + T 1 ^ 2) + (1 - u) * (ε * T 2) * (P 0 * T 1 - P 1 * T 0) := by
    rcases eq_or_lt_of_le hu0 with hu | hu
    · rw [← hu]
      have := mul_pos hq hω
      simpa using this
    · have h3 : 0 < u * (T 0 ^ 2 + T 1 ^ 2) := mul_pos hu (by linarith)
      have h4 := mul_nonneg (mul_nonneg (sub_nonneg.2 hu1) hq.le) hω.le
      linarith
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hsin : Real.sin α = 0 := by
    rcases mul_eq_zero.1 e1 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hε0
      · exact h4
    · exact absurd h3 b1.ne'
  have hcos : Real.cos α = 0 := by
    rcases mul_eq_zero.1 e2 with h3 | h3
    · exact h3
    · exact absurd h3 b2.ne'
  have := Real.cos_sq_add_sin_sq α
  rw [hsin, hcos] at this
  norm_num at this

/-! ### Rotating by a varying angle -/

/-- A rotation about the vertical axis keeps the distance from the axis. -/
theorem rotZ_sq_add_sq (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ p 0 ^ 2 + rotZ θ p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [rotZ_apply_zero, rotZ_apply_one]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- The sine of a whole number of turns vanishes. -/
theorem sin_int_mul_two_pi (m : ℤ) : Real.sin (m * (2 * Real.pi)) = 0 := by
  rw [Real.sin_periodic.int_mul_eq m, Real.sin_zero]

/-- The rotation by a whole number of turns is the identity. -/
theorem rotZ_int_mul_two_pi (m : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ (m * (2 * Real.pi)) p = p := by
  rw [rotZ_apply]
  ext i
  fin_cases i <;> simp [Real.cos_int_mul_two_pi, sin_int_mul_two_pi]

/-- Adding a full turn to the angle does not change the rotation. -/
theorem rotZ_add_two_pi (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotZ (θ + 2 * Real.pi) p = rotZ θ p := by
  rw [rotZ_apply, rotZ_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The coordinates of the velocity of a curve rotated about the vertical axis by a varying
angle. -/
theorem deriv_rotZ_comp {α : ℝ → ℝ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α)
    (hκ : ContDiff ℝ ∞ κ) (t : ℝ) :
    deriv (fun t => rotZ (α t) (κ t)) t 0 =
        Real.cos (α t) * deriv κ t 0 - Real.sin (α t) * deriv κ t 1 -
          deriv α t * rotZ (α t) (κ t) 1 ∧
      deriv (fun t => rotZ (α t) (κ t)) t 1 =
        Real.sin (α t) * deriv κ t 0 + Real.cos (α t) * deriv κ t 1 +
          deriv α t * rotZ (α t) (κ t) 0 ∧
      deriv (fun t => rotZ (α t) (κ t)) t 2 = deriv κ t 2 := by
  have hγ : DifferentiableAt ℝ (fun t => rotZ (α t) (κ t)) t :=
    ((contDiff_rotZ_comp hα hκ).differentiable (by simp)) t
  have hκd : DifferentiableAt ℝ κ t := (hκ.differentiable (by simp)) t
  have hαd : HasDerivAt α (deriv α t) t := ((hα.differentiable (by simp)) t).hasDerivAt
  have hk : ∀ j : Fin 3, HasDerivAt (fun t => κ t j) (deriv κ t j) t := by
    intro j
    rw [deriv_euclidean_apply hκd j]
    exact ((contDiff_euclidean.1 hκ j).differentiable (by simp) t).hasDerivAt
  have hc : HasDerivAt (fun t => Real.cos (α t)) (-Real.sin (α t) * deriv α t) t :=
    (Real.hasDerivAt_cos _).comp t hαd
  have hs : HasDerivAt (fun t => Real.sin (α t)) (Real.cos (α t) * deriv α t) t :=
    (Real.hasDerivAt_sin _).comp t hαd
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_euclidean_apply hγ 0]
    have h : HasDerivAt (fun t => rotZ (α t) (κ t) 0) _ t := (hc.mul (hk 0)).sub (hs.mul (hk 1))
    rw [h.deriv, rotZ_apply_one]
    ring
  · rw [deriv_euclidean_apply hγ 1]
    have h : HasDerivAt (fun t => rotZ (α t) (κ t) 1) _ t := (hs.mul (hk 0)).add (hc.mul (hk 1))
    rw [h.deriv, rotZ_apply_zero]
    ring
  · rw [deriv_euclidean_apply hγ 2]
    have h : HasDerivAt (fun t => rotZ (α t) (κ t) 2) _ t := hk 2
    rw [h.deriv]

/-- The angular velocity about the vertical axis of a curve rotated by a varying angle is the
angular velocity of the curve plus the rate of the angle times the squared distance from the
axis. -/
theorem angular_rotZ_comp {α : ℝ → ℝ} {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α)
    (hκ : ContDiff ℝ ∞ κ) (t : ℝ) :
    rotZ (α t) (κ t) 0 * deriv (fun t => rotZ (α t) (κ t)) t 1 -
        rotZ (α t) (κ t) 1 * deriv (fun t => rotZ (α t) (κ t)) t 0 =
      κ t 0 * deriv κ t 1 - κ t 1 * deriv κ t 0 + deriv α t * (κ t 0 ^ 2 + κ t 1 ^ 2) := by
  obtain ⟨h0, h1, -⟩ := deriv_rotZ_comp hα hκ t
  rw [h0, h1]
  simp only [rotZ_apply_zero, rotZ_apply_one]
  linear_combination (κ t 0 * deriv κ t 1 - κ t 1 * deriv κ t 0 +
    deriv α t * (κ t 0 ^ 2 + κ t 1 ^ 2)) * Real.cos_sq_add_sin_sq (α t)

/-- The derivative of a monotone function is nonnegative. -/
theorem deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) : 0 ≤ deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · have h := hd.hasDerivAt.tendsto_slope_zero_right
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have h1 : 0 ≤ f (t + x) - f t := sub_nonneg.2 (hf (by linarith))
    exact smul_nonneg (inv_nonneg.2 hx'.le) h1
  · rw [deriv_zero_of_not_differentiableAt hd]

/-! ### A periodic bump -/

/-- For `a < a' < b' < b < a + 2π` there is a smooth `2π`-periodic function with values in
`[0, 1]` that is `1` on `[a', b']` and vanishes outside the translates of `(a, b)` by the
multiples of `2π`. -/
theorem exists_periodic_bump {a a' b' b : ℝ} (h1 : a < a') (h2 : a' < b') (h3 : b' < b)
    (h4 : b < a + 2 * Real.pi) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ Function.Periodic l (2 * Real.pi) ∧ (∀ t, 0 ≤ l t) ∧
      (∀ t, l t ≤ 1) ∧ (∀ t ∈ Set.Icc a' b', l t = 1) ∧
      ∀ t, l t ≠ 0 → ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Set.Ioo a b := by
  set m : ℝ := (a + b) / 2 with hm
  set w : ℝ := (b - a) / 2 with hw
  set w' : ℝ := max (m - a') (b' - m) with hw'
  have hw0 : 0 < w := by rw [hw]; linarith
  have hwpi : w < Real.pi := by rw [hw]; linarith
  have hw'1 : m - a' ≤ w' := le_max_left _ _
  have hw'2 : b' - m ≤ w' := le_max_right _ _
  have hw'0 : 0 < w' := by linarith
  have hw'w : w' < w := by
    rw [hw']
    exact max_lt (by rw [hm, hw]; linarith) (by rw [hm, hw]; linarith)
  have hD : 0 < Real.cos w' - Real.cos w :=
    sub_pos.2 (Real.cos_lt_cos_of_nonneg_of_le_pi hw'0.le hwpi.le hw'w)
  refine ⟨fun t => Real.smoothTransition
    ((Real.cos (t - m) - Real.cos w) / (Real.cos w' - Real.cos w)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  · intro t
    have : t + 2 * Real.pi - m = t - m + 2 * Real.pi := by ring
    simp only [this, Real.cos_add_two_pi]
  · intro t
    exact Real.smoothTransition.nonneg _
  · intro t
    exact Real.smoothTransition.le_one _
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hD]
    have habs : |t - m| ≤ w' := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t - m)) (by linarith) habs
    rw [Real.cos_abs] at this
    linarith
  · intro t ht
    have hpos : 0 < (Real.cos (t - m) - Real.cos w) / (Real.cos w' - Real.cos w) := by
      by_contra hcon
      exact ht (Real.smoothTransition.zero_of_nonpos (not_lt.1 hcon))
    have hcos : Real.cos w < Real.cos (t - m) := by
      have := (div_pos_iff_of_pos_right hD).1 hpos
      linarith
    obtain ⟨k, y₀, hy₀, hy⟩ := Braid.exists_int_mul_add_mem_Ico (t - m + Real.pi)
    have hyc : Real.cos (y₀ - Real.pi) = Real.cos (t - m) := by
      have : y₀ - Real.pi = t - m - k * (2 * Real.pi) := by linarith
      rw [this, Real.cos_sub_int_mul_two_pi]
    have habs : |y₀ - Real.pi| < w := by
      by_contra hcon
      have h5 : |y₀ - Real.pi| ≤ Real.pi := abs_le.2 ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
      have := Real.cos_le_cos_of_nonneg_of_le_pi hw0.le h5 (not_lt.1 hcon)
      rw [Real.cos_abs, hyc] at this
      linarith
    rw [abs_lt] at habs
    refine ⟨-k, ?_, ?_⟩
    · push_cast
      rw [hm, hw] at *
      linarith
    · push_cast
      rw [hm, hw] at *
      linarith

/-! ### The solid cylinder -/

/-- The solid cylinder of radius `ρ` around the vertical axis is convex. -/
theorem convex_solidCylinder (ρ : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ ρ ^ 2} := by
  intro p hp q hq s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have e0 : (s • p + t • q) 0 = s * p 0 + t * q 0 := by simp
  have e1 : (s • p + t • q) 1 = s * p 1 + t * q 1 := by simp
  rw [e0, e1]
  have hs' : s = 1 - t := by linarith
  subst hs'
  have key : ((1 - t) * p 0 + t * q 0) ^ 2 + ((1 - t) * p 1 + t * q 1) ^ 2 =
      (1 - t) * (p 0 ^ 2 + p 1 ^ 2) + t * (q 0 ^ 2 + q 1 ^ 2) -
        (1 - t) * t * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
  have h1 : 0 ≤ (1 - t) * t * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :=
    mul_nonneg (mul_nonneg hs ht) (by positivity)
  have h2 : (1 - t) * (p 0 ^ 2 + p 1 ^ 2) ≤ (1 - t) * ρ ^ 2 := mul_le_mul_of_nonneg_left hp hs
  have h3 : t * (q 0 ^ 2 + q 1 ^ 2) ≤ t * ρ ^ 2 := mul_le_mul_of_nonneg_left hq ht
  rw [key]
  nlinarith

/-- The coordinates of a smooth curve in `ℝ³` have the coordinates of its velocity as
derivatives. -/
theorem hasDerivAt_apply {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ) (j : Fin 3)
    (t : ℝ) : HasDerivAt (fun t => κ t j) (deriv κ t j) t := by
  rw [deriv_euclidean_apply ((hκ.differentiable (by simp)) t) j]
  exact ((contDiff_euclidean.1 hκ j).differentiable (by simp) t).hasDerivAt

/-! ### The angle function of a turn -/

/-- The vector `out v` is the vector product of `v` with the vertical unit vector. -/
theorem out_eq_cross (v : EuclideanSpace ℝ (Fin 3)) :
    out v = cross v (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  ext i
  fin_cases i <;> simp [cross, out]

/-- For `0 < a' < b' < 2π` there is a smooth monotone function that increases by `2π` over each
period and vanishes on `[b' - 2π, a']`: it makes one full turn between `a'` and `b'`. -/
theorem exists_turn_angle {a' b' : ℝ} (h0 : 0 < a') (h1 : a' < b') (h2 : b' < 2 * Real.pi) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ t, α (t + 2 * Real.pi) = α t + 2 * Real.pi) ∧ Monotone α ∧
      ∀ t ∈ Set.Icc (b' - 2 * Real.pi) a', α t = 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := Braid.exists_reparam_extension
    (φ := fun θ => 2 * Real.pi * Braid.step a' b' θ)
    (contDiff_const.mul (Braid.contDiff_step a' b'))
    (fun θ hθ => by simp only [Braid.step_of_le h1 (hθ.trans h0.le), mul_zero])
    (fun θ hθ => by simp only [Braid.step_of_ge h1 (h2.le.trans hθ), mul_one])
  refine ⟨Φ, hΦ, hΦs, ?_, ?_⟩
  · intro s t hst
    obtain ⟨k, s₀, hs₀, hs⟩ := Braid.exists_int_mul_add_mem_Ico s
    obtain ⟨l, t₀, ht₀, ht⟩ := Braid.exists_int_mul_add_mem_Ico t
    have e1 : Φ s = 2 * Real.pi * Braid.step a' b' s₀ + k * (2 * Real.pi) := by
      rw [hs, Link.add_int_mul_two_pi_of_add_two_pi hΦs, hΦe s₀ hs₀]
    have e2 : Φ t = 2 * Real.pi * Braid.step a' b' t₀ + l * (2 * Real.pi) := by
      rw [ht, Link.add_int_mul_two_pi_of_add_two_pi hΦs, hΦe t₀ ht₀]
    rw [e1, e2]
    have b1 : 0 ≤ 2 * Real.pi * Braid.step a' b' t₀ :=
      mul_nonneg hpi.le (Braid.step_nonneg a' b' t₀)
    have b2 : 2 * Real.pi * Braid.step a' b' s₀ ≤ 2 * Real.pi * 1 :=
      mul_le_mul_of_nonneg_left (Braid.step_le_one a' b' s₀) hpi.le
    rcases lt_trichotomy k l with hkl | hkl | hkl
    · have h3 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
      have h4 : ((k : ℝ) + 1) * (2 * Real.pi) ≤ l * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h3 hpi.le
      linarith
    · subst hkl
      have h3 : s₀ ≤ t₀ := by linarith
      have h4 := mul_le_mul_of_nonneg_left (Braid.monotone_step h1 h3) hpi.le
      linarith
    · exfalso
      have h3 : (l : ℝ) + 1 ≤ k := by exact_mod_cast hkl
      have h4 : ((l : ℝ) + 1) * (2 * Real.pi) ≤ k * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h3 hpi.le
      linarith [hs₀.1, ht₀.2]
  · intro t ht
    rcases lt_or_ge t 0 with hneg | hpos
    · have hmem : t + 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [ht.1], by linarith⟩
      have h3 := hΦs t
      rw [hΦe _ hmem, Braid.step_of_ge h1 (by linarith [ht.1])] at h3
      linarith
    · rw [hΦe t ⟨hpos, by linarith [ht.2]⟩, Braid.step_of_le h1 ht.2, mul_zero]

/-! ### The kink -/

variable {n : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : Fin n} {α : ℝ → ℝ} {ρ₀ ε a a' b' b : ℝ}

/-- The situation in which a kink is added to the component `c` of the link `K` in `ℝ³`.  The
link is braided about the vertical axis: the angular velocity `x y' - y x'` of every component
is positive.  Over the parameters in `[a, b]`, an interval shorter than the period, the component
`c` runs on the cylinder of radius `ρ₀` around the axis, while its height changes in the
direction of the sign `ε`; no other point of the link lies in the solid cylinder.  The angle
function `α` is smooth and monotone, increases by `2π` over each period, and vanishes on
`[b' - 2π, a']`, where `a < a' < b' < b`: it makes its turn between `a'` and `b'`. -/
structure IsKinkArc (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : Fin n) (α : ℝ → ℝ) (ρ₀ ε a a' b' b : ℝ) : Prop where
  /-- Every component has positive angular velocity about the vertical axis. -/
  braided : ∀ i t, 0 < K i t 0 * deriv (K i) t 1 - K i t 1 * deriv (K i) t 0
  /-- The angle function is smooth. -/
  contDiff : ContDiff ℝ ∞ α
  /-- The angle function increases by a full turn over each period. -/
  shift : ∀ t, α (t + 2 * Real.pi) = α t + 2 * Real.pi
  /-- The angle function is monotone. -/
  monotone : Monotone α
  /-- The turn starts after the beginning of the arc. -/
  lt_left : a < a'
  /-- The turn takes some time. -/
  lt_mid : a' < b'
  /-- The turn ends before the end of the arc. -/
  lt_right : b' < b
  /-- The arc is shorter than the period. -/
  lt_turn : b < a + 2 * Real.pi
  /-- The angle function vanishes from the end of the previous turn to the start of the turn. -/
  zero : ∀ t ∈ Set.Icc (b' - 2 * Real.pi) a', α t = 0
  /-- The arc lies on the cylinder of radius `ρ₀`. -/
  radius : ∀ t ∈ Set.Icc a b, K c t 0 ^ 2 + K c t 1 ^ 2 = ρ₀ ^ 2
  /-- Along the arc the height moves in the direction of `ε`. -/
  height : ∀ t ∈ Set.Icc a b, 0 < ε * deriv (K c) t 2
  /-- The rest of the link lies outside the solid cylinder. -/
  outside : ∀ i t, (i = c → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) →
    ρ₀ ^ 2 < K i t 0 ^ 2 + K i t 1 ^ 2

namespace IsKinkArc

/-- A parameter none of whose translates lies on the arc has no translate in the part of the
arc where the turn is made. -/
theorem off_inner (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ}
    (ht : ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b) (k : ℤ) :
    t + k * (2 * Real.pi) ∉ Set.Icc a' b' := fun hk =>
  ht k ⟨h.lt_left.le.trans hk.1, hk.2.trans h.lt_right.le⟩

/-- A parameter of the arc outside the part where the turn is made has no translate in that
part. -/
theorem off_inner_of_mem (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (ht' : t ∉ Set.Icc a' b') (k : ℤ) : t + k * (2 * Real.pi) ∉ Set.Icc a' b' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  intro hk
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have h2 : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 hpi.le
    linarith [hk.1, ht.2, h.lt_left, h.lt_turn]
  · rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact ht' hk
  · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h2 : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 hpi.le
    linarith [hk.2, ht.1, h.lt_right, h.lt_turn]

/-- Away from the part of the arc where the turn is made the angle function is a whole number
of turns. -/
theorem angle_eq_int (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ}
    (ht : ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a' b') : ∃ m : ℤ, α t = m * (2 * Real.pi) := by
  obtain ⟨k, s₀, hs₀, hs⟩ := Braid.exists_int_mul_add_mem_Ico (t - (b' - 2 * Real.pi))
  have hk := ht (-k)
  have hmem : t + ((-k : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.Icc (b' - 2 * Real.pi) a' := by
    have e : t + ((-k : ℤ) : ℝ) * (2 * Real.pi) = s₀ + (b' - 2 * Real.pi) := by
      push_cast
      linarith
    rw [e] at hk ⊢
    refine ⟨by linarith [hs₀.1], ?_⟩
    by_contra hcon
    exact hk ⟨by linarith, by linarith [hs₀.2]⟩
  have h0 := h.zero _ hmem
  rw [Link.add_int_mul_two_pi_of_add_two_pi h.shift] at h0
  refine ⟨k, ?_⟩
  push_cast at h0
  linarith

/-- The angle of the rotation applied to each component is smooth. -/
theorem contDiff_angle (h : IsKinkArc K c α ρ₀ ε a a' b' b) (i : Fin n) :
    ContDiff ℝ ∞ fun t => if i = c then α t else 0 := by
  by_cases hi : i = c
  · simpa only [hi, if_true] using h.contDiff
  · simpa only [hi, if_false] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))

/-- The angle of the rotation applied to each component has nonnegative derivative. -/
theorem deriv_angle_nonneg (h : IsKinkArc K c α ρ₀ ε a a' b' b) (i : Fin n) (t : ℝ) :
    0 ≤ deriv (fun t => if i = c then α t else 0) t := by
  by_cases hi : i = c
  · simp only [hi, if_true]
    exact deriv_nonneg_of_monotone h.monotone t
  · simp only [hi, if_false, deriv_const, le_refl]

/-- Away from the part of the arc where the turn is made the rotation does nothing. -/
theorem rot_eq_self (h : IsKinkArc K c α ρ₀ ε a a' b' b) (i : Fin n) (t : ℝ)
    (hit : i = c → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a' b') :
    rotZ (if i = c then α t else 0) (K i t) = K i t := by
  by_cases hi : i = c
  · obtain ⟨m, hm⟩ := h.angle_eq_int (hit hi)
    simp only [hi, if_true, hm, rotZ_int_mul_two_pi]
  · simp only [hi, if_false, rotZ_zero]

/-- The radius of the arc, at any parameter that a multiple of the period translates into
`[a, b]`. -/
theorem radius_of_mem (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ} {k : ℤ}
    (hk : t + k * (2 * Real.pi) ∈ Set.Icc a b) : K c t 0 ^ 2 + K c t 1 ^ 2 = ρ₀ ^ 2 := by
  have := h.radius _ hk
  rwa [(K.periodic c).int_mul k t] at this

/-- The direction of the height along the arc, at any parameter that a multiple of the period
translates into `[a, b]`. -/
theorem height_of_mem (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ} {k : ℤ}
    (hk : t + k * (2 * Real.pi) ∈ Set.Icc a b) : 0 < ε * deriv (K c) t 2 := by
  have := h.height _ hk
  rwa [(Link.deriv_periodic_of_periodic (K.periodic c)).int_mul k t] at this

/-- Along the arc the velocity has no radial part. -/
theorem radial (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    K c t 0 * deriv (K c) t 0 + K c t 1 * deriv (K c) t 1 = 0 := by
  have hx := hasDerivAt_apply (K.contDiff c) 0 t
  have hy := hasDerivAt_apply (K.contDiff c) 1 t
  have hg : HasDerivAt (fun τ => K c τ 0 ^ 2 + K c τ 1 ^ 2) _ t := (hx.pow 2).add (hy.pow 2)
  have hev : (fun τ => K c τ 0 ^ 2 + K c τ 1 ^ 2) =ᶠ[𝓝 t] fun _ => ρ₀ ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    exact h.radius τ ⟨hτ.1.le, hτ.2.le⟩
  have h0 : deriv (fun τ => K c τ 0 ^ 2 + K c τ 1 ^ 2) t = 0 := by
    rw [hev.deriv_eq]
    simp
  rw [hg.deriv] at h0
  norm_num at h0
  linarith

/-- The velocity has no radial part at any parameter that a multiple of the period translates
into the open arc. -/
theorem radial_of_mem (h : IsKinkArc K c α ρ₀ ε a a' b' b) {t : ℝ} {k : ℤ}
    (hk : t + k * (2 * Real.pi) ∈ Set.Ioo a b) :
    K c t 0 * deriv (K c) t 0 + K c t 1 * deriv (K c) t 1 = 0 := by
  have := h.radial hk
  rwa [(K.periodic c).int_mul k t,
    (Link.deriv_periodic_of_periodic (K.periodic c)).int_mul k t] at this

/-- The height, multiplied by the sign `ε`, is strictly increasing along the arc. -/
theorem strictMonoOn_height (h : IsKinkArc K c α ρ₀ ε a a' b' b) :
    StrictMonoOn (fun τ => ε * K c τ 2) (Set.Icc a b) := by
  have hd : ∀ τ, HasDerivAt (fun τ => ε * K c τ 2) (ε * deriv (K c) τ 2) τ := fun τ =>
    (hasDerivAt_apply (K.contDiff c) 2 τ).const_mul ε
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
  rw [(hd τ).deriv]
  exact h.height τ (interior_subset hτ)

/-- **The link with a kink.**  Rotating the component `c` about the axis by the angle function
`α` gives a link: the arc on the cylinder winds once more around the axis, and the rest of the
link is not moved. -/
theorem exists_kinkLink (h : IsKinkArc K c α ρ₀ ε a a' b' b) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ i t, K' i t = rotZ (if i = c then α t else 0) (K i t) := by
  have hβ := h.contDiff_angle
  refine ⟨Link.ofContDiff (fun i t => rotZ (if i = c then α t else 0) (K i t))
    (fun i => contDiff_rotZ_comp (hβ i) (K.contDiff i)) ?_ ?_ ?_, fun i t => rfl⟩
  · intro i t
    show rotZ (if i = c then α (t + 2 * Real.pi) else 0) (K i (t + 2 * Real.pi)) = _
    rw [K.periodic i t]
    by_cases hi : i = c
    · simp only [hi, if_true, h.shift, rotZ_add_two_pi]
    · simp only [hi, if_false]
  · intro i t h0
    have hang := angular_rotZ_comp (hβ i) (K.contDiff i) t
    rw [h0] at hang
    have h1 := h.braided i t
    have h2 := mul_nonneg (h.deriv_angle_nonneg i t)
      (add_nonneg (sq_nonneg (K i t 0)) (sq_nonneg (K i t 1)))
    have z0 : (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := rfl
    have z1 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
    rw [z0, z1, mul_zero, mul_zero, sub_zero] at hang
    linarith
  · intro i j s t hst
    have hR : ∀ i t, rotZ (if i = c then α t else 0) (K i t) 0 ^ 2 +
        rotZ (if i = c then α t else 0) (K i t) 1 ^ 2 = K i t 0 ^ 2 + K i t 1 ^ 2 :=
      fun i t => rotZ_sq_add_sq _ _
    have hsq : K i s 0 ^ 2 + K i s 1 ^ 2 = K j t 0 ^ 2 + K j t 1 ^ 2 := by
      rw [← hR i s, ← hR j t, hst]
    have hz : K i s 2 = K j t 2 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hst
      simpa [rotZ_apply_two] using this
    by_cases his : i = c → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Set.Icc a b
    · by_cases hjt : j = c → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
      · rw [h.rot_eq_self i s (fun hi => h.off_inner (his hi)),
          h.rot_eq_self j t (fun hj => h.off_inner (hjt hj))] at hst
        exact K.injective hst
      · push Not at hjt
        obtain ⟨rfl, l, hl⟩ := hjt
        have h1 := h.outside i s his
        have h2 := h.radius_of_mem hl
        linarith
    · push Not at his
      obtain ⟨rfl, k, hk⟩ := his
      by_cases hjt : j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a b
      · have h1 := h.outside j t hjt
        have h2 := h.radius_of_mem hk
        linarith
      · push Not at hjt
        obtain ⟨rfl, l, hl⟩ := hjt
        refine ⟨rfl, l - k, ?_⟩
        have h1 : K j (s + k * (2 * Real.pi)) = K j s := (K.periodic j).int_mul k s
        have h2 : K j (t + l * (2 * Real.pi)) = K j t := (K.periodic j).int_mul l t
        have h3 : ε * K j (s + k * (2 * Real.pi)) 2 = ε * K j (t + l * (2 * Real.pi)) 2 := by
          rw [h1, h2, hz]
        have h4 := h.strictMonoOn_height.injOn hk hl h3
        push_cast
        linarith

/-- The link with a kink is braided about the vertical axis. -/
theorem braided_kinkLink (h : IsKinkArc K c α ρ₀ ε a a' b' b)
    (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hK' : ∀ i t, K' i t = rotZ (if i = c then α t else 0) (K i t)) (i : Fin n) (t : ℝ) :
    0 < K' i t 0 * deriv (K' i) t 1 - K' i t 1 * deriv (K' i) t 0 := by
  have hfun : K' i = fun t => rotZ (if i = c then α t else 0) (K i t) := funext (hK' i)
  have hang := angular_rotZ_comp (h.contDiff_angle i) (K.contDiff i) t
  rw [hfun, hang]
  have h1 := h.braided i t
  have h2 := mul_nonneg (h.deriv_angle_nonneg i t)
    (add_nonneg (sq_nonneg (K i t 0)) (sq_nonneg (K i t 1)))
  linarith

end IsKinkArc

/-- **A kink adds a turn to the blackboard framing.**  In the situation of `IsKinkArc`, with
`ε = ±1`, let `K'` be the link with the kink: the component `c` of `K` rotated about the axis by
the angle function `α`.  Then `K'` with the blackboard framing along the axis is isotopic, as a
framed link, to `K` with the field `cos φ • e + sin φ • out T`, where `e` is the vertical unit
vector, `T` the velocity of `K` and `φ = ε α` on the component `c`, `φ = 0` on the others: a
field that makes one full turn relative to the blackboard framing of `K`, in the direction of
`ε`. -/
theorem isotopic_kink (h : IsKinkArc K c α ρ₀ ε a a' b' b) (hε : ε = 1 ∨ ε = -1)
    (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hK' : ∀ i t, K' i t = rotZ (if i = c then α t else 0) (K i t))
    (hb' : ∀ i t (x : ℝ), EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ x • deriv (K' i) t) :
    ∃ G : FramedLink (EuclideanSpace ℝ (Fin 3)) n, G.toLink = K ∧
      (∀ i t, G.framing i t =
        Real.cos (if i = c then ε * α t else 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          Real.sin (if i = c then ε * α t else 0) • out (deriv (K i) t)) ∧
      (FramedLink.blackboard K' (EuclideanSpace.single 2 1) hb').IsotopicB G := by
  obtain ⟨l, hl, hlper, hl0, hl1, hlone, hlsupp⟩ :=
    exists_periodic_bump h.lt_left h.lt_mid h.lt_right h.lt_turn
  -- the bump on the component `c`, zero on the other components
  obtain ⟨L, hL, hLper, hL0, hL1, hLone, hLsupp⟩ : ∃ L : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (L i)) ∧ (∀ i, Function.Periodic (L i) (2 * Real.pi)) ∧
      (∀ i t, 0 ≤ L i t) ∧ (∀ i t, L i t ≤ 1) ∧ (∀ t ∈ Set.Icc a' b', L c t = 1) ∧
      ∀ i t, L i t ≠ 0 → i = c ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Set.Ioo a b := by
    refine ⟨fun i t => if i = c then l t else 0, fun i => ?_, fun i t => ?_, fun i t => ?_,
      fun i t => ?_, fun t ht => ?_, fun i t hit => ?_⟩
    · by_cases hi : i = c
      · simpa only [hi, if_true] using hl
      · simpa only [hi, if_false] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
    · by_cases hi : i = c <;> simp [hi, hlper t]
    · by_cases hi : i = c <;> simp [hi, hl0 t]
    · by_cases hi : i = c <;> simp [hi, hl1 t]
    · simp [hlone t ht]
    · by_cases hi : i = c
      · simp only [hi, if_true] at hit
        exact ⟨hi, hlsupp t hit⟩
      · simp [hi] at hit
  have hbr' := h.braided_kinkLink K' hK'
  have hagree : ∀ i t, (i = c → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Set.Icc a' b') →
      K' i t = K i t := fun i t hit => by rw [hK', h.rot_eq_self i t hit]
  have hz : ∀ i t, K' i t 2 = K i t 2 := fun i t => by rw [hK']; rfl
  have hdz : ∀ i t, deriv (K' i) t 2 = deriv (K i) t 2 := by
    intro i t
    have h1 := hasDerivAt_apply (K'.contDiff i) 2 t
    have h2 := hasDerivAt_apply (K.contDiff i) 2 t
    have hfun : (fun t => K' i t 2) = fun t => K i t 2 := funext (hz i)
    rw [hfun] at h1
    exact h1.unique h2
  have hR : ∀ i t, K' i t 0 ^ 2 + K' i t 1 ^ 2 = K i t 0 ^ 2 + K i t 1 ^ 2 := fun i t => by
    rw [hK']
    exact rotZ_sq_add_sq _ _
  -- Step 1: on the link with the kink, the blackboard field is turned to the horizontal field
  -- `ε • out` along the part of the arc where the turn is made
  have hS1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (x : ℝ),
      (1 - u) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        u • ((1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          (L i t * ε) • out (K' i t)) ≠ x • deriv (K' i) t := by
    intro u hu i t x
    have hvec : (1 - u) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        u • ((1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          (L i t * ε) • out (K' i t)) =
        (1 - u * L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          (u * L i t * ε) • out (K' i t) := by
      module
    rw [hvec]
    refine lift_ne_smul (hbr' i t) (mul_nonneg hu.1 (hL0 i t))
      (mul_le_one₀ hu.2 (hL0 i t) (hL1 i t)) ?_ x
    intro hs
    have hlt : L i t ≠ 0 := fun h0 => hs (by rw [h0, mul_zero])
    obtain ⟨rfl, k, hk⟩ := hLsupp i t hlt
    rw [hdz]
    exact h.height_of_mem (Set.Ioo_subset_Icc_self hk)
  have hF : ∀ i, ContDiff ℝ ∞ fun t => (1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      (L i t * ε) • out (K' i t) := fun i =>
    ((contDiff_const.sub (hL i)).smul contDiff_const).add
      (((hL i).mul contDiff_const).smul (contDiff_out (K'.contDiff i)))
  have hFper : ∀ i, Function.Periodic
      (fun t => (1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        (L i t * ε) • out (K' i t)) (2 * Real.pi) := fun i t => by
    simp only [hLper i t, K'.periodic i t]
  have hFnt : ∀ i t (x : ℝ), (1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      (L i t * ε) • out (K' i t) ≠ x • deriv (K' i) t := by
    intro i t x
    have := hS1 1 ⟨zero_le_one, le_rfl⟩ i t x
    simpa using this
  have iso1 : (FramedLink.blackboard K' (EuclideanSpace.single 2 1) hb').IsotopicB
      (FramedLink.withFraming K' _ hF hFper hFnt) :=
    FramedLink.isotopic_of_framing_segment _ _ (fun _ _ => rfl)
      (fun u hu i t x => hS1 u hu i t x)
  -- Step 2: the kink is pulled straight inside the solid cylinder, with the same field
  have hℓ : ∀ v : EuclideanSpace ℝ (Fin 3),
      (ε • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v = ε * v 2 :=
    fun v => by simp
  obtain ⟨K₂, hK₂, hK₂f, iso2⟩ := FramedLink.exists_isotopic_of_arc
    (FramedLink.withFraming K' _ hF hFper hFnt) K c (a := a) (b := b)
    (fun i t hit => (hagree i t fun hi => h.off_inner (hit hi)).symm)
    (convex_solidCylinder ρ₀)
    (fun t ht => by
      show K' c t 0 ^ 2 + K' c t 1 ^ 2 ≤ ρ₀ ^ 2
      rw [hR, h.radius t ht])
    (fun t ht => le_of_eq (h.radius t ht))
    (fun i t hit hmem => by
      have h1 : K' i t 0 ^ 2 + K' i t 1 ^ 2 ≤ ρ₀ ^ 2 := hmem
      rw [hR] at h1
      exact absurd h1 (not_le.2 (h.outside i t hit)))
    (ε • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
    (fun t ht => by
      show 0 < (ε • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
        (deriv (K' c) t)
      rw [hℓ, hdz]
      exact h.height t ht)
    (fun t ht => by
      rw [hℓ]
      exact h.height t ht)
    (fun t ht => by
      by_cases ht' : t ∈ Set.Icc a' b'
      · left
        show (ε • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
          ((1 - L c t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
            (L c t * ε) • out (K' c t)) = 0
        rw [hℓ]
        simp [hLone t ht', out_apply_two]
      · right
        exact Link.deriv_eq_off_arc K' K c (fun i t hit => (hagree i t hit).symm) c t
          (fun _ => h.off_inner_of_mem ht ht'))
  -- Step 3: on `K` the field is homotopic to the field that turns with the angle function
  have hS3 : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t (x : ℝ),
      (1 - u) • ((1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          (L i t * ε) • out (K' i t)) +
        u • (Real.cos (if i = c then ε * α t else 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          Real.sin (if i = c then ε * α t else 0) • out (deriv (K i) t)) ≠
        x • deriv (K i) t := by
    intro u hu i t x
    by_cases hi : i = c
    · rw [if_pos hi]
      subst hi
      by_cases hin : ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Set.Icc a' b'
      · obtain ⟨k, hk⟩ := hin
        have hk' : t + k * (2 * Real.pi) ∈ Set.Ioo a b :=
          ⟨h.lt_left.trans_le hk.1, hk.2.trans_lt h.lt_right⟩
        have hL1t : L i t = 1 := by
          rw [← (hLper i).int_mul k t]
          exact hLone _ hk
        have hKt : K' i t = rotZ (α t) (K i t) := by
          rw [hK']
          simp
        rw [hL1t, hKt]
        have hvec : (1 - u) • ((1 - 1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
            (1 * ε) • out (rotZ (α t) (K i t))) =
            (1 - u) • (ε • out (rotZ (α t) (K i t))) := by simp
        rw [hvec]
        exact turn_ne_smul hε (h.braided i t) (h.radial_of_mem hk')
          (h.height_of_mem (Set.Ioo_subset_Icc_self hk')) hu.1 hu.2 x
      · push Not at hin
        obtain ⟨m, hm⟩ := h.angle_eq_int hin
        have hcos : Real.cos (ε * α t) = 1 := by
          rw [hm]
          rcases hε with rfl | rfl <;> simp [Real.cos_int_mul_two_pi]
        have hsin : Real.sin (ε * α t) = 0 := by
          rw [hm]
          rcases hε with rfl | rfl <;> simp [sin_int_mul_two_pi]
        have hKt : K' i t = K i t := hagree i t (fun _ => hin)
        rw [hcos, hsin, hKt]
        have hvec : (1 - u) • ((1 - L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
            (L i t * ε) • out (K i t)) +
            u • ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
              (0 : ℝ) • out (deriv (K i) t)) =
            (1 - (1 - u) * L i t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
              ((1 - u) * L i t * ε) • out (K i t) := by
          module
        rw [hvec]
        refine lift_ne_smul (h.braided i t) (mul_nonneg (sub_nonneg.2 hu.2) (hL0 i t))
          (mul_le_one₀ (by linarith [hu.1]) (hL0 i t) (hL1 i t)) ?_ x
        intro hs
        have hlt : L i t ≠ 0 := fun h0 => hs (by rw [h0, mul_zero])
        obtain ⟨-, k, hk⟩ := hLsupp i t hlt
        exact h.height_of_mem (Set.Ioo_subset_Icc_self hk)
    · have hL0t : L i t = 0 := by
        by_contra hne
        exact hi (hLsupp i t hne).1
      rw [if_neg hi, hL0t, Real.cos_zero, Real.sin_zero]
      have hvec : (1 - u) • ((1 - 0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
          (0 * ε) • out (K' i t)) +
          u • ((1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
            (0 : ℝ) • out (deriv (K i) t)) = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        module
      rw [hvec]
      exact single_ne_smul (h.braided i t) x
  have hW : ∀ i, ContDiff ℝ ∞ fun t =>
      Real.cos (if i = c then ε * α t else 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        Real.sin (if i = c then ε * α t else 0) • out (deriv (K i) t) := by
    intro i
    have hφ : ContDiff ℝ ∞ fun t => if i = c then ε * α t else 0 := by
      by_cases hi : i = c
      · simpa only [hi, if_true] using
          (contDiff_const.mul h.contDiff : ContDiff ℝ ∞ fun t => ε * α t)
      · simpa only [hi, if_false] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
    have hd : ContDiff ℝ ∞ (deriv (K i)) := (contDiff_infty_iff_deriv.1 (K.contDiff i)).2
    exact ((Real.contDiff_cos.comp hφ).smul contDiff_const).add
      ((Real.contDiff_sin.comp hφ).smul (contDiff_out hd))
  have hWper : ∀ i, Function.Periodic (fun t =>
      Real.cos (if i = c then ε * α t else 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        Real.sin (if i = c then ε * α t else 0) • out (deriv (K i) t)) (2 * Real.pi) := by
    intro i t
    have hd : deriv (K i) (t + 2 * Real.pi) = deriv (K i) t :=
      Link.deriv_periodic_of_periodic (K.periodic i) t
    by_cases hi : i = c
    · have hc : Real.cos (ε * α (t + 2 * Real.pi)) = Real.cos (ε * α t) := by
        rw [h.shift]
        rcases hε with rfl | rfl
        · rw [one_mul, one_mul, Real.cos_add_two_pi]
        · rw [show -1 * (α t + 2 * Real.pi) = -1 * α t - 2 * Real.pi by ring,
            Real.cos_sub_two_pi]
      have hs : Real.sin (ε * α (t + 2 * Real.pi)) = Real.sin (ε * α t) := by
        rw [h.shift]
        rcases hε with rfl | rfl
        · rw [one_mul, one_mul, Real.sin_add_two_pi]
        · rw [show -1 * (α t + 2 * Real.pi) = -1 * α t - 2 * Real.pi by ring,
            Real.sin_sub_two_pi]
      simp only [hi, if_true, hc, hs]
      rw [Link.deriv_periodic_of_periodic (K.periodic c) t]
    · simp only [hi, if_false, hd]
  have hWnt : ∀ i t (x : ℝ),
      Real.cos (if i = c then ε * α t else 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
        Real.sin (if i = c then ε * α t else 0) • out (deriv (K i) t) ≠ x • deriv (K i) t := by
    intro i t x
    have := hS3 1 ⟨zero_le_one, le_rfl⟩ i t x
    simpa using this
  refine ⟨FramedLink.withFraming K _ hW hWper hWnt, rfl, fun i t => rfl,
    iso1.trans (iso2.trans ?_)⟩
  refine FramedLink.isotopic_of_framing_segment _ _ (fun i t => ?_) (fun u hu i t x => ?_)
  · show K₂.toLink i t = K i t
    rw [hK₂]
  · have e1 : K₂.toFun i = K i := by
      show K₂.toLink i = K i
      rw [hK₂]
    rw [e1, hK₂f i t]
    exact hS3 u hu i t x

end FramedKink

end Knot

namespace Braid

open Knot Knot.FramedKink

/-- **A kink window gives a twist.**  Let `K` be a braided link with a kink window on the
component `c`: a stretch of `c` that runs along a helix on a cylinder around the axis, inside of
which there is nothing else of `K`.  Letting the stretch wind once more around the axis gives a
braided link which, with the vertical field, is isotopic as a framed link to `K` with the
vertical field twisted once along the component `c`: by a full right-handed twist if the helix
rises, by a left-handed one if it descends. -/
theorem IsKinkWindow.exists_kink {m : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {c : Fin m}
    {d : ℕ} {ρ₀ ζ₀ κ t₀ t₁ : ℝ} (hK : IsBraided K) (hw : IsKinkWindow K c d ρ₀ ζ₀ κ t₀ t₁) :
    ∃ (K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (h' : IsBraided K'),
      (upright K' h').IsotopicB
        ((upright K hK).twist (Pi.single c (if 0 < κ then 1 else -1))) := by
  have hs : ∃ s : ℤ, s = (if 0 < κ then 1 else -1) ∧ 0 < (s : ℝ) * κ ∧
      ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := by
    by_cases hκ : 0 < κ
    · exact ⟨1, by simp [hκ], by simpa using hκ, Or.inl (by simp)⟩
    · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.1 hκ) hw.slope_ne_zero
      exact ⟨-1, by simp [hκ], by simpa using hneg, Or.inr (by simp)⟩
  obtain ⟨s, hs, hsκ, hs1⟩ := hs
  rw [← hs]
  have hlt := hw.start_lt_end
  obtain ⟨α, hα, hαs, hαm, hα0⟩ := exists_turn_angle (a' := t₀ + (t₁ - t₀) / 3)
    (b' := t₁ - (t₁ - t₀) / 3) (by linarith [hw.start_pos]) (by linarith)
    (by linarith [hw.end_lt])
  -- on the stretch the height has the slope of the helix
  have hz : ∀ t ∈ Set.Icc t₀ t₁, deriv (K c) t 2 = κ := by
    intro t ht
    have hd := hasDerivAt_apply (K.contDiff c) 2 t
    have hu : UniqueDiffWithinAt ℝ (Set.Icc t₀ t₁) t := uniqueDiffOn_Icc hlt t ht
    have e1 : derivWithin (fun t => K c t 2) (Set.Icc t₀ t₁) t = deriv (K c) t 2 :=
      hd.hasDerivWithinAt.derivWithin hu
    have e2 : derivWithin (fun t => K c t 2) (Set.Icc t₀ t₁) t =
        derivWithin (fun t => ζ₀ + κ * t) (Set.Icc t₀ t₁) t :=
      derivWithin_congr
        (fun τ hτ => by
          show K c τ 2 = ζ₀ + κ * τ
          rw [hw.arc τ hτ]
          rfl)
        (by
          show K c t 2 = ζ₀ + κ * t
          rw [hw.arc t ht]
          rfl)
    have e3 : HasDerivAt (fun t => ζ₀ + κ * t) κ t := by
      simpa using ((hasDerivAt_id t).const_mul κ).const_add ζ₀
    have e4 : derivWithin (fun t => ζ₀ + κ * t) (Set.Icc t₀ t₁) t = κ :=
      e3.hasDerivWithinAt.derivWithin hu
    rw [← e1, e2, e4]
  have hkink : IsKinkArc K c α ρ₀ (s : ℝ) t₀ (t₀ + (t₁ - t₀) / 3) (t₁ - (t₁ - t₀) / 3) t₁ :=
    { braided := hK
      contDiff := hα
      shift := hαs
      monotone := hαm
      lt_left := by linarith
      lt_mid := by linarith
      lt_right := by linarith
      lt_turn := by linarith [hw.start_pos, hw.end_lt]
      zero := hα0
      radius := fun t ht => by
        rw [hw.arc t ht]
        simp only [ClosedBraid.cyl_apply_zero, ClosedBraid.cyl_apply_one]
        linear_combination ρ₀ ^ 2 * Real.cos_sq_add_sin_sq (d * t)
      height := fun t ht => by
        rw [hz t ht]
        exact hsκ
      outside := fun i t hit => by
        by_contra hcon
        obtain ⟨hi, k, hk⟩ := hw.free i t (not_lt.1 hcon)
        refine hit hi (-k) ?_
        have e : t + ((-k : ℤ) : ℝ) * (2 * Real.pi) = t - k * (2 * Real.pi) := by
          push_cast
          ring
        rw [e]
        exact hk }
  obtain ⟨K', hK'⟩ := hkink.exists_kinkLink
  have hbr' : IsBraided K' := hkink.braided_kinkLink K' hK'
  obtain ⟨G, hG, hGf, iso⟩ := isotopic_kink hkink hs1 K' hK' hbr'.not_tangent
  refine ⟨K', hbr', iso.trans ?_⟩
  refine FramedLink.isotopic_twist_of_framing_eq (upright K hK) G
    (fun i t => by
      show G.toLink i t = K i t
      rw [hG])
    (φ := fun i t => if i = c then (s : ℝ) * α t else 0) (fun i => ?_) (Pi.single c s)
    (fun i t => ?_) (fun i t => ?_)
  · by_cases hi : i = c
    · simpa only [hi, if_true] using
        (contDiff_const.mul hα : ContDiff ℝ ∞ fun t => (s : ℝ) * α t)
    · simpa only [hi, if_false] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  · by_cases hi : i = c
    · subst hi
      simp only [if_true, hαs, Pi.single_eq_same]
      ring
    · simp [hi]
  · rw [hGf, out_eq_cross]
    rfl

end Braid
