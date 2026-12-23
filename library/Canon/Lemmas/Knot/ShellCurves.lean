/-
Curves in the shell between two spheres of three-space: segments of a line through the centre and
curves given in polar coordinates, the calculus behind the examples of wirings of a ball into a
ball.
-/
import Canon.Lemmas.Knot.BallTangleCurves

/-!
# Curves in a shell

* `Knot.BallCurve.ray c v α β`: the segment of the line through `c` in the direction `v` from the
  signed distance `α` to the signed distance `α + β`.
* `Knot.BallCurve.lineTangents c v S` and `Knot.BallCurve.lineFramings c v w S`: the vectors along
  such a line, and to the side of `w`, at its points with signed distance in `S`.
* `Knot.BallCurve.radialArc c v r r'`: the two segments of such a line between the spheres of
  radii `r` and `r'` about `c`.
* `Knot.BallCurve.polar ρ θ`: the point of the plane of the first two coordinates with polar
  coordinates `ρ` and `θ`, and `Knot.BallCurve.polarArc ρ₀ ρ₁ θ₀ θ₁`: the curve whose polar
  coordinates `ρ₀ + ρ₁ t` and `θ₀ + θ₁ t` are affine in the parameter.
-/

open Set Metric
open scoped ContDiff

namespace Knot.BallCurve

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-! ### Curves that stay outside a ball -/

/-- A curve that stays outside an open ball for the parameters in `[0, 1]` and starts on the
sphere has at `0` a velocity that does not point into the ball. -/
theorem inner_hasDerivAt_zero_nonneg_of_notMem_ball {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ ball c r)
    (h0 : γ 0 ∈ sphere c r) (hd : HasDerivAt γ γ' 0) : 0 ≤ inner ℝ γ' (γ 0 - c) := by
  have h2 : ‖γ 0 - c‖ = r := by rw [← dist_eq_norm]; exact h0
  have hmin : IsLocalMinOn (fun t => ‖γ t - c‖ ^ 2) (Icc (0 : ℝ) 1) 0 := by
    refine IsMinOn.localize (a := (0 : ℝ)) fun t ht => ?_
    have h1 : r ≤ ‖γ t - c‖ := by
      rw [← dist_eq_norm]
      exact not_lt.1 fun h => hγ t ht (mem_ball.2 h)
    show ‖γ 0 - c‖ ^ 2 ≤ ‖γ t - c‖ ^ 2
    rw [h2]
    exact pow_le_pow_left₀ (h2 ▸ norm_nonneg _) h1 2
  have hg := ((hd.sub_const c).norm_sq).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
  have h4 := hmin.hasFDerivWithinAt_nonneg hg hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h4
  rw [real_inner_comm]
  linarith

/-- A curve that stays outside an open ball for the parameters in `[0, 1]` and ends on the sphere
has at `1` a velocity that does not point out of the ball. -/
theorem inner_hasDerivAt_one_nonpos_of_notMem_ball {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ' : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ ball c r)
    (h1 : γ 1 ∈ sphere c r) (hd : HasDerivAt γ γ' 1) : inner ℝ γ' (γ 1 - c) ≤ 0 := by
  have h2 : ‖γ 1 - c‖ = r := by rw [← dist_eq_norm]; exact h1
  have hmin : IsLocalMinOn (fun t => ‖γ t - c‖ ^ 2) (Icc (0 : ℝ) 1) 1 := by
    refine IsMinOn.localize (a := (1 : ℝ)) fun t ht => ?_
    have h3 : r ≤ ‖γ t - c‖ := by
      rw [← dist_eq_norm]
      exact not_lt.1 fun h => hγ t ht (mem_ball.2 h)
    show ‖γ 1 - c‖ ^ 2 ≤ ‖γ t - c‖ ^ 2
    rw [h2]
    exact pow_le_pow_left₀ (h2 ▸ norm_nonneg _) h3 2
  have hg := ((hd.sub_const c).norm_sq).hasFDerivAt.hasFDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [add_neg_cancel, segment_symm, segment_eq_Icc zero_le_one])
  have h4 := hmin.hasFDerivWithinAt_nonneg hg hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul] at h4
  rw [real_inner_comm]
  linarith

/-! ### Segments of a line through the centre -/

/-- The segment of the line through `c` in the direction `v` that runs from the signed distance
`α` to the signed distance `α + β` from `c`. -/
def ray (c v : EuclideanSpace ℝ (Fin 3)) (α β t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  c + (α + t * β) • v

variable {v : EuclideanSpace ℝ (Fin 3)} {α β : ℝ}

/-- The velocity of a segment of a line. -/
theorem hasDerivAt_ray (t : ℝ) : HasDerivAt (ray c v α β) (β • v) t := by
  have h : HasDerivAt (fun t : ℝ => α + t * β) β t := by
    simpa using ((hasDerivAt_id t).mul_const β).const_add α
  exact (h.smul_const v).const_add c

/-- The velocity of a segment of a line. -/
theorem deriv_ray (t : ℝ) : deriv (ray c v α β) t = β • v :=
  (hasDerivAt_ray t).deriv

/-- A segment of a line is a smooth curve. -/
theorem contDiff_ray : ContDiff ℝ ∞ (ray c v α β) := by
  unfold ray
  fun_prop

/-- The distance of a point of the segment from `c`. -/
theorem dist_ray (hv : ‖v‖ = 1) (t : ℝ) : dist (ray c v α β t) c = |α + t * β| := by
  rw [ray, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]

/-- Two points of the line through `c` in the direction `v` are equal exactly when their signed
distances from `c` are. -/
theorem ray_eq_ray_iff (hv : ‖v‖ = 1) {α' β' t t' : ℝ} :
    ray c v α β t = ray c v α' β' t' ↔ α + t * β = α' + t' * β' := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  rw [ray, ray, add_right_inj]
  exact ⟨fun h => smul_left_injective ℝ hv0 h, fun h => by rw [h]⟩

/-- A segment of a line that is not constant is injective. -/
theorem ray_injective (hv : ‖v‖ = 1) (hβ : β ≠ 0) : Function.Injective (ray c v α β) :=
  fun _ _ h => mul_right_cancel₀ hβ (add_left_cancel ((ray_eq_ray_iff hv).1 h))

/-- The velocity of a segment of a line that is not constant does not vanish. -/
theorem deriv_ray_ne_zero (hv : ‖v‖ = 1) (hβ : β ≠ 0) (t : ℝ) : deriv (ray c v α β) t ≠ 0 := by
  rw [deriv_ray]
  exact smul_ne_zero hβ (fun h => by simp [h] at hv)

/-- A point of the line through `c` whose signed distance from `c` lies between `r` and `r'` lies
in the open shell between the spheres of these radii about `c`. -/
theorem ray_mem_shell (hv : ‖v‖ = 1) {r r' t : ℝ} (hr : 0 ≤ r) (h : r < α + t * β)
    (h' : α + t * β < r') : ray c v α β t ∈ ball c r' \ closedBall c r := by
  rw [mem_sdiff, mem_ball, mem_closedBall, dist_ray hv, not_le, abs_of_pos (by linarith)]
  exact ⟨h', h⟩

/-- The starting point of a segment of a line. -/
theorem ray_zero : ray c v α β 0 = c + α • v := by
  rw [ray, zero_mul, add_zero]

/-- The end point of a segment of a line. -/
theorem ray_one : ray c v α β 1 = c + (α + β) • v := by
  rw [ray, one_mul]

/-- The starting point of a diameter. -/
theorem chord_zero : chord c r v 0 = c + (-r) • v := by
  rw [chord]
  congr 2
  ring

/-- The end point of a diameter. -/
theorem chord_one : chord c r v 1 = c + r • v := by
  rw [chord]
  congr 2
  ring

/-- A diameter is a segment of a line through the centre. -/
theorem chord_eq_ray : chord c r v = ray c v (-r) (2 * r) := by
  funext t
  simp only [chord, ray]
  congr 2
  ring

/-- The inner product of the velocity of a segment with the vector from `c` to its point. -/
theorem inner_deriv_ray (hv : ‖v‖ = 1) (t : ℝ) :
    inner ℝ (deriv (ray c v α β) t) (ray c v α β t - c) = β * (α + t * β) := by
  rw [deriv_ray, ray, add_sub_cancel_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hv]
  simp

/-- The points of a segment of a line, by their signed distance from `c`. -/
theorem image_ray (hβ : 0 < β) :
    ray c v α β '' Icc (0 : ℝ) 1 = (fun s : ℝ => c + s • v) '' Icc α (α + β) := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨α + t * β, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s - α) / β, ⟨div_nonneg (by linarith [hs.1]) hβ.le,
      (div_le_one hβ).2 (by linarith [hs.2])⟩, ?_⟩
    simp only [ray]
    rw [div_mul_cancel₀ _ hβ.ne']
    congr 2
    ring

/-- The vectors that point along the line through `c` in the direction `v`, at its points with
signed distance from `c` in the set `S`: the pairs of such a point and a positive multiple of
`v`. -/
def lineTangents (c v : EuclideanSpace ℝ (Fin 3)) (S : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ s ∈ S, ∃ a : ℝ, 0 < a ∧ q = (c + s • v, a • v)}

/-- The vectors that point from the line through `c` in the direction `v` to the side of `w`, at
its points with signed distance from `c` in the set `S`: the pairs of such a point and a positive
multiple of `w` plus a multiple of `v`. -/
def lineFramings (c v w : EuclideanSpace ℝ (Fin 3)) (S : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ s ∈ S, ∃ a b : ℝ, 0 < a ∧ q = (c + s • v, a • w + b • v)}

/-- The vectors along a line over a union of two sets of signed distances. -/
theorem lineTangents_union (c v : EuclideanSpace ℝ (Fin 3)) (S S' : Set ℝ) :
    lineTangents c v (S ∪ S') = lineTangents c v S ∪ lineTangents c v S' := by
  ext q
  simp only [lineTangents, mem_ofPred_eq, mem_union, or_and_right, exists_or]

/-- The vectors to one side of a line over a union of two sets of signed distances. -/
theorem lineFramings_union (c v w : EuclideanSpace ℝ (Fin 3)) (S S' : Set ℝ) :
    lineFramings c v w (S ∪ S') = lineFramings c v w S ∪ lineFramings c v w S' := by
  ext q
  simp only [lineFramings, mem_ofPred_eq, mem_union, or_and_right, exists_or]

/-- The vectors that point along a segment of a line in the direction of its parameter. -/
theorem setOf_ray_tangent (hβ : 0 < β) :
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ,
      0 < a ∧ q = (ray c v α β t, a • deriv (ray c v α β) t)} =
    lineTangents c v (Icc α (α + β)) := by
  ext q
  constructor
  · rintro ⟨t, ht, a, ha, rfl⟩
    refine ⟨α + t * β, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, a * β, mul_pos ha hβ, ?_⟩
    rw [deriv_ray, smul_smul]
    rfl
  · rintro ⟨s, hs, a, ha, rfl⟩
    refine ⟨(s - α) / β, ⟨div_nonneg (by linarith [hs.1]) hβ.le,
      (div_le_one hβ).2 (by linarith [hs.2])⟩, a / β, div_pos ha hβ, ?_⟩
    rw [deriv_ray, smul_smul, div_mul_cancel₀ _ hβ.ne']
    simp only [ray]
    rw [div_mul_cancel₀ _ hβ.ne']
    congr 3
    ring

/-- The vectors that point from a segment of a line, framed by the constant vector `w`, towards
its parallel. -/
theorem setOf_ray_framing (hβ : 0 < β) (w : EuclideanSpace ℝ (Fin 3)) :
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ,
      0 < a ∧ q = (ray c v α β t, a • w + b • deriv (ray c v α β) t)} =
    lineFramings c v w (Icc α (α + β)) := by
  ext q
  constructor
  · rintro ⟨t, ht, a, b, ha, rfl⟩
    refine ⟨α + t * β, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, a, b * β, ha, ?_⟩
    rw [deriv_ray, smul_smul]
    rfl
  · rintro ⟨s, hs, a, b, ha, rfl⟩
    refine ⟨(s - α) / β, ⟨div_nonneg (by linarith [hs.1]) hβ.le,
      (div_le_one hβ).2 (by linarith [hs.2])⟩, a, b / β, ha, ?_⟩
    rw [deriv_ray, smul_smul, div_mul_cancel₀ _ hβ.ne']
    simp only [ray]
    rw [div_mul_cancel₀ _ hβ.ne']
    congr 3
    ring

/-! ### The two segments of a line through the centre between two spheres -/

/-- The two segments, between the spheres of radii `r` and `r'` about `c`, of the line through `c`
in the direction `v`, both run in the direction `v`: the first from `c - r' v` to `c - r v`, the
second from `c + r v` to `c + r' v`. -/
def radialArc (c v : EuclideanSpace ℝ (Fin 3)) (r r' : ℝ) (i : Fin 2) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  ray c v (if i = 0 then -r' else r) (r' - r)

variable {r' : ℝ}

/-- The two segments are smooth. -/
theorem contDiff_radialArc (i : Fin 2) : ContDiff ℝ ∞ (radialArc c v r r' i) :=
  contDiff_ray

/-- The velocity of the two segments. -/
theorem deriv_radialArc (i : Fin 2) (t : ℝ) : deriv (radialArc c v r r' i) t = (r' - r) • v :=
  deriv_ray t

/-- The velocity of the two segments does not vanish. -/
theorem deriv_radialArc_ne_zero (hrr' : r < r') (hv : ‖v‖ = 1) (i : Fin 2) (t : ℝ) :
    deriv (radialArc c v r r' i) t ≠ 0 :=
  deriv_ray_ne_zero hv (sub_pos.2 hrr').ne' t

/-- The first segment starts where the diameter of the larger ball starts. -/
theorem radialArc_zero_zero : radialArc c v r r' 0 0 = chord c r' v 0 := by
  rw [radialArc, if_pos rfl, ray_zero, chord_zero]

/-- The first segment ends where the diameter of the smaller ball starts. -/
theorem radialArc_zero_one : radialArc c v r r' 0 1 = chord c r v 0 := by
  rw [radialArc, if_pos rfl, ray_one, chord_zero]
  congr 2
  ring

/-- The second segment starts where the diameter of the smaller ball ends. -/
theorem radialArc_one_zero : radialArc c v r r' 1 0 = chord c r v 1 := by
  rw [radialArc, if_neg one_ne_zero, ray_zero, chord_one]

/-- The second segment ends where the diameter of the larger ball ends. -/
theorem radialArc_one_one : radialArc c v r r' 1 1 = chord c r' v 1 := by
  rw [radialArc, if_neg one_ne_zero, ray_one, chord_one]
  congr 2
  ring

/-- The starting points of the two segments. -/
theorem range_radialArc_zero :
    range (fun i => radialArc c v r r' i 0) = {chord c r v 1} ∪ {chord c r' v 0} := by
  ext p
  simp only [mem_range, Fin.exists_fin_two, radialArc_zero_zero, radialArc_one_zero, mem_union,
    mem_singleton_iff]
  exact ⟨fun h => h.symm.imp Eq.symm Eq.symm, fun h => h.symm.imp Eq.symm Eq.symm⟩

/-- The end points of the two segments. -/
theorem range_radialArc_one :
    range (fun i => radialArc c v r r' i 1) = {chord c r v 0} ∪ {chord c r' v 1} := by
  ext p
  simp only [mem_range, Fin.exists_fin_two, radialArc_zero_one, radialArc_one_one, mem_union,
    mem_singleton_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- The two segments are embedded and do not meet. -/
theorem radialArc_injective (hr : 0 < r) (hrr' : r < r') (hv : ‖v‖ = 1) (i i' : Fin 2)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : radialArc c v r r' i t = radialArc c v r r' i' t') : i = i' ∧ t = t' := by
  rw [radialArc, radialArc, ray_eq_ray_iff hv] at h
  have h1 := mul_nonneg ht.1 (sub_pos.2 hrr').le
  have h2 := mul_le_of_le_one_left (sub_pos.2 hrr').le ht.2
  have h1' := mul_nonneg ht'.1 (sub_pos.2 hrr').le
  have h2' := mul_le_of_le_one_left (sub_pos.2 hrr').le ht'.2
  by_cases hi : i = 0 <;> by_cases hi' : i' = 0
  · rw [if_pos hi, if_pos hi'] at h
    exact ⟨hi.trans hi'.symm, mul_right_cancel₀ (sub_pos.2 hrr').ne' (add_left_cancel h)⟩
  · rw [if_pos hi, if_neg hi'] at h
    linarith
  · rw [if_neg hi, if_pos hi'] at h
    linarith
  · rw [if_neg hi, if_neg hi'] at h
    exact ⟨(Fin.eq_one_of_ne_zero i hi).trans (Fin.eq_one_of_ne_zero i' hi').symm,
      mul_right_cancel₀ (sub_pos.2 hrr').ne' (add_left_cancel h)⟩

/-- Between their ends the two segments lie in the open shell between the two spheres. -/
theorem radialArc_mem_shell (hr : 0 < r) (hrr' : r < r') (hv : ‖v‖ = 1) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : radialArc c v r r' i t ∈ ball c r' \ closedBall c r := by
  have h1 := mul_pos ht.1 (sub_pos.2 hrr')
  have h2 := mul_lt_of_lt_one_left (sub_pos.2 hrr') ht.2
  rw [radialArc, mem_sdiff, mem_ball, mem_closedBall, dist_ray hv, not_le]
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (Or.inr (by linarith))⟩
  · rw [if_neg hi]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_abs.2 (Or.inl (by linarith))⟩

/-- The two segments are nowhere tangent to a sphere about `c`. -/
theorem inner_deriv_radialArc_ne_zero (hr : 0 < r) (hrr' : r < r') (hv : ‖v‖ = 1) (i : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    inner ℝ (deriv (radialArc c v r r' i) t) (radialArc c v r r' i t - c) ≠ 0 := by
  have h1 := mul_nonneg ht.1 (sub_pos.2 hrr').le
  have h2 := mul_le_of_le_one_left (sub_pos.2 hrr').le ht.2
  rw [radialArc, inner_deriv_ray hv]
  refine mul_ne_zero (sub_pos.2 hrr').ne' ?_
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact ne_of_lt (by linarith)
  · rw [if_neg hi]
    exact ne_of_gt (by linarith)

/-! ### Polar coordinates in the plane of the first two coordinates -/

/-- The point of the plane of the first two coordinates with polar coordinates `ρ` and `θ`. -/
noncomputable def polar (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (ρ * Real.cos θ) (ρ * Real.sin θ) 0

/-- The square of the distance of a point from the origin is the square of its polar radius. -/
theorem dist_polar_zero_sq (ρ θ : ℝ) : dist (polar ρ θ) 0 ^ 2 = ρ ^ 2 := by
  rw [polar, dist_vec_zero_sq]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The curve whose polar coordinates are the affine functions `ρ₀ + ρ₁ t` and `θ₀ + θ₁ t` of
the parameter. -/
noncomputable def polarArc (ρ₀ ρ₁ θ₀ θ₁ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polar (ρ₀ + ρ₁ * t) (θ₀ + θ₁ * t)

variable {ρ₀ ρ₁ θ₀ θ₁ : ℝ}

/-- The velocity of a curve with affine polar coordinates. -/
theorem hasDerivAt_polarArc (t : ℝ) : HasDerivAt (polarArc ρ₀ ρ₁ θ₀ θ₁)
    (vec (ρ₁ * Real.cos (θ₀ + θ₁ * t) - (ρ₀ + ρ₁ * t) * θ₁ * Real.sin (θ₀ + θ₁ * t))
      (ρ₁ * Real.sin (θ₀ + θ₁ * t) + (ρ₀ + ρ₁ * t) * θ₁ * Real.cos (θ₀ + θ₁ * t)) 0) t := by
  have hρ : HasDerivAt (fun t : ℝ => ρ₀ + ρ₁ * t) ρ₁ t := by
    simpa using ((hasDerivAt_id t).const_mul ρ₁).const_add ρ₀
  have hθ : HasDerivAt (fun t : ℝ => θ₀ + θ₁ * t) θ₁ t := by
    simpa using ((hasDerivAt_id t).const_mul θ₁).const_add θ₀
  have h1 := hρ.mul hθ.cos
  have h2 := hρ.mul hθ.sin
  have h3 : HasDerivAt (polarArc ρ₀ ρ₁ θ₀ θ₁) _ t :=
    hasDerivAt_vec h1 h2 (hasDerivAt_const t (0 : ℝ))
  convert h3 using 1
  rw [vec_eq_iff]
  exact ⟨by ring, by ring, rfl⟩

/-- The velocity of a curve with affine polar coordinates. -/
theorem deriv_polarArc (t : ℝ) : deriv (polarArc ρ₀ ρ₁ θ₀ θ₁) t =
    vec (ρ₁ * Real.cos (θ₀ + θ₁ * t) - (ρ₀ + ρ₁ * t) * θ₁ * Real.sin (θ₀ + θ₁ * t))
      (ρ₁ * Real.sin (θ₀ + θ₁ * t) + (ρ₀ + ρ₁ * t) * θ₁ * Real.cos (θ₀ + θ₁ * t)) 0 :=
  (hasDerivAt_polarArc t).deriv

/-- A curve with affine polar coordinates is smooth. -/
theorem contDiff_polarArc : ContDiff ℝ ∞ (polarArc ρ₀ ρ₁ θ₀ θ₁) := by
  unfold polarArc polar
  exact contDiff_vec (by fun_prop) (by fun_prop) contDiff_const

/-- A curve with affine polar coordinates whose radius changes has nowhere zero velocity. -/
theorem deriv_polarArc_ne_zero (hρ : ρ₁ ≠ 0) (t : ℝ) : deriv (polarArc ρ₀ ρ₁ θ₀ θ₁) t ≠ 0 := by
  rw [deriv_polarArc, ← vec_zero, Ne, vec_eq_iff]
  rintro ⟨h1, h2, -⟩
  have h3 : ρ₁ ^ 2 + ((ρ₀ + ρ₁ * t) * θ₁) ^ 2 = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ₀ + θ₁ * t)]
  have h4 : ρ₁ ^ 2 = 0 := by nlinarith [sq_nonneg ((ρ₀ + ρ₁ * t) * θ₁), sq_nonneg ρ₁]
  exact hρ (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- The inner product of the velocity of a curve with affine polar coordinates with the vector
from the origin to its point. -/
theorem inner_deriv_polarArc (t : ℝ) :
    inner ℝ (deriv (polarArc ρ₀ ρ₁ θ₀ θ₁) t) (polarArc ρ₀ ρ₁ θ₀ θ₁ t - 0) =
      ρ₁ * (ρ₀ + ρ₁ * t) := by
  rw [deriv_polarArc, sub_zero, polarArc, polar, inner_vec]
  linear_combination (ρ₁ * (ρ₀ + ρ₁ * t)) * Real.sin_sq_add_cos_sq (θ₀ + θ₁ * t)

/-- The third coordinate vector is not a multiple of the velocity of a curve in the plane of the
first two coordinates. -/
theorem vec_ne_smul_deriv_polarArc (t a : ℝ) :
    vec 0 0 1 ≠ a • deriv (polarArc ρ₀ ρ₁ θ₀ θ₁) t := by
  rw [deriv_polarArc, smul_vec, Ne, vec_eq_iff]
  rintro ⟨-, -, h⟩
  simp at h

/-- A curve with affine polar coordinates whose radius changes and keeps its sign is injective on
`[0, 1]`. -/
theorem polarArc_injOn (hρ : ρ₁ ≠ 0)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, 0 ≤ (ρ₀ + ρ₁ * t) * (ρ₀ + ρ₁ * t')) :
    InjOn (polarArc ρ₀ ρ₁ θ₀ θ₁) (Icc (0 : ℝ) 1) := by
  intro t ht t' ht' e
  have h1 := dist_polar_zero_sq (ρ₀ + ρ₁ * t) (θ₀ + θ₁ * t)
  have h2 := dist_polar_zero_sq (ρ₀ + ρ₁ * t') (θ₀ + θ₁ * t')
  have h3 : (ρ₀ + ρ₁ * t) ^ 2 = (ρ₀ + ρ₁ * t') ^ 2 := by
    rw [← h1, ← h2]
    exact congrArg (fun x => dist x 0 ^ 2) e
  have h4 : ρ₀ + ρ₁ * t = ρ₀ + ρ₁ * t' := by
    have h5 : (ρ₀ + ρ₁ * t - (ρ₀ + ρ₁ * t')) * (ρ₀ + ρ₁ * t + (ρ₀ + ρ₁ * t')) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · have h7 := h0 t ht t' ht'
      have h8 : ρ₀ + ρ₁ * t = -(ρ₀ + ρ₁ * t') := by linarith
      rw [h8] at h7
      have h9 : ρ₀ + ρ₁ * t' = 0 := by nlinarith [sq_nonneg (ρ₀ + ρ₁ * t')]
      linarith
  exact mul_left_cancel₀ hρ (add_left_cancel h4)

/-- The first coordinate of a point of a curve with affine polar coordinates. -/
theorem polarArc_apply_zero (t : ℝ) :
    polarArc ρ₀ ρ₁ θ₀ θ₁ t 0 = (ρ₀ + ρ₁ * t) * Real.cos (θ₀ + θ₁ * t) := by
  rw [polarArc, polar, vec_apply_zero]

/-- The second coordinate of a point of a curve with affine polar coordinates. -/
theorem polarArc_apply_one (t : ℝ) :
    polarArc ρ₀ ρ₁ θ₀ θ₁ t 1 = (ρ₀ + ρ₁ * t) * Real.sin (θ₀ + θ₁ * t) := by
  rw [polarArc, polar, vec_apply_one]

/-- The square of the distance from the origin of a point of a curve with affine polar
coordinates. -/
theorem dist_polarArc_zero_sq (t : ℝ) :
    dist (polarArc ρ₀ ρ₁ θ₀ θ₁ t) 0 ^ 2 = (ρ₀ + ρ₁ * t) ^ 2 :=
  dist_polar_zero_sq _ _

/-- The starting point of a curve with affine polar coordinates. -/
theorem polarArc_zero : polarArc ρ₀ ρ₁ θ₀ θ₁ 0 = polar ρ₀ θ₀ := by
  rw [polarArc, mul_zero, mul_zero, add_zero, add_zero]

/-- The end point of a curve with affine polar coordinates. -/
theorem polarArc_one : polarArc ρ₀ ρ₁ θ₀ θ₁ 1 = polar (ρ₀ + ρ₁) (θ₀ + θ₁) := by
  rw [polarArc, mul_one, mul_one]

/-- The points with polar angle `0` lie on the first coordinate axis. -/
theorem polar_zero (ρ : ℝ) : polar ρ 0 = vec ρ 0 0 := by
  rw [polar, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]

/-- The points with polar angle a quarter of a full turn lie on the second coordinate axis. -/
theorem polar_pi_div_two (ρ : ℝ) : polar ρ (Real.pi / 2) = vec 0 ρ 0 := by
  rw [polar, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero]

/-- Sine plus cosine is positive on the first quarter of the circle. -/
theorem sin_add_cos_pos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 2) :
    0 < Real.sin u + Real.cos u := by
  have hs : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  nlinarith [Real.sin_sq_add_cos_sq u]

end Knot.BallCurve
