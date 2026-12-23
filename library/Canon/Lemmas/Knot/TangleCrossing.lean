/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.TangleScale

/-!
# The crossing of two strands as a tangle in the box

`Tangle.crossing c` is the two-strand tangle with the arcs `s ↦ (1 + s, 0, s)` and
`s ↦ (2 - s, c s (1 - s), s)`, the image of `FramedTangle.twist 2` under
`(x, y, z) ↦ (x, c y, z)`. Its projection to the `(x, z)`-plane has exactly one double point,
`(3/2, 1/2)`, the image of the middles of the two arcs. Seen from `y = -∞`, the first arc is in
front there for `c > 0` and behind for `c < 0`.

## Main results

* `Tangle.crossing_projection_eq_iff`: the double points of the projection.
* `Tangle.crossing_over_iff_of_pos`, `Tangle.crossing_over_iff_of_neg`: the pairs of points with
  one projection and the first nearer the viewer.
* `Tangle.crossing_velocity_zero`, `Tangle.crossing_velocity_one`: the velocities.
-/

open Function Set

namespace Tangle

/-- The middle of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The crossing of two strands `s ↦ (1 + s, 0, s)` and `s ↦ (2 - s, c s (1 - s), s)`: the image
of `FramedTangle.twist 2` under `(x, y, z) ↦ (x, c y, z)`, for `0 < |c| ≤ 1`. -/
noncomputable def crossing (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1) :
    Tangle (TangleSkeleton.twist 2) :=
  (FramedTangle.twist 2).toTangle.scaleY c hc hc1

variable (c : ℝ) (hc : c ≠ 0) (hc1 : |c| ≤ 1)

/-- The crossing of two strands has height `1`. -/
theorem crossing_height : (crossing c hc hc1).height = 1 := rfl

/-- A point of the skeleton of the crossing lies on one of the two arcs. -/
theorem crossing_point (p : (TangleSkeleton.twist 2).Point) :
    ∃ j : Fin 2, ∃ s : unitInterval, p = .inr (j, s) := by
  rcases p with ⟨i, _⟩ | ⟨j, s⟩
  · exact i.elim0
  · exact ⟨j, s, rfl⟩

/-- The arc `FramedTangle.twistArc 2 0` is the curve `s ↦ (1 + s, 0, s)`. -/
theorem twistArc_two_zero (s : ℝ) : FramedTangle.twistArc 2 0 s = !₂[1 + s, 0, s] := by
  ext i
  fin_cases i <;> norm_num [FramedTangle.twistArc]

/-- The arc `FramedTangle.twistArc 2 1` is the curve `s ↦ (2 - s, s (1 - s), s)`. -/
theorem twistArc_two_one (s : ℝ) : FramedTangle.twistArc 2 1 s = !₂[2 - s, s * (1 - s), s] := by
  ext i
  fin_cases i <;> norm_num [FramedTangle.twistArc]
  ring

/-- A curve `s ↦ (u s, v s, w s)` in `ℝ³` has the velocity `(u', v', w')`. -/
theorem hasDerivAt_triple {u v w : ℝ → ℝ} {u' v' w' x : ℝ} (hu : HasDerivAt u u' x)
    (hv : HasDerivAt v v' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun s => (!₂[u s, v s, w s] : EuclideanSpace ℝ (Fin 3))) !₂[u', v', w'] x := by
  have h : (fun s => (!₂[u s, v s, w s] : EuclideanSpace ℝ (Fin 3))) =
      fun s => u s • !₂[1, 0, 0] + v s • !₂[0, 1, 0] + w s • !₂[0, 0, 1] := by
    funext s
    ext i
    fin_cases i <;> simp
  have h' : (!₂[u', v', w'] : EuclideanSpace ℝ (Fin 3)) =
      u' • !₂[1, 0, 0] + v' • !₂[0, 1, 0] + w' • !₂[0, 0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [h, h']
  exact ((hu.smul_const _).add (hv.smul_const _)).add (hw.smul_const _)

/-- The arc `FramedTangle.twistArc 2 0` has the constant velocity `(1, 0, 1)`. -/
theorem deriv_twistArc_two_zero (s : ℝ) :
    deriv (FramedTangle.twistArc 2 0) s = !₂[1, 0, 1] := by
  rw [show FramedTangle.twistArc 2 0 = fun s => !₂[1 + s, 0, s] from funext twistArc_two_zero]
  exact (hasDerivAt_triple ((hasDerivAt_id' s).const_add 1) (hasDerivAt_const s (0 : ℝ))
    (hasDerivAt_id' s)).deriv

/-- The arc `FramedTangle.twistArc 2 1` has the velocity `(-1, 1 - 2 s, 1)` at the time `s`. -/
theorem deriv_twistArc_two_one (s : ℝ) :
    deriv (FramedTangle.twistArc 2 1) s = !₂[-1, 1 - 2 * s, 1] := by
  rw [show FramedTangle.twistArc 2 1 = fun s => !₂[2 - s, s * (1 - s), s] from
    funext twistArc_two_one]
  have hv : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * s) s := by
    have h := (hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1)
    have e : (1 : ℝ) * (1 - s) + s * -1 = 1 - 2 * s := by ring
    rw [e] at h
    exact h
  exact (hasDerivAt_triple ((hasDerivAt_id' s).const_sub 2) hv (hasDerivAt_id' s)).deriv

/-- The first arc of the crossing is the segment `s ↦ (1 + s, 0, s)`. -/
theorem crossing_toFun_zero (s : unitInterval) :
    (crossing c hc hc1).toFun (.inr ((0 : Fin 2), s)) = !₂[1 + (s : ℝ), 0, s] := by
  change yScale c (FramedTangle.twistArc 2 0 s) = _
  rw [twistArc_two_zero, yScale_apply]
  ext i
  fin_cases i <;> simp

/-- The second arc of the crossing is `s ↦ (2 - s, c s (1 - s), s)`. -/
theorem crossing_toFun_one (s : unitInterval) :
    (crossing c hc hc1).toFun (.inr ((1 : Fin 2), s)) = !₂[2 - (s : ℝ), c * (s * (1 - s)), s] := by
  change yScale c (FramedTangle.twistArc 2 1 s) = _
  rw [twistArc_two_one, yScale_apply]
  ext i
  fin_cases i <;> simp

/-- The velocity of an arc of the crossing in terms of the arcs of `FramedTangle.twist 2`. -/
theorem deriv_crossing_arc (j : Fin 2) (s : ℝ) :
    deriv ((crossing c hc hc1).arc j) s = yScale c (deriv (FramedTangle.twistArc 2 j) s) :=
  deriv_scaleY_arc (FramedTangle.twist 2).toTangle c hc hc1 j s

/-- The velocity of the first arc of the crossing is `(1, 0, 1)`. -/
theorem crossing_velocity_zero (s : unitInterval) :
    (crossing c hc hc1).velocity (.inr ((0 : Fin 2), s)) = !₂[1, 0, 1] := by
  change deriv ((crossing c hc hc1).arc (0 : Fin 2)) s = _
  rw [deriv_crossing_arc, deriv_twistArc_two_zero, yScale_apply]
  ext i
  fin_cases i <;> simp

/-- The velocity of the second arc of the crossing at `s` is `(-1, c (1 - 2 s), 1)`. -/
theorem crossing_velocity_one (s : unitInterval) :
    (crossing c hc hc1).velocity (.inr ((1 : Fin 2), s)) = !₂[-1, c * (1 - 2 * (s : ℝ)), 1] := by
  change deriv ((crossing c hc hc1).arc (1 : Fin 2)) s = _
  rw [deriv_crossing_arc, deriv_twistArc_two_one, yScale_apply]
  ext i
  fin_cases i <;> simp

/-- The vertical component of the velocity of an arc of the crossing is `1`. -/
theorem deriv_crossing_arc_two (j : Fin 2) (s : ℝ) :
    deriv ((crossing c hc hc1).arc j) s 2 = 1 := by
  rw [deriv_crossing_arc, yScale_apply_two]
  fin_cases j
  · show deriv (FramedTangle.twistArc 2 0) s 2 = 1
    rw [deriv_twistArc_two_zero]
    rfl
  · show deriv (FramedTangle.twistArc 2 1) s 2 = 1
    rw [deriv_twistArc_two_one]
    rfl

/-- No velocity of an arc of the crossing is parallel to the direction `(0, 1, 0)` of the
viewer. -/
theorem crossing_arc_regular (j : Fin 2) (s a : ℝ) :
    (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ a • deriv ((crossing c hc hc1).arc j) s := by
  intro h
  have h2 := congrArg (· 2) h
  have h1 := congrArg (· 1) h
  simp only [PiLp.smul_apply, smul_eq_mul, deriv_crossing_arc_two, mul_one] at h2
  have ha : a = 0 := by simpa using h2.symm
  rw [ha] at h1
  simp at h1

/-- The projection of a point of the crossing. -/
theorem crossing_projection (j : Fin 2) (s : unitInterval) :
    (crossing c hc hc1).projection (.inr (j, s)) =
      (if j = 0 then 1 + (s : ℝ) else 2 - s, (s : ℝ)) := by
  fin_cases j
  · simp only [projection, Fin.zero_eta, crossing_toFun_zero]
    simp
  · simp only [projection, Fin.mk_one, crossing_toFun_one]
    simp

/-- The double points of the projection of the crossing: two points of the skeleton have one
projection exactly when they have one parameter and lie on one arc or in the middle. -/
theorem crossing_projection_eq_iff (j j' : Fin 2) (s s' : unitInterval) :
    (crossing c hc hc1).projection (.inr (j, s)) = (crossing c hc hc1).projection (.inr (j', s')) ↔
      s = s' ∧ (j = j' ∨ s = half) := by
  rw [crossing_projection, crossing_projection, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hs⟩
    obtain rfl : s = s' := Subtype.ext hs
    refine ⟨rfl, ?_⟩
    by_cases hj : j = j'
    · exact Or.inl hj
    · right
      apply Subtype.ext
      show (s : ℝ) = 1 / 2
      fin_cases j <;> fin_cases j' <;> simp at hj hx <;> linarith
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      fin_cases j <;> fin_cases j' <;> simp [half] <;> norm_num

/-- The depth `y` of a point of the crossing. -/
theorem crossing_toFun_apply_one (j : Fin 2) (s : unitInterval) :
    (crossing c hc hc1).toFun (.inr (j, s)) 1 =
      if j = 0 then 0 else c * ((s : ℝ) * (1 - s)) := by
  fin_cases j
  · simp only [Fin.zero_eta, crossing_toFun_zero]
    simp
  · simp only [Fin.mk_one, crossing_toFun_one]
    simp

/-- For `c > 0` the only pair of points of the crossing over one point of the plane with the
first nearer the viewer is (middle of the first arc, middle of the second arc). -/
theorem crossing_over_iff_of_pos (h0 : 0 < c) (p q : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).projection p = (crossing c hc hc1).projection q ∧
        (crossing c hc hc1).toFun p 1 < (crossing c hc hc1).toFun q 1 ↔
      p = .inr ((0 : Fin 2), half) ∧ q = .inr ((1 : Fin 2), half) := by
  obtain ⟨j, s, rfl⟩ := crossing_point p
  obtain ⟨j', s', rfl⟩ := crossing_point q
  rw [crossing_projection_eq_iff, crossing_toFun_apply_one, crossing_toFun_apply_one]
  constructor
  · rintro ⟨⟨rfl, hj⟩, hlt⟩
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hnn : 0 ≤ c * ((s : ℝ) * (1 - s)) :=
      mul_nonneg h0.le (mul_nonneg hs0 (by linarith))
    fin_cases j <;> fin_cases j' <;> simp at hj hlt
    · subst hj
      exact ⟨rfl, rfl⟩
    · linarith
  · rintro ⟨h1, h2⟩
    simp only [Sum.inr.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    refine ⟨⟨rfl, Or.inr rfl⟩, ?_⟩
    simp [half]
    norm_num
    linarith

/-- For `c < 0` the only pair of points of the crossing over one point of the plane with the
first nearer the viewer is (middle of the second arc, middle of the first arc). -/
theorem crossing_over_iff_of_neg (h0 : c < 0) (p q : (TangleSkeleton.twist 2).Point) :
    (crossing c hc hc1).projection p = (crossing c hc hc1).projection q ∧
        (crossing c hc hc1).toFun p 1 < (crossing c hc hc1).toFun q 1 ↔
      p = .inr ((1 : Fin 2), half) ∧ q = .inr ((0 : Fin 2), half) := by
  obtain ⟨j, s, rfl⟩ := crossing_point p
  obtain ⟨j', s', rfl⟩ := crossing_point q
  rw [crossing_projection_eq_iff, crossing_toFun_apply_one, crossing_toFun_apply_one]
  constructor
  · rintro ⟨⟨rfl, hj⟩, hlt⟩
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hnn : c * ((s : ℝ) * (1 - s)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h0.le (mul_nonneg hs0 (by linarith))
    fin_cases j <;> fin_cases j' <;> simp at hj hlt
    · linarith
    · subst hj
      exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    simp only [Sum.inr.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    refine ⟨⟨rfl, Or.inr rfl⟩, ?_⟩
    simp [half]
    norm_num
    linarith

end Tangle
