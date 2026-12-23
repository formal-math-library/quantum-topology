/-
Round balls and the standard links of Euclidean three-space: distances in coordinates, the
trivial links, the Hopf link, and the sheared trivial link, which is isotopic to the trivial link
although no round sphere separates its two components.
-/
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.UnitUnlink

/-!
# Balls around components of the standard links

* `Knot.dist_sq_eq`: the square of the distance of two points of `ℝ³` in coordinates.
* `Knot.dist_unlink_zero_lt`, `Knot.lt_dist_unlink_zero`: the ball of radius `3 / 2` about the
  origin contains the first circle of a trivial link and misses the others.
* `Knot.dist_hopfLink_zero_lt`: the Hopf link lies in the ball of radius `3` about the origin.
* `Knot.shearedUnlink_isotopic_unlink`: the sheared trivial link is isotopic to the trivial link
  with two components, along the segments between corresponding points.
* `Knot.shearedUnlink_not_separated_by_sphere`: no round sphere has one component of the sheared
  trivial link inside and the other outside.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The square of the distance of two points of `ℝ³`, in coordinates. -/
theorem dist_sq_eq (q p : EuclideanSpace ℝ (Fin 3)) :
    dist q p ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- A point is at a distance less than `r` from `p` when the sum of the squares of the
differences of the coordinates is less than `r ^ 2`. -/
theorem dist_lt_of_sq_lt {q p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 < r ^ 2) : dist q p < r := by
  rw [← dist_sq_eq] at h
  exact lt_of_pow_lt_pow_left₀ 2 hr h

/-- A point is at a distance greater than `r` from `p` when the sum of the squares of the
differences of the coordinates is greater than `r ^ 2`. -/
theorem lt_dist_of_sq_lt {q p : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (h : r ^ 2 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2) : r < dist q p := by
  rw [← dist_sq_eq] at h
  exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h

/-- The first circle of a trivial link lies in the ball of radius `3 / 2` about the origin. -/
theorem dist_unlink_zero_lt (n : ℕ) (i : Fin n) (hi : (i : ℕ) = 0) (t : ℝ) :
    dist (unlink n i t) 0 < 3 / 2 := by
  refine dist_lt_of_sq_lt (by norm_num) ?_
  rw [unlink_apply, hi]
  have h := Real.sin_sq_add_cos_sq t
  simp
  nlinarith

/-- The other circles of a trivial link lie outside the ball of radius `3 / 2` about the
origin. -/
theorem lt_dist_unlink_zero (n : ℕ) (i : Fin n) (hi : (i : ℕ) ≠ 0) (t : ℝ) :
    3 / 2 < dist (unlink n i t) 0 := by
  refine lt_dist_of_sq_lt ?_
  rw [unlink_apply]
  have hi' : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hc := Real.neg_one_le_cos t
  have hs := sq_nonneg (Real.sin t)
  simp
  nlinarith

/-- The unknot lies in the ball of radius `2` about the origin. -/
theorem dist_unknot_zero_lt (i : Fin 1) (t : ℝ) : dist (unknot i t) 0 < 2 := by
  refine dist_lt_of_sq_lt (by norm_num) ?_
  have h := Real.sin_sq_add_cos_sq t
  simp [unknot, Link.ofContDiff, unknotCurve]

/-- The Hopf link lies in the ball of radius `3` about the origin. -/
theorem dist_hopfLink_zero_lt (i : Fin 2) (t : ℝ) : dist (hopfLink i t) 0 < 3 := by
  refine dist_lt_of_sq_lt (by norm_num) ?_
  rw [hopfLink_apply]
  have h := Real.sin_sq_add_cos_sq t
  have hc := Real.cos_le_one t
  fin_cases i
  · simp [hopfCurve]
  · simp [hopfCurve]
    nlinarith

/-- The points of the sheared trivial link. -/
theorem shearedUnlink_eq (i : Fin 2) (t : ℝ) :
    shearedUnlink i t =
      !₂[3 * ((i : ℕ) : ℝ) + Real.cos t - 3 * Real.sin t ^ 2, Real.sin t, 0] := by
  rw [shearedUnlink_apply, unlink_apply, parabolicShear_apply]
  ext k
  fin_cases k <;> simp

/-- The velocity of a component of the trivial link. -/
theorem hasDerivAt_unlink (n : ℕ) (i : Fin n) (t : ℝ) :
    HasDerivAt (unlink n i) (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  have h : unlink n i = fun s : ℝ =>
      (!₂[3 * ((i : ℕ) : ℝ) + Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3)) :=
    funext fun s => unlink_apply n i s
  rw [h, hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · simpa using (Real.hasDerivAt_cos t).const_add (3 * ((i : ℕ) : ℝ))
  · simpa using Real.hasDerivAt_sin t
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The velocity of a component of the sheared trivial link. -/
theorem hasDerivAt_shearedUnlink (i : Fin 2) (t : ℝ) :
    HasDerivAt (shearedUnlink i)
      (!₂[-Real.sin t - 6 * Real.sin t * Real.cos t, Real.cos t, 0] :
        EuclideanSpace ℝ (Fin 3)) t := by
  have h : shearedUnlink i = fun s : ℝ =>
      (!₂[3 * ((i : ℕ) : ℝ) + Real.cos s - 3 * Real.sin s ^ 2, Real.sin s, 0] :
        EuclideanSpace ℝ (Fin 3)) :=
    funext fun s => shearedUnlink_eq i s
  rw [h, hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · have h1 : HasDerivAt (fun s : ℝ => 3 * ((i : ℕ) : ℝ) + Real.cos s - 3 * Real.sin s ^ 2)
        (-Real.sin t - 6 * Real.sin t * Real.cos t) t :=
      (((Real.hasDerivAt_cos t).const_add (3 * ((i : ℕ) : ℝ))).sub
        (((Real.hasDerivAt_sin t).pow 2).const_mul 3)).congr_deriv (by simp; ring)
    exact h1
  · simpa using Real.hasDerivAt_sin t
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The sheared trivial link is isotopic to the trivial link with two components: the segments
between corresponding points of the two links sweep out links, the images of the trivial link
under the shears `(x, y, z) ↦ (x - 3 (1 - a) y², y, z)`. -/
theorem shearedUnlink_isotopic_unlink : shearedUnlink.IsotopicB (unlink 2) := by
  refine Link.isotopic_of_segment _ _ (fun a _ i t h0 => ?_) (fun a _ i j s t h => ?_)
  · rw [(hasDerivAt_shearedUnlink i t).deriv, (hasDerivAt_unlink 2 i t).deriv] at h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1
    have h2 := congrFun (congrArg WithLp.ofLp h0) 0
    simp at h1 h2
    have hc : Real.cos t = 0 := by linarith
    rw [hc] at h2
    have hs : Real.sin t = 0 := by linarith
    have h3 := Real.sin_sq_add_cos_sq t
    rw [hc, hs] at h3
    norm_num at h3
  · rw [shearedUnlink_eq, shearedUnlink_eq, unlink_apply, unlink_apply] at h
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h1 h2
    have hs : Real.sin s = Real.sin t := by linarith
    rw [hs] at h2
    have h3 : 3 * ((i : ℕ) : ℝ) + Real.cos s = 3 * ((j : ℕ) : ℝ) + Real.cos t := by linarith
    have hcs := Real.neg_one_le_cos s
    have hcs' := Real.cos_le_one s
    have hct := Real.neg_one_le_cos t
    have hct' := Real.cos_le_one t
    have hij : i = j := by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        simp at h3
        linarith
      · exfalso
        simp at h3
        linarith
      · rfl
    subst hij
    exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) hs⟩

/-- No round sphere has one component of the sheared trivial link inside and the other outside:
the points `(±1, 0, 0)` of the first component and the points `(0, ±1, 0)` of the second are the
vertices of a square, and the sums of the squares of the distances from any point to the two
pairs of opposite vertices are equal. -/
theorem shearedUnlink_not_separated_by_sphere (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (i j : Fin 2) (hij : i ≠ j) (hi : ∀ t, dist (shearedUnlink i t) p < r)
    (hj : ∀ t, r < dist (shearedUnlink j t) p) : False := by
  have key : ∀ (a b c d : EuclideanSpace ℝ (Fin 3)), dist a p < r → dist b p < r →
      r < dist c p → r < dist d p →
      dist a p ^ 2 + dist b p ^ 2 = dist c p ^ 2 + dist d p ^ 2 → False := by
    intro a b c d ha hb hc hd h
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg ha
    nlinarith [dist_nonneg (x := a) (y := p), dist_nonneg (x := b) (y := p),
      dist_nonneg (x := c) (y := p), dist_nonneg (x := d) (y := p)]
  have e : dist (shearedUnlink 0 0) p ^ 2 + dist (shearedUnlink 0 Real.pi) p ^ 2 =
      dist (shearedUnlink 1 (Real.pi / 2)) p ^ 2 +
        dist (shearedUnlink 1 (-(Real.pi / 2))) p ^ 2 := by
    rw [shearedUnlink_zero_zero, shearedUnlink_zero_pi, shearedUnlink_one_pi_div_two,
      shearedUnlink_one_neg_pi_div_two, dist_sq_eq, dist_sq_eq, dist_sq_eq, dist_sq_eq]
    simp
    ring
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact key _ _ _ _ (hi 0) (hi Real.pi) (hj (Real.pi / 2)) (hj (-(Real.pi / 2))) e
  · exact key _ _ _ _ (hi (Real.pi / 2)) (hi (-(Real.pi / 2))) (hj 0) (hj Real.pi) e.symm
  · exact hij rfl

end Knot
