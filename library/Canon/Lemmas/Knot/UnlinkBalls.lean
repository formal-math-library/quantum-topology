/-
The trivial link with `m + n` components as a union of two trivial links in disjoint balls.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.SplitBall
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.UnitUnlink

/-!
# The trivial link in two balls

The model `Knot.unlink (m + n)` of the trivial link consists of the circles of `Knot.unlink m`
and of a translate of `Knot.unlink n`; the first `m` circles lie in the ball of radius `3 m - 2`
about the origin, the last `n` circles lie in the ball of radius `3 n + 1` about the point
`(3 (m + n), 0, 0)`, and the two balls are disjoint.  Likewise the Hopf link with a distant
circle consists of the Hopf link, in the ball of radius `3` about the origin, and of a translate
of the standard unknot, in the ball of radius `2` about `(10, 0, 0)`.
-/

open scoped Manifold

namespace Knot

/-- A point is at a distance at most `r` from `p` when the sum of the squares of the differences
of the coordinates is at most `r ^ 2`. -/
theorem dist_le_of_sq_le {q p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 ≤ r ^ 2) : dist q p ≤ r := by
  rw [← dist_sq_eq] at h
  exact le_of_sq_le_sq h hr

/-- The first `m` circles of the trivial link with `m + n` components are the trivial link with
`m` components. -/
theorem unlink_sublink_castAddEmb (m n : ℕ) :
    (unlink (m + n)).sublink (Fin.castAddEmb n) = unlink m :=
  Link.ext fun i t => by
    show unlink (m + n) (Fin.castAdd n i) t = unlink m i t
    rw [unlink_apply, unlink_apply, Fin.val_castAdd]

/-- The last `n` circles of the trivial link with `m + n` components are the trivial link with
`n` components translated by `3 m` along the first axis. -/
theorem unlink_sublink_natAddEmb (m n : ℕ) :
    (unlink (m + n)).sublink (Fin.natAddEmb m) = (unlink n).translate !₂[3 * (m : ℝ), 0, 0] :=
  Link.ext fun j t => by
    show unlink (m + n) (Fin.natAdd m j) t = unlink n j t + !₂[3 * (m : ℝ), 0, 0]
    rw [unlink_apply, unlink_apply, Fin.val_natAdd]
    ext k
    fin_cases k <;> simp
    ring

/-- The last `n` circles of the trivial link with `m + n` components form a trivial link. -/
theorem unlink_sublink_natAddEmb_isotopic (m n : ℕ) :
    ((unlink (m + n)).sublink (Fin.natAddEmb m)).IsotopicB (unlink n) := by
  rw [unlink_sublink_natAddEmb]
  exact Link.translate_isotopic _ _

/-- The first `m` circles of the trivial link with `m + n` components lie in the ball of radius
`3 m - 2` about the origin. -/
theorem unlink_castAdd_mem_closedBall (m n : ℕ) (i : Fin m) (t : ℝ) :
    unlink (m + n) (Fin.castAdd n i) t ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 * (m : ℝ) - 2) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc := Real.cos_le_one t
  have hs := Real.sin_sq_add_cos_sq t
  rw [Metric.mem_closedBall]
  refine dist_le_of_sq_le (by linarith) ?_
  rw [unlink_apply, Fin.val_castAdd]
  simp
  nlinarith

/-- The last `n` circles of the trivial link with `m + n` components lie in the ball of radius
`3 n + 1` about the point `(3 (m + n), 0, 0)`. -/
theorem unlink_natAdd_mem_closedBall (m n : ℕ) (j : Fin n) (t : ℝ) :
    unlink (m + n) (Fin.natAdd m j) t ∈
      Metric.closedBall (!₂[3 * ((m : ℝ) + n), 0, 0] : EuclideanSpace ℝ (Fin 3))
        (3 * (n : ℝ) + 1) := by
  have hj : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc := Real.neg_one_le_cos t
  have hs := Real.sin_sq_add_cos_sq t
  rw [Metric.mem_closedBall]
  refine dist_le_of_sq_le (by linarith) ?_
  rw [unlink_apply, Fin.val_natAdd]
  simp
  nlinarith

/-- The two balls that contain the first `m` and the last `n` circles of the trivial link with
`m + n` components are disjoint. -/
theorem disjoint_closedBall_unlink (m n : ℕ) :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 * (m : ℝ) - 2))
      (Metric.closedBall (!₂[3 * ((m : ℝ) + n), 0, 0] : EuclideanSpace ℝ (Fin 3))
        (3 * (n : ℝ) + 1)) := by
  apply Metric.closedBall_disjoint_closedBall
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : dist (0 : EuclideanSpace ℝ (Fin 3)) !₂[3 * ((m : ℝ) + n), 0, 0] =
      3 * ((m : ℝ) + n) := by
    have h := dist_sq_eq (0 : EuclideanSpace ℝ (Fin 3)) !₂[3 * ((m : ℝ) + n), 0, 0]
    have h' : dist (0 : EuclideanSpace ℝ (Fin 3)) !₂[3 * ((m : ℝ) + n), 0, 0] ^ 2 =
        (3 * ((m : ℝ) + n)) ^ 2 := by
      rw [h]
      simp
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).1 h'
  rw [hd]
  linarith

/-! ### The Hopf link with a distant circle -/

/-- The first two circles of the Hopf link with a distant circle form the Hopf link. -/
theorem hopfWithCircle_sublink_castAddEmb :
    hopfWithCircle.sublink (Fin.castAddEmb 1) = hopfLink := by
  rw [← hopfWithCircle_sublink]
  exact Link.ext fun i t => rfl

/-- The third circle of the Hopf link with a distant circle is the standard unknot translated by
`10` along the first axis. -/
theorem hopfWithCircle_sublink_natAddEmb :
    hopfWithCircle.sublink (Fin.natAddEmb 2) = unknot.translate !₂[(10 : ℝ), 0, 0] :=
  Link.ext fun j t => by
    show hopfWithCircleCurve (Fin.natAdd 2 j) t = unknotCurve t + !₂[(10 : ℝ), 0, 0]
    have hj : Fin.natAdd 2 j = (2 : Fin 3) := by
      fin_cases j
      rfl
    rw [hj]
    show xyCircle 10 t = unknotCurve t + !₂[(10 : ℝ), 0, 0]
    ext k
    fin_cases k <;> simp [xyCircle, unknotCurve]
    ring

/-- The third circle of the Hopf link with a distant circle is a trivial knot. -/
theorem hopfWithCircle_sublink_natAddEmb_isotopic :
    (hopfWithCircle.sublink (Fin.natAddEmb 2)).IsotopicB unknot := by
  rw [hopfWithCircle_sublink_natAddEmb]
  exact Link.translate_isotopic _ _

/-- The Hopf link lies in the ball of radius `3` about the origin. -/
theorem hopfLink_mem_closedBall (i : Fin 2) (t : ℝ) :
    hopfLink i t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 :=
  Metric.mem_closedBall.2 (dist_hopfLink_zero_lt i t).le

/-- The two circles of the Hopf link inside the Hopf link with a distant circle lie in the ball
of radius `3` about the origin. -/
theorem hopfWithCircle_castAdd_mem_closedBall (i : Fin 2) (t : ℝ) :
    hopfWithCircle (Fin.castAdd 1 i) t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
  have h : hopfWithCircle (Fin.castAdd 1 i) t = hopfLink i t :=
    congrArg (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 => L i t)
      hopfWithCircle_sublink_castAddEmb
  rw [h]
  exact hopfLink_mem_closedBall i t

/-- The distant circle lies in the ball of radius `2` about its centre `(10, 0, 0)`. -/
theorem hopfWithCircle_natAdd_mem_closedBall (j : Fin 1) (t : ℝ) :
    hopfWithCircle (Fin.natAdd 2 j) t ∈
      Metric.closedBall (!₂[(10 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 2 := by
  have hj : Fin.natAdd 2 j = (2 : Fin 3) := by
    fin_cases j
    rfl
  rw [hj, Metric.mem_closedBall]
  refine dist_le_of_sq_le (by norm_num) ?_
  rw [hopfWithCircle_apply]
  simp [hopfWithCircleCurve, xyCircle]

/-- The ball of radius `3` about the origin and the ball of radius `2` about `(10, 0, 0)` are
disjoint. -/
theorem disjoint_closedBall_hopfWithCircle :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      (Metric.closedBall (!₂[(10 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) 2) := by
  apply Metric.closedBall_disjoint_closedBall
  refine lt_dist_of_sq_lt ?_
  simp
  norm_num

end Knot
