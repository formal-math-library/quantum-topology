/-
Hyperbolic 3-space is a geodesic space satisfying the four-point condition.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hyperbolic 3-space is Gromov hyperbolic

The function `sinh (dist p q / 2)` is the Euclidean distance of `p` and `q` divided by
`2 √(p.t q.t)`, so it satisfies Ptolemy's inequality.  Taking logarithms gives the four-point
condition of Gromov.

## Main results

* `Hyperbolic.ptolemy_sinh_half_dist`: Ptolemy's inequality for `sinh (dist / 2)`.
* `Hyperbolic.dist_add_dist_le_max`: the four-point condition.
* `Hyperbolic.exists_segment`: any two points are joined by an isometrically parametrised segment.
-/

open Real Set Matrix

namespace Hyperbolic

open UpperHalfSpace Geodesic

/-- The point of Euclidean 3-space with the coordinates of a point of the upper half-space. -/
noncomputable def euclideanPoint (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.z.re, p.z.im, p.t]

/-- The square of the Euclidean distance of two points of the upper half-space. -/
theorem dist_euclideanPoint_sq (p q : UpperHalfSpace) :
    dist (euclideanPoint p) (euclideanPoint q) ^ 2 =
      Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [euclideanPoint, Real.dist_eq, sq_abs, Complex.normSq_apply]
  ring

/-- Ptolemy's inequality for the function `sinh (dist / 2)` on hyperbolic 3-space. -/
theorem ptolemy_sinh_half_dist (x y z w : UpperHalfSpace) :
    sinh (dist x z / 2) * sinh (dist y w / 2) ≤
      sinh (dist x y / 2) * sinh (dist z w / 2) + sinh (dist x w / 2) * sinh (dist y z / 2) := by
  have key : ∀ p q : UpperHalfSpace,
      sinh (dist p q / 2) = dist (euclideanPoint p) (euclideanPoint q) / (2 * √p.t * √q.t) := by
    intro p q
    rw [sinh_half_dist, ← dist_euclideanPoint_sq, Real.sqrt_sq dist_nonneg,
      Real.sqrt_mul p.t_pos.le, mul_assoc]
  simp only [key]
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist (euclideanPoint x)
    (euclideanPoint y) (euclideanPoint z) (euclideanPoint w)
  have hx := Real.sqrt_pos.2 x.t_pos
  have hy := Real.sqrt_pos.2 y.t_pos
  have hz := Real.sqrt_pos.2 z.t_pos
  have hw := Real.sqrt_pos.2 w.t_pos
  field_simp
  nlinarith [h, dist_comm (euclideanPoint w) (euclideanPoint z)]

/-- The four-point condition: hyperbolic 3-space is Gromov hyperbolic. -/
theorem dist_add_dist_le_max (x y z w : UpperHalfSpace) :
    dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) + 6 := by
  have tri : ∀ a b c d : UpperHalfSpace, dist a b ≤ 2 →
      dist a b + dist c d ≤ dist a c + dist b d + 4 := by
    intro a b c d hab
    linarith [dist_triangle c a d, dist_triangle a b d, dist_comm c a]
  by_cases hxz : dist x z ≤ 2
  · have := tri x z y w hxz
    linarith [le_max_left (dist x y + dist z w) (dist x w + dist y z)]
  by_cases hyw : dist y w ≤ 2
  · have := tri y w x z hyw
    linarith [le_max_left (dist x y + dist z w) (dist x w + dist y z), dist_comm y x,
      dist_comm w z]
  rw [not_le] at hxz hyw
  set a := dist x z / 2 with ha
  set b := dist y w / 2 with hb
  set M := max (dist x y + dist z w) (dist x w + dist y z) with hM
  have lower : ∀ u : ℝ, 1 ≤ u → exp u / 3 ≤ sinh u := by
    intro u hu
    have h1 : exp (-u) ≤ exp u / 3 := by
      have h2 : (3 : ℝ) ≤ exp (2 * u) := by linarith [add_one_le_exp (2 * u)]
      have h3 : exp (2 * u) * exp (-u) = exp u := by rw [← exp_add]; ring_nf
      nlinarith [exp_pos (-u)]
    rw [Real.sinh_eq]
    linarith
  have upper : ∀ u : ℝ, sinh u ≤ exp u / 2 := fun u => by
    rw [Real.sinh_eq]
    linarith [exp_pos (-u)]
  have pos : ∀ p q : UpperHalfSpace, 0 ≤ sinh (dist p q / 2) := fun p q =>
    Real.sinh_nonneg_iff.2 (by linarith [dist_nonneg (x := p) (y := q)])
  have prod : ∀ p q r s : UpperHalfSpace, dist p q + dist r s ≤ M →
      sinh (dist p q / 2) * sinh (dist r s / 2) ≤ exp (M / 2) / 4 := by
    intro p q r s hle
    calc sinh (dist p q / 2) * sinh (dist r s / 2)
        ≤ exp (dist p q / 2) / 2 * (exp (dist r s / 2) / 2) :=
          mul_le_mul (upper _) (upper _) (pos r s) (by positivity)
      _ = exp ((dist p q + dist r s) / 2) / 4 := by rw [add_div, exp_add]; ring
      _ ≤ exp (M / 2) / 4 := by gcongr
  have hlow : exp (a + b) / 9 ≤ sinh a * sinh b := by
    have := mul_le_mul (lower a (by linarith)) (lower b (by linarith)) (by positivity) (pos x z)
    rw [exp_add]
    linarith
  have hmain : exp (a + b) ≤ exp (M / 2 + 3) := by
    have h := ptolemy_sinh_half_dist x y z w
    have h1 := prod x y z w (le_max_left _ _)
    have h2 := prod x w y z (le_max_right _ _)
    have h3 : (4.5 : ℝ) * exp (M / 2) ≤ exp (M / 2 + 3) := by
      have h4 : exp 1 * exp 2 = exp 3 := by rw [← exp_add]; norm_num
      have h5 : (4.5 : ℝ) ≤ exp 3 := by
        nlinarith [add_one_le_exp (1 : ℝ), add_one_le_exp (2 : ℝ)]
      rw [exp_add]
      nlinarith [exp_pos (M / 2)]
    linarith
  have := exp_le_exp.1 hmain
  linarith

/-- Two points of hyperbolic 3-space are joined by a segment parametrised by arc length. -/
theorem exists_segment (p q : UpperHalfSpace) :
    ∃ f : ℝ → UpperHalfSpace, f 0 = p ∧ f (dist p q) = q ∧
      ∀ s t : ℝ, dist (f s) (f t) = |s - t| := by
  obtain ⟨g, ⟨p', hp', hp⟩, ⟨q', hq', hq⟩⟩ := exists_image_axis_mem_mem p q
  rw [← range_axisPoint] at hp' hq'
  obtain ⟨σ, rfl⟩ := hp'
  obtain ⟨τ, rfl⟩ := hq'
  have hd : dist p q = |σ - τ| := by rw [← hp, ← hq, dist_smul, dist_axisPoint]
  rcases le_total σ τ with h | h
  · refine ⟨fun s => g • axisPoint (σ + s), by simpa using hp, ?_, fun s t => ?_⟩
    · rw [hd, abs_of_nonpos (by linarith)]
      simpa using hq
    · rw [dist_smul, dist_axisPoint, add_sub_add_left_eq_sub]
  · refine ⟨fun s => g • axisPoint (σ - s), by simpa using hp, ?_, fun s t => ?_⟩
    · rw [hd, abs_of_nonneg (by linarith)]
      simpa using hq
    · rw [dist_smul, dist_axisPoint, sub_sub_sub_cancel_left, abs_sub_comm]

end Hyperbolic
