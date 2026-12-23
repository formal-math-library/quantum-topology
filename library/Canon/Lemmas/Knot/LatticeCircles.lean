/-
The coplanar circles of diameter one half centred at the lattice points of the first axis.
-/
import Canon.Lemmas.Knot.StandardCurves

/-!
# Coplanar circles of diameter `1/2` centred at lattice points

`Knot.latticeCircle i` is the circle of diameter `1/2` of the plane `z = 0` of `ℝ³` whose centre is
the lattice point `(i, 0, 0)`, run counterclockwise.  These circles are the components of the
standard trivial link `Knot.trivialLink`.  The file proves the four facts that make them the
components of a parametrized link: smoothness, periodicity, nowhere vanishing velocity, and
injectivity modulo the period together with disjointness of distinct circles.  Each of them is the
unit circle `Knot.xyCircle (4 i)` shrunk by the factor `1/4` towards the origin.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-- The circle of diameter `1/2` of the plane `z = 0` with centre the lattice point `(i, 0, 0)`,
run counterclockwise: `t ↦ (i + cos t / 4, sin t / 4, 0)`. -/
def latticeCircle (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(i : ℝ) + Real.cos t / 4, Real.sin t / 4, 0]

theorem latticeCircle_apply_zero (i : ℕ) (t : ℝ) :
    latticeCircle i t 0 = (i : ℝ) + Real.cos t / 4 := rfl

theorem latticeCircle_apply_one (i : ℕ) (t : ℝ) : latticeCircle i t 1 = Real.sin t / 4 := rfl

theorem latticeCircle_apply_two (i : ℕ) (t : ℝ) : latticeCircle i t 2 = 0 := rfl

/-- The lattice circle with centre `(i, 0, 0)` is the unit circle with centre `(4 i, 0, 0)`, shrunk
by the factor `1/4` towards the origin. -/
theorem latticeCircle_eq_smul_xyCircle (i : ℕ) (t : ℝ) :
    latticeCircle i t = (1 / 4 : ℝ) • xyCircle (4 * (i : ℝ)) t := by
  ext k
  fin_cases k
  · show (i : ℝ) + Real.cos t / 4 = 1 / 4 * (4 * (i : ℝ) + Real.cos t)
    ring
  · show Real.sin t / 4 = 1 / 4 * Real.sin t
    ring
  · show (0 : ℝ) = 1 / 4 * 0
    ring

/-- The velocity of a lattice circle. -/
theorem hasDerivAt_latticeCircle (i : ℕ) (t : ℝ) :
    HasDerivAt (latticeCircle i)
      ((1 / 4 : ℝ) • (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))) t := by
  have e : latticeCircle i = fun t => (1 / 4 : ℝ) • xyCircle (4 * (i : ℝ)) t :=
    funext (latticeCircle_eq_smul_xyCircle i)
  rw [e]
  exact (hasDerivAt_xyCircle (4 * (i : ℝ)) t).const_smul (1 / 4 : ℝ)

/-- Each lattice circle is a smooth curve. -/
theorem contDiff_latticeCircle (i : ℕ) : ContDiff ℝ ∞ (latticeCircle i) := by
  have e : latticeCircle i = fun t => (1 / 4 : ℝ) • xyCircle (4 * (i : ℝ)) t :=
    funext (latticeCircle_eq_smul_xyCircle i)
  rw [e]
  exact (contDiff_xyCircle _).const_smul (1 / 4 : ℝ)

/-- Each lattice circle has period `2π`. -/
theorem periodic_latticeCircle (i : ℕ) : Function.Periodic (latticeCircle i) (2 * Real.pi) := by
  intro t
  rw [latticeCircle_eq_smul_xyCircle, latticeCircle_eq_smul_xyCircle, periodic_xyCircle]

/-- The velocity of each lattice circle vanishes nowhere. -/
theorem deriv_latticeCircle_ne_zero (i : ℕ) (t : ℝ) : deriv (latticeCircle i) t ≠ 0 := by
  rw [(hasDerivAt_latticeCircle i t).deriv, ← (hasDerivAt_xyCircle (4 * (i : ℝ)) t).deriv]
  exact smul_ne_zero (by norm_num) (deriv_xyCircle_ne_zero _ t)

/-- The lattice circles are pairwise disjoint, and each is injective modulo its period. -/
theorem latticeCircle_injective {i j : ℕ} {s t : ℝ} (h : latticeCircle i s = latticeCircle j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [latticeCircle_eq_smul_xyCircle, latticeCircle_eq_smul_xyCircle] at h
  have h : xyCircle (4 * (i : ℝ)) s = xyCircle (4 * (j : ℝ)) t :=
    smul_right_injective _ (by norm_num : (1 / 4 : ℝ) ≠ 0) h
  have hij : i = j := by
    have h2 := abs_sub_le_two_of_xyCircle_eq h
    have h3 : |(i : ℝ) - (j : ℝ)| < 1 := by
      have e : 4 * (i : ℝ) - 4 * (j : ℝ) = 4 * ((i : ℝ) - (j : ℝ)) := by ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
      linarith
    have h4 : |((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)| < 1 := by simpa using h3
    have h5 : (i : ℤ) = (j : ℤ) := by
      rw [← Int.cast_sub, ← Int.cast_abs] at h4
      have h6 : |(i : ℤ) - (j : ℤ)| < 1 := by exact_mod_cast h4
      have h7 := abs_lt.mp h6
      omega
    exact_mod_cast h5
  subst hij
  exact ⟨rfl, xyCircle_injective h⟩

end Knot
