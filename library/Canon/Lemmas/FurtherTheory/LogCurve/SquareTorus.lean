/-
Cycles, periods and Bergman kernels of the square torus.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.Lemmas.FurtherTheory.LogCurve.TorusLoops

/-!
# The square torus with a horizontal and a vertical cycle

On `ℂ / (ℤ + iℤ)` the loops with velocities `1` and `i` are a symplectic basis, and `dz` is the
normalised form.  A Bergman kernel `(℘(z - w) + k) dz dw` is normalised for one constant `k` only.

## Main results

* `FurtherTheory.SquareTorus.isMarking`: the two loops are a symplectic basis.
* `FurtherTheory.SquareTorus.isPeriodData`: the periods of `dz` are `1` and `i`.
* `FurtherTheory.SquareTorus.isNormalised_iff`: the constant of the normalised kernel.
-/

noncomputable section

open Set TopologicalRecursion
open scoped Manifold

namespace FurtherTheory.SquareTorus

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus

attribute [local instance] riemannSurface

/-- The velocity of a straight loop. -/
theorem velocity_loop (c v : ℂ) (t : ℝ) : velocity (loop c v) t = v :=
  deriv_extChartAt_loop c v t

/-- The horizontal loop at height `y` and the vertical one at abscissa `x` are a symplectic
basis. -/
theorem isMarking (y x : ℝ) : IsMarking (cycleA y) (cycleB x) where
  contMDiff _ := ⟨contMDiff_loop _ _, contMDiff_loop _ _⟩
  periodic _ := ⟨loop_periodic (Or.inl rfl), loop_periodic (Or.inr rfl)⟩
  injOn _ := ⟨loop_injOn (Or.inl rfl), loop_injOn (Or.inr rfl)⟩
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  meet := existsUnique_mem_range y x
  crossing i s t _ := by
    show 0 < (starRingEnd ℂ (velocity (loop _ 1) s) * velocity (loop _ Complex.I) t).im
    rw [velocity_loop, velocity_loop]
    simp
  genus := exists_basis

/-- The form `dz` has the periods `1` and `i`. -/
theorem isPeriodData (y x : ℝ) :
    IsPeriodData (cycleA y) (cycleB x) (fun _ _ => 1) !![Complex.I] where
  isMarking := isMarking y x
  holomorphic _ := analyticAt_const_form 1
  periodA j k := by
    show ∫ t in (0 : ℝ)..1, 1 * velocity (loop _ 1) t = _
    simp [velocity_loop, Subsingleton.elim j k]
  periodB j k := by
    show ∫ t in (0 : ℝ)..1, 1 * velocity (loop _ Complex.I) t = _
    fin_cases j
    fin_cases k
    simp [velocity_loop]

/-- The Bergman kernel `(℘(z - w) + k) dz dw` is normalised for one constant `k` only. -/
theorem isNormalised_iff (y x : ℝ) (k : ℂ) :
    IsNormalised (isMarking y x) (fun p q => bergman p q + k) ↔ k = -constantC := by
  refine ⟨fun h => ?_, ?_⟩
  · have hp : proj ((y + 1 / 2 : ℝ) * Complex.I) ∉ range (cycleA y 0) := fun ⟨s, hs⟩ => by
      obtain ⟨a, b, he⟩ := exists_int_of_proj_eq
        (show proj (y * Complex.I + s * 1) = proj ((y + 1 / 2 : ℝ) * Complex.I) from hs)
      have h1 := congrArg Complex.im he
      simp at h1
      have h2 : ((2 * b : ℤ) : ℝ) = 1 := by push_cast; linarith
      have h3 : 2 * b = 1 := by exact_mod_cast h2
      omega
    have h1 := h.integralAlong_eq_zero 0 _ hp
    rw [integralAlong_bergman hp] at h1
    exact eq_neg_of_add_eq_zero_right h1
  · rintro rfl
    exact ⟨fun p q => by rw [bergman_symm], fun p q hpq => analyticAt_bergman_add _ hpq,
      bergman_add_diagonal _, fun i p hp => by rw [integralAlong_bergman hp, add_neg_cancel]⟩

end FurtherTheory.SquareTorus

end
