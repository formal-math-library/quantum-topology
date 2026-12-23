/-
The antifield of a scalar on a point, for the theory given by brackets.
-/
import Canon.FieldTheory.BV.Observables
import Canon.Lemmas.FieldTheory.BV.PointTheory

/-!
# The equation of motion on a point

For a scalar `φ` with the action `q φ² / 2` on a point the differential of the antifield is the
equation of motion `q φ`.
-/

namespace FurtherNotions.ClassicalObservables

open BVTheory PointModel Finset

/-- The differential of the antifield is the equation of motion. -/
theorem ceDifferential_antifield (q : ℝ) (w : Kernel (bundle ![0, 1]) 1) :
    (oneScalar q).ceDifferential (coord (deg := ![0, 1]) 1) 1 w = q * w (origin 1) fun _ => 0 := by
  refine (if_pos (isSmoothKernel_point w)).trans ?_
  rw [Finset.sum_eq_single ⟨(1, 0), by simp⟩]
  · have he : shuffles 1 0 = {1} := by decide
    simp only [he, Finset.sum_singleton]
    refine (coord_one _ _).trans ?_
    simp [applyFirst, oneScalar, linearTheory, linearBracket, reindex, koszulSign, castKernel,
      parity, FieldBundle.wordDegree]
    have hα (i) : Fin.append (fun _ : Fin 1 => (0 : Fin 2))
        ((fun _ : Fin (1 + 0) => 1) ∘ Fin.natAdd 1) i = 0 := by fin_cases i; rfl
    exact Or.inl ((congrArg₂ (· * ·) (congrArg (fun a => (-1 : ℝ) ^ (![0, 1] : Fin 2 → ℤ) a) (hα 0))
      (congrArg₂ w (Subsingleton.elim _ (origin 1)) (funext hα))).trans (by simp))
  · intro p _ hp
    have h : p.1.1 + p.1.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    have h2 : 1 + p.1.2 ≠ 1 := fun h2 =>
      hp (Subtype.ext (Prod.ext (show p.1.1 = 1 by omega) (show p.1.2 = 0 by omega)))
    exact Finset.sum_eq_zero fun π _ => by rw [coord_eq_zero _ h2]; rfl
  · simp

end FurtherNotions.ClassicalObservables
