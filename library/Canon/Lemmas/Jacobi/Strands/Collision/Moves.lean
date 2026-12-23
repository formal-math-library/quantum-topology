/-
Cabling, translations and rotations of segments of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Merge
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Lemmas.Jacobi.Strands.Symmetry.Plane

/-!
# Moves of segments

Cabling of series composes the feet with the map of lines.  A segment of feet has the same
holonomy after a translation at each end, with one homothety, and after a rotation.

## Main results

* `Jacobi.Strands.cable_holonomy`
* `Jacobi.Strands.segment_congr_move`
* `Jacobi.Strands.segment_rotate`
-/

open Set

noncomputable section

namespace Jacobi.Strands

variable {n n' : ℕ}

/-- **Cabling composes the feet.** -/
theorem cable_holonomy (F : Fin n' → Fin n) (p v : Feet n) (a b : ℝ) :
    cable (fun x => some (F x)) (holonomy p v a b) = holonomy (p ∘ F) (v ∘ F) a b :=
  GradedCompletion.ext fun d => by
    rw [component_cable, component_holonomy, component_holonomy, strandPull_holonomyTerm_comp]

/-- A translation at each end and a common homothety keep the segment. -/
theorem segment_congr_move {P Q P' Q' : Feet n} {r : ℝ} (hr : 0 < r) (c c' : Fin 2 → ℝ)
    (hP : ∀ i j, P' i j = r * (P i j + c j)) (hQ : ∀ i j, Q' i j = r * (Q i j + c' j)) :
    segment P' Q' = segment P Q := by
  have h : IsAffineMove P (Q - P) P' (Q' - P') r 1 0 c (c' - c) :=
    { scale_pos := hr, rate_pos := one_pos
      feet := fun i j => by simp [hP]
      velocity := fun i j => by simp [hP, hQ]; ring }
  have e := h.holonomy_eq 0 1
  simp only [mul_zero, add_zero, mul_one, zero_add] at e
  exact e.symm

/-- Rotations keep the segments. -/
theorem segment_rotate (θ : ℝ) (P Q : Feet n) :
    segment (fun i => planeMap θ 1 (P i)) (fun i => planeMap θ 1 (Q i)) = segment P Q := by
  refine GradedCompletion.ext fun d => ?_
  rw [segment, segment, component_holonomy, component_holonomy,
    show ((fun i => planeMap θ 1 (Q i)) - fun i => planeMap θ 1 (P i)) =
      fun i => planeMap θ 1 ((Q - P) i) from funext fun i => funext fun j => by
        fin_cases j <;> simp [planeMap] <;> ring,
    holonomyTerm_planeMap (Or.inl rfl), one_pow, one_smul]

end Jacobi.Strands

end
