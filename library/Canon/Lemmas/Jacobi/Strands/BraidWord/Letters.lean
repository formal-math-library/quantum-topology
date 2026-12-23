/-
The holonomy of the polygon of feet of a braid word.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Pull
import Canon.Lemmas.Jacobi.Strands.Collision.Merge
import Canon.Lemmas.Jacobi.Strands.Segment
import Canon.Braid.Perm

/-!
# Half turns of neighbouring lines

The feet of `n` lines at rest are `0, 1, …, n - 1` on the first axis.  The half turn of the lines
at the places `i` and `i + 1`, anticlockwise for a positive letter, is the polygon through the feet
where the two are one above the other in the second axis.  The holonomy of a word is the product
along its letters, the lines named by their places at the start.

## Main definitions

* `Jacobi.Strands.cable`: cabling of series.
* `Jacobi.Strands.lineFeet`, `Jacobi.Strands.gatheredFeet`: the feet at rest, and with all lines
  but the last gathered at the origin.
* `Jacobi.Strands.halfTurn`, `Jacobi.Strands.halfTurnWord`: the holonomy of a letter and of a word.

## Main results

* `Jacobi.Strands.cable_segment`: merged lines and renamed lines.

This file contains lemmas and auxiliary definitions only.
-/

open Braid

noncomputable section

namespace Jacobi.Strands

variable {n n' : ℕ}

/-- Cabling of series along a map of strands. -/
def cable (f : Fin n' → Option (Fin n)) : StrandSeries n →ₐ[ℝ] StrandSeries n' :=
  GradedCompletion.map (strandPull ℝ f) (StrandResolution.strandPull_mem_degreePart f)

/-- The terms of a cabled series. -/
theorem component_cable (f : Fin n' → Option (Fin n)) (x : StrandSeries n) (d : ℕ) :
    GradedCompletion.component _ d (cable f x) =
      strandPull ℝ f (GradedCompletion.component _ d x) :=
  GradedCompletion.component_map _ _ d x

/-- **The segment of merged or renamed lines is the cabled segment.** -/
theorem cable_segment (F : Fin n' → Fin n) (P Q : Feet n) :
    cable (fun x => some (F x)) (segment P Q) = segment (P ∘ F) (Q ∘ F) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_cable, segment, component_holonomy, strandPull_holonomyTerm_comp, segment,
    component_holonomy]
  rfl

/-- The feet at rest. -/
def lineFeet (n : ℕ) : Feet n := fun c => ![c.val, 0]

/-- The feet with all lines but the last gathered at the origin. -/
def gatheredFeet (n : ℕ) : Feet n := fun c => if c.val + 1 = n then ![c.val, 0] else 0

/-- The feet in the middle of a half turn, anticlockwise for a positive letter. -/
def turnFeet (n : ℕ) (a : Fin (n - 1) × Bool) : Feet n := fun c =>
  if c.val = a.1.val then ![a.1.val + 2⁻¹, cond a.2 (-2⁻¹) 2⁻¹]
  else if c.val = a.1.val + 1 then ![a.1.val + 2⁻¹, cond a.2 2⁻¹ (-2⁻¹)]
  else lineFeet n c

/-- The holonomy of the half turn of a letter. -/
def halfTurn (n : ℕ) (a : Fin (n - 1) × Bool) : StrandSeries n :=
  segment (lineFeet n) (turnFeet n a) *
    segment (turnFeet n a) (lineFeet n ∘ BraidGroup.adjSwap n a.1)

/-- The holonomy of a word, the lines named by their places at the start. -/
def halfTurnWord (n : ℕ) : List (Fin (n - 1) × Bool) → StrandSeries n
  | [] => 1
  | a :: w => halfTurn n a * cable (fun x => some (BraidGroup.adjSwap n a.1 x)) (halfTurnWord n w)

end Jacobi.Strands

end
