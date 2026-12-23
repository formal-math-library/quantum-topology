/-
Figures that run straight through a collared box.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer

/-!
# Figures straight through boxes

A figure runs straight through a box, collared below and above, when no square of it meets the
collared box and its part there is the image of vertical lines of the cube over the points of a
boundary.

## Main definitions

* `LatticeConjectures.Skein.collaredCube`: the closed cube continued below and above.
* `LatticeConjectures.Skein.IsStraightThrough`: a figure runs straight through a collared box.
-/

open CategoryTheory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C]

/-- The closed cube continued by `η` below its bottom and above its top. -/
def collaredCube (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-η) (1 + η))

/-- The closed cube lies in its collared cubes. -/
theorem Icc_subset_collaredCube {η : ℝ} (h : 0 ≤ η) :
    Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ collaredCube η := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := mem_Icc_space_iff.1 hp
  exact ⟨h1, h2, by linarith [h3.1], by linarith [h3.2]⟩

/-- The figure `F` runs straight through the box `σ`, collared by `η`, over the points of `A`:
no square of it meets the collared box, and there it consists of the images of the vertical lines
over the points of `A`. -/
structure IsStraightThrough (σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Boundary C) (η : ℝ)
    (F : Figure C) : Prop where
  square : ∀ w ∈ F.2, ∀ q, w.1 q ∉ σ '' collaredCube η
  line : {z ∈ F.1 | z.1 ∈ σ '' collaredCube η} =
    (fun z => (σ z.1, fderiv ℝ σ z.1 z.2.1, fderiv ℝ σ z.1 z.2.2.1, z.2.2.2)) ''
      {z ∈ A.column | z.1 ∈ collaredCube η}

end LatticeConjectures.Skein
