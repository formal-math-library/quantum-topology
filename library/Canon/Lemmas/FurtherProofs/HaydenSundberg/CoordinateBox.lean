/-
Boxes in space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Boxes in space

## Main definitions

* `FurtherProofs.HaydenSundberg.coordinateBox`: the points with coordinates between given bounds.
-/

open Set

namespace FurtherProofs.HaydenSundberg

/-- The box of the points whose coordinates lie between given bounds. -/
def coordinateBox (l r : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k, x k ∈ Icc (l k) (r k)}

/-- A box is compact and convex. -/
theorem isCompact_convex_coordinateBox (l r : Fin 3 → ℝ) :
    IsCompact (coordinateBox l r) ∧ Convex ℝ (coordinateBox l r) := by
  have h : coordinateBox l r = EuclideanSpace.equiv (Fin 3) ℝ ⁻¹' Icc l r := by
    ext x
    exact forall_and
  rw [h]
  exact ⟨(EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.2 isCompact_Icc,
    (convex_Icc l r).linear_preimage (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap⟩

end FurtherProofs.HaydenSundberg
