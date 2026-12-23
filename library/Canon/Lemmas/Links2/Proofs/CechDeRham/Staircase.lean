import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Staircase
import Canon.Published2.CechDeRham

/-!
# Čech cochains of forms on the half-space

The cochains of the proofs are the Čech cochains of forms on the half-space with values in the
matrices of trace zero.  They have the official cocycles and the official homotopy operator.
-/

open Canon.EquivariantForm

namespace Published2.Links.CechDeRham

variable {X : Type*} {q m : ℕ}

/-- On the cochains of positive degree the average over the first index, of the proofs, is the
homotopy operator of the Čech complex. -/
theorem homotopy_eq (χ : X → Space → ℝ) (F : (Fin (m + 2) → X) → Form q) :
    homotopy χ F = Published2.CechDeRham.homotopy χ F :=
  rfl

/-- The cocycles of the proofs are the Čech cocycles of forms. -/
theorem isCocycle_iff (U : X → Set Space) (F : (Fin (m + 1) → X) → Form q) :
    IsCocycle U F ↔ Published2.CechDeRham.IsCocycle U F := by
  refine forall₃_congr fun s v _ => Eq.congr (Finset.sum_congr rfl fun j _ => ?_) rfl
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

end Published2.Links.CechDeRham
