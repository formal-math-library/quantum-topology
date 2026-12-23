import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CirclePairing
import Canon.Jacobi.CircleSymmetrization
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Checks.MixedSymmetrization
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel

/-!
# Gluing struts

The proofs glue `n` struts to the legs of a Jacobi diagram at a colour `x`, or at a circle `x` of
its skeleton. Officially Jacobi diagrams are glued to any open diagram, such as the open diagram
that consists of `n` struts.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace
open SkeinStructure.LoopExpansion (allCircles plainAt plainAt_of_ne plainAt_self)

namespace Published2.Links.SitePairing

variable {k : Type*} [Field k] [CharZero k] {S : Type}

/-- The open diagram that consists of `n` struts. -/
abbrev struts (k : Type*) [Field k] [CharZero k] (n : ℕ) : OpenSpace k :=
  (of k _ SmallDiagram.strut : OpenSpace k) ^ n

variable [DecidableEq S]

/-- The skeleton of circles on which `x` is replaced by a colour with link relations. -/
def linkedAt (x : S) : S → SiteKind :=
  Function.update (fun _ => SiteKind.circle) x SiteKind.circledAsterisk

/-- The colour `x` carries link relations. -/
theorem linkedAt_self (x : S) : linkedAt x x = SiteKind.circledAsterisk :=
  Function.update_self ..

/-- The parts of the skeleton other than `x` are circles. -/
theorem allCircles_eq_linkedAt (x t : S) (ht : t ≠ x) : allCircles S t = linkedAt x t :=
  (Function.update_of_ne ht ..).symm

/-- The two skeletons differ only by the link relations at `x`. -/
theorem linkedAt_eq (x t : S) : linkedAt x t = plainAt x t ∨
    (plainAt x t = SiteKind.asterisk ∧ linkedAt x t = SiteKind.circledAsterisk) := by
  by_cases ht : t = x
  · subst ht
    exact Or.inr ⟨plainAt_self t, linkedAt_self t⟩
  · exact Or.inl ((allCircles_eq_linkedAt x t ht).symm.trans (plainAt_of_ne ht).symm)

end Published2.Links.SitePairing
