import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.SideWords

/-!
# Markings read in the sides

A marking of the fundamental group reads the loops off `g` circles in the sides, every side coming
from such a loop, and the circles as the first generators.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsSideMarking`: such a marking.
-/

open Set Topology FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {x₀ : X}

/-- The marking `E` reads the loops off the circles `C` in the sides, every side as such a loop,
and the circles as the first generators. -/
structure IsSideMarking (E : FundamentalGroup X x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (C : Fin g → C(Circle, X)) : Prop where
  /-- The circles are embedded. -/
  injective : ∀ i, Function.Injective (C i)
  /-- The loops off the circles. -/
  off_mem : ∀ l : Path x₀ x₀, (∀ t, l t ∉ ⋃ i, range (C i)) →
    E (fromPath (Path.Homotopic.Quotient.mk l)) ∈ (sideHom g).range
  /-- The sides. -/
  exists_side : ∀ k, ∃ l : Path x₀ x₀, (∀ t, l t ∉ ⋃ i, range (C i)) ∧
    E (fromPath (Path.Homotopic.Quotient.mk l)) = sideWord k
  /-- The circles. -/
  representsLoop : ∀ i, RepresentsLoop (E.symm (genA i)) (C i)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
