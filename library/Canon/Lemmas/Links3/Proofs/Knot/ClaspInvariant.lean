import Canon.Lemmas.Links3.Proofs.Knot.ClaspTangle
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.UniversalInvariant
import Canon.Other.Proofs.QuantumInvariant.Hennings.FullTwist

/-!
# The clasp as a bottom tangle with two components

`Canon.claspBottomTangle` is the clasp of two arches with the data that make it a bottom tangle. It
is isotopic to the official diagram `BottomTangleDiagram.cPlus`, from which it differs in the order
of the two maxima, and it has the same universal invariant.

## Main results

* `Published3.Links.ClaspInvariant.claspBottomTangle_equivalent_cPlus`
* `Published3.Links.ClaspInvariant.universalInvariant_claspBottomTangle`
-/

open scoped TensorProduct
open Diagram Diagram.Sliced

namespace Published3.Links.ClaspInvariant

/-- **The clasps agree**: the diagrams of the two bottom tangles are isotopic. -/
theorem claspBottomTangle_equivalent_cPlus :
    Canon.claspBottomTangle.diagram.Equivalent isBottomTangle_cPlus.toDiagram.diagram :=
  clasp_equivalent_cPlus

/-- The rows of a picture of the clasp whose left maximum lies below the right one. -/
def claspWord : List (List Elementary) :=
  [[.max], [.max, .id, .id], [.id, .crossPos, .id], [.id, .crossPos, .id]]

/-- The picture shows a bottom tangle with two components. -/
theorem isBottomTangle_claspWord : IsBottomTangle claspWord 2 := by
  decide +kernel

/-- The picture is the diagram `Canon.claspBottomTangle`. -/
theorem draws_claspWord : Draws claspWord Canon.claspBottomTangle.diagram :=
  (draws_iff_toDiagram_eq isBottomTangle_claspWord).2 (Canon.SlicedTangle.ext rfl)

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The universal invariant of `Canon.claspBottomTangle` is that of the official clasp. -/
theorem universalInvariant_claspBottomTangle (hv : Canon.IsRibbonElement R v) :
    Canon.universalInvariant hv Canon.claspBottomTangle =
      Hopf.universalInvariant k R v BottomTangleDiagram.cPlus.slicedWord 2 := by
  have key : ∀ s₁ s₂ : List (ℕ × Bead),
      s₁ = [(0, .inl ((2, 1), false, false, true)), (0, .inl ((3, 1), true, false, true)),
        (1, .inl ((3, 1), false, false, false)), (1, .inl ((2, 1), true, false, false))] →
      s₂ = [(0, .inl ((1, 1), false, false, true)), (0, .inl ((2, 1), true, false, true)),
        (1, .inl ((2, 1), false, false, false)), (1, .inl ((1, 1), true, false, false))] →
      ∀ g g' : H,
        PiTensorProduct.lift (Hopf.beadMul k (HopfAlgebra.antipode k) 2 s₁.length s₁)
            (List.ofFn (Hopf.slotElement k R (Ring.inverse R) g g' s₁.length s₁)).prod =
          PiTensorProduct.lift (Hopf.beadMul k (HopfAlgebra.antipode k) 2 s₂.length s₂)
            (List.ofFn (Hopf.slotElement k R (Ring.inverse R) g g' s₂.length s₂)).prod := by
    rintro _ _ rfl rfl g g'
    refine congrArg₂ (fun f x => PiTensorProduct.lift f x) ?_
      (congrArg (fun l => (List.ofFn l).prod) (funext fun p => ?_))
    · refine congrArg (MultilinearMap.compLinearMap _) (funext fun p => ?_)
      fin_cases p <;> rfl
    · fin_cases p <;> rfl
  rw [UniversalInvariant.universalInvariant_eq_of_draws hv draws_claspWord,
    Hopf.universalInvariant, Hopf.universalInvariant, if_pos isBottomTangle_claspWord,
    if_pos isBottomTangle_cPlus]
  exact key _ _ (by decide +kernel) (by decide +kernel) _ _

end Published3.Links.ClaspInvariant
