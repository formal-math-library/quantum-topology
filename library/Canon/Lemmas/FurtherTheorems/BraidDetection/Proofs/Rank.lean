/-
Every balanced tangle of rank one is isotopic to a braid.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.CanCollar
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.Surfaces
import Canon.Lemmas.FurtherTheorems.BraidDetection.Deformation
import Canon.Lemmas.FurtherTheorems.BraidDetection.NoReturn
import Canon.Lemmas.FurtherTheorems.BraidDetection.Reverse

/-!
# Tangles of rank one

The theorem of Grigsby and Ni for balanced tangles whose arcs need not run upwards: an arc that
returns to its end disc makes the rank even, and the other arcs may be directed upwards.

## Main results

* `FurtherTheorems.BraidDetection.exists_isBraid_isotopic`: a tangle of rank one is a braid.
-/

open Set Knot KhovanovB Diagram

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c : ℕ} {T : BalancedTangle n c}

/-- **A balanced tangle with sutured Khovanov homology of rank one is isotopic to a braid.** -/
theorem exists_isBraid_isotopic {A : AnnularPD} (hA : T.IsClosureDiagram A)
    (h : Module.finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1) :
    ∃ B : BalancedTangle n c, B.IsBraid ∧ T.Isotopic B := by
  obtain ⟨m, L, o, ⟨T', hrel, hcar⟩, hL⟩ := hA
  obtain ⟨S, hS, hST⟩ := exists_isUpwardOriented T'
    (height_ends_ne hcar hL (ZMod 2) (by rw [h]; exact Nat.not_even_one))
  have hP : S.HasMatchedEnds := fun z => by
    rw [hST]
    exact hasMatchedEnds_of_carrier_eq hcar z
  obtain ⟨B, hB, hSB⟩ := (FurtherTheory.GrigsbyNi.braidDetection_of_collared
    FurtherTheory.GrigsbyNi.canBeCollared_closed S hS hP).2 A
    ⟨m, L, o, ⟨S, BalancedTangle.IsotopicRelBoundary.refl S, by rw [hST, hcar]⟩, hL⟩ h
  exact ⟨B, hB, ((isotopic_of_isotopicRelBoundary hrel).trans _ _ _
    (isotopic_of_carrier_eq hST.symm)).trans _ _ _ (isotopic_of_isotopicRelBoundary hSB)⟩

end FurtherTheorems.BraidDetection

end
