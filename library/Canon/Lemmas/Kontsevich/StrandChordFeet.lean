import Canon.Kontsevich.StringLink
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TangleIso

/-!
# The chord between two strands in the coding of the Kontsevich integral

The Kontsevich integral of a tangle lists the feet of its chord diagrams along the strands. The
diagram with one chord whose first foot lies on the strand `0` and whose second foot lies on the
strand `1` is the chord between these strands.
-/

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi

/-- The class of the chord diagram with one chord, from the strand `0` to the strand `1`, listed
by its feet, is the class of the chord between the two strands. -/
theorem ofFeet_chord :
    ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) =
      TangleSpace.of ℂ (fun _ : Fin 2 => SiteKind.interval)
        (SmallDiagram.strandChord (0 : Fin 2) 1) := by
  have hW : IsFeetCode (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) := by
    refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases i' <;> simp at h ⊢
    · rcases f with ⟨j, b⟩
      fin_cases j
      cases b
      · exact ⟨(0 : Fin 2), by simp⟩
      · exact ⟨(1 : Fin 2), by simp⟩
  unfold ofFeet
  rw [dif_pos hW]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := SmallDiagram.strandChord (0 : Fin 2) 1) (E := feetDiagram _ hW)
    (Equiv.equivOfIsEmpty Empty (Fin 0))
    (finTwoEquiv.trans (Equiv.uniqueProd Bool (Fin 1)).symm) (fun x => ?_) (fun s => ?_))
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · fin_cases s <;> rfl

end stringLinkIntegral

end Kontsevich
