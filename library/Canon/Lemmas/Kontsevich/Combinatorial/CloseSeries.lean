/-
Closing lines to circles, one of which carries a series of its own.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.CloseStrand
import Canon.Lemmas.StatementNotions.Kontsevich.TangleClosure

/-!
# Closing lines with a series on one of them

When lines are closed to circles, a series on one line is closed to a circle of its own, which is
joined to the circle of that line by connected sum.

## Main results

* `StatementNotions.CombinatorialKontsevich.closeSeries_pull_beadOn_mul`
-/

namespace StatementNotions.CombinatorialKontsevich

open ChordDiagram FurtherTheory StrandChord
open StrandChord.CompletedChordAlgebra (pull)

variable {R : Type*} [CommRing R] {c : ℕ}

/-- **A series on the line of a circle becomes a connected sum** with its closure. -/
theorem closeSeries_pull_beadOn_mul (i : Fin c) (y : CompletedChordAlgebra R (Fin 1))
    (z : CompletedChordAlgebra R (Fin 0 ⊕ Fin c)) :
    closeSeries (pull R (beadOn (.inr i)) y * z) =
      Space.Completed.connectedSum i (closeStrand R y) (closeSeries z) := by
  funext d
  apply Subtype.ext
  show ChordAlgebra.closures R circleOf (fun i => [Sum.inr i])
    (ChordAlgebra.glue R _ _ (GradedCompletion.component _ d _)) = _
  rw [← CompletedChordAlgebra.component_glue, glue_turned_mul,
    ← CompletedChordAlgebra.pull_glue R (p := fun a => (a, 0)) (r := fun _ => true)
      (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ h => (Prod.mk.inj h).1)
      (fun _ _ h => ⟨h, rfl, rfl⟩) (fun _ k h => ⟨k, h, rfl⟩) y]
  refine closures_component_mul_pull_beadOn R (comp := circleOf) (o := fun i => [Sum.inr i])
    mem_singleton_iff (fun _ => List.nodup_singleton _) (.inr i) _ _ (closeSeries z)
    (fun d => ?_) d
  rw [CompletedChordAlgebra.component_glue]
  rfl

/-- Lines without chords close to circles without chords. -/
theorem closeSeries_one_apply_zero :
    (closeSeries (1 : CompletedChordAlgebra R (Fin 0 ⊕ Fin c)) 0 : Space R c) =
      Space.of R (OnCircles.mk (fun _ => []) isCode_empty) := by
  show ChordAlgebra.closures R circleOf (fun i => [Sum.inr i])
    (ChordAlgebra.glue R _ _ (GradedCompletion.component _ 0 1)) = _
  rw [GradedCompletion.component_one, if_pos rfl,
    ChordAlgebra.glue_one fun _ _ h => (Prod.mk.inj h).1, ← map_one (ChordAlgebra.of R _),
    ChordAlgebra.closures_of R fun s => (mem_singleton_iff s _).2 rfl]
  unfold Diagram.closuresClass Space.ofLines
  classical
  simp only [Diagram.chords_one, Finset.image_empty, linesWord_empty]
  exact Space.ofWords_of_isCode R isCode_empty

end StatementNotions.CombinatorialKontsevich
