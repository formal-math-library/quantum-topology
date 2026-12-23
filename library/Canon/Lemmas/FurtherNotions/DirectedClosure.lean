/-
Closing up chord diagrams along directed strands.
-/
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.TurnLine

/-!
# Closing up chord diagrams along directed strands

The strands of a chord diagram are directed upwards or downwards and joined to closed curves.  A
diagram that is drawn for strands directed upwards gets the sign `-1` for each end of a chord on a
strand that is directed downwards.  A chord has two ends, so the ends on the strands directed
upwards give the same sign.

## Main result

* `FurtherNotions.exists_directedClosure`: the closure along the directions of the strands, with these
  signs, is turning over the strands directed upwards and closing up downwards.
-/

namespace FurtherNotions

open StrandChord

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- **Closing up along the directions of the strands**: there is a linear map that sends every
chord diagram to its closure along the directions, with the sign `-1` for each end of a chord on a
strand directed downwards, and on every formal sum it is turning over the strands directed upwards
and closing up downwards. -/
theorem exists_directedClosure {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s, s ∈ o (comp s))
    (up : ι → Bool) (x : CompletedChordAlgebra R ι) (d : ℕ) :
    ∃ T : ChordAlgebra R ι →ₗ[R] ChordDiagram.Space R k,
      (∀ E : Diagram ι, T (ChordAlgebra.of R ι E) =
        (-1 : ℤ) ^ ((Raw.points E.chords).filter fun p => up p.1 = false).card •
          (E.glue (fun s => (s, 0)) up).closuresClass R comp o) ∧
      ChordAlgebra.closures R comp o (GradedCompletion.component (ChordAlgebra.degreePart R ι) d
          (CompletedChordAlgebra.glue R (fun s => (s, 0)) up x)) =
        T (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) := by
  refine ⟨ChordAlgebra.closures R comp o ∘ₗ ChordAlgebra.glue R (fun s => (s, 0)) up,
    fun E => ?_, ?_⟩
  · rw [LinearMap.comp_apply, ChordAlgebra.glue_of R fun _ _ h => (Prod.mk.inj h).1, map_zsmul,
      ChordAlgebra.closures_of R ho, ← E.glueSign_not]
    unfold Diagram.glueSign
    simp only [Bool.not_eq_true']
  · rw [CompletedChordAlgebra.component_glue, LinearMap.comp_apply]

end FurtherNotions
