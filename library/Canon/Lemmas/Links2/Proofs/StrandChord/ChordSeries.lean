import Canon.Lemmas.Links2.Proofs.GradedCompletion.Completions
import Canon.Lemmas.Links2.Proofs.StrandChord.ChordSum

/-!
# Series of chord diagrams on strands

The isomorphism between the algebras of chord diagrams on `m` strands of the proofs and of the
official library respects the number of chords. So the series of chord diagrams of the proofs
(`Canon.FiniteType.ChordSeries R m`) form the official completed algebra
`StrandChord.CompletedChordAlgebra R (Fin m)`.

## Main statements

* `Published2.Links.StrandWords.chordSumEquiv_mem_degreePart`: the parts of order `n` agree.
* `Published2.Links.StrandWords.chordSeriesEquiv`: the isomorphism of completed algebras, given term
  by term (`component_chordSeriesEquiv`).
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram
open Canon.FiniteType (Skeleton FramedChordSpace ChordSum ChordSeries chordGrading)

variable (R : Type*) [CommRing R] {m n : ℕ}

theorem range_ofFramed :
    LinearMap.range (ofFramed R m n) = ChordAlgebra.degreePart R (Fin m) n := by
  rw [LinearMap.range_eq_map, ← FramedChordSpace.span_range_ofDiagram, Submodule.map_span,
    ChordAlgebra.degreePart, ← Set.range_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨_, degree_ofOther D, (ofFramed_ofDiagram R D).symm⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨D', rfl⟩ := exists_ofOther_eq D hD
    exact ⟨D', ofFramed_ofDiagram R D'⟩

/-- The isomorphism respects the parts of order `n`. -/
theorem chordSumEquiv_mem_degreePart (n : ℕ) (x : ChordSum R m) :
    chordSumEquiv R m x ∈ ChordAlgebra.degreePart R (Fin m) n ↔ x ∈ chordGrading R m n := by
  rw [← range_ofFramed]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, (chordSumEquiv R m).injective ?_⟩
    exact (chordSumHom_lof R a).trans ha
  · rintro ⟨a, rfl⟩
    exact ⟨a, (chordSumHom_lof R a).symm⟩

/-- The algebra of series of chord diagrams on `m` strands of the proofs is the completed algebra of
chord diagrams on the strands `Fin m`. -/
def chordSeriesEquiv (R : Type*) [CommRing R] (m : ℕ) :
    ChordSeries R m ≃ₐ[R] CompletedChordAlgebra R (Fin m) :=
  Completion.equiv (chordSumEquiv R m) (chordSumEquiv_mem_degreePart R)

theorem component_chordSeriesEquiv (n : ℕ) (x : ChordSeries R m) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin m)) n (chordSeriesEquiv R m x) =
      ofFramed R m n (ChordSeries.component R m n x) := by
  refine (Completion.component_equiv n x).trans ?_
  obtain ⟨a, ha⟩ := Canon.GradedCompletion.component_mem n x
  have h : ChordSeries.component R m n x = a := by
    show DirectSum.component R ℕ _ n (Canon.GradedCompletion.component n x) = a
    rw [← ha]
    exact DirectSum.component.lof_self R n a
  rw [h, ← ha]
  exact chordSumHom_lof R a

end Published2.Links.StrandWords
