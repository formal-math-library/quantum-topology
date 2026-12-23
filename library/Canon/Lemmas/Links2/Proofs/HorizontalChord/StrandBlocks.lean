import Canon.Lemmas.Links2.AssociatorBraid.Series
import Canon.Lemmas.Links2.Proofs.HorizontalChord.MapsOut
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations

/-!
# Chords, half-twists and associators between blocks of strands

The proofs on the universal invariant of braids use, for disjoint blocks of strands, the sum of the
chords between two blocks, the half-twists of two blocks and the value of a series in two variables
on three blocks. They are series in the proofs' own algebra of horizontal chord diagrams. Along the
isomorphism `Published2.Links.HorizontalChord.seriesEquiv` with the official algebra of series they
are the images of the chord between two strands, of the powers of the official R-matrix and of the
official value of the series on three strands, when these strands are replaced by the blocks.

## Main statements

* `Published2.Links.HorizontalChord.seriesEquiv_pairChord`: the chords between two blocks.
* `Published2.Links.HorizontalChord.seriesEquiv_halfBraid`: the half-twists of two blocks.
* `Published2.Links.HorizontalChord.seriesEquiv_assoc`: a series on three blocks.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open _root_.ChordDiagram Published2.Links.ChordDiagram
open Canon.HorizontalChordAlgebra (chordSeries)
open Canon.FiniteType.StrandBlocks (assoc blockMap halfBraid pairChord)

variable (R : Type*) [CommRing R] {m : ℕ} {A B C : Finset (Fin m)}

/-- **The chords between two blocks.** The sum of the chords between two blocks in the sense of the
proofs is the official image of the chord between two strands, when the first strand is replaced by
the strands of `A` and the second one by the strands of `B`. -/
theorem seriesEquiv_pairChord {f : Fin m → Option (Fin 2)} (hA : ∀ a, f a = some 0 ↔ a ∈ A)
    (hB : ∀ b, f b = some 1 ↔ b ∈ B) :
    seriesEquiv R m (pairChord A B) = HorizontalStrandMap.strandMapSeries R f
      (GradedCompletion.ofHomogeneous (HorizontalAlgebra.gradedPart R 2) 1
        ⟨HorizontalAlgebra.chord R 0 1 (by decide),
          HorizontalAlgebra.chord_mem_gradedPart_one _ _ _⟩) := by
  refine GradedCompletion.ext fun d => ?_
  rw [seriesEquiv, Completion.component_equiv, HorizontalStrandMap.strandMapSeries,
    GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous, pairChord]
  simp only [map_sum, chordSeries, Canon.GradedCompletion.component_of]
  split_ifs with hd
  · rw [AssociatorBraid.strandMap_chord_eq _ hA hB, AssociatorBraid.coe_chordSum]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := by
      rintro rfl
      exact absurd (((hA a).2 ha).symm.trans ((hB a).2 hb)) (by simp)
    rw [AssociatorBraid.coe_pairChord hab, horizontalEquiv_chord R hab]
  · simp

/-- **The half-twists of two blocks.** The half-twist of exponent `c` of the proofs is the power of
exponent `c` of the official R-matrix of the two blocks; so it is this R-matrix for `c = 1` and its
inverse for `c = -1`. -/
theorem seriesEquiv_halfBraid [Algebra ℚ R] {f : Fin m → Option (Fin 2)}
    (hA : ∀ a, f a = some 0 ↔ a ∈ A) (hB : ∀ b, f b = some 1 ↔ b ∈ B) (c : ℤ) :
    seriesEquiv R m (halfBraid A B c) = (StrandBlocks.blockBraiding R f ^ c).val := by
  have h1 : seriesEquiv R m (halfBraid A B 1) = (StrandBlocks.blockBraiding R f).val := by
    refine (Completion.equiv_exp _ _).trans (Eq.trans (congrArg GradedCompletion.exp ?_)
      (GradedCompletion.map_exp _ _ _).symm)
    refine (map_smul (seriesEquiv R m) _ _).trans ?_
    rw [Int.cast_one, one_smul, seriesEquiv_pairChord R hA hB, one_div, StrandBlocks.halfChord,
      map_smul]
    rfl
  have h2 : seriesEquiv R m (halfBraid A B (-1)) = (StrandBlocks.blockBraiding R f)⁻¹.val := by
    refine Units.eq_inv_of_mul_eq_one_right ?_
    rw [← h1, ← map_mul, Canon.FiniteType.StrandBlocks.halfBraid_neg_mul, map_one]
  induction c with
  | zero => rw [Canon.FiniteType.StrandBlocks.halfBraid_zero, map_one, zpow_zero, Units.val_one]
  | succ c ih =>
    rw [← Canon.FiniteType.StrandBlocks.halfBraid_mul, map_mul, ih, h1, zpow_add_one, Units.val_mul]
  | pred c ih =>
    rw [sub_eq_add_neg, ← Canon.FiniteType.StrandBlocks.halfBraid_mul, map_mul, ih, h2,
      ← sub_eq_add_neg, zpow_sub_one, Units.val_mul]

/-- The algebra of series in noncommuting variables of the proofs is the official one. -/
def freeSeriesEquiv (X : Type*) :
    Canon.FreeSeries R X ≃ₐ[R] GradedCompletion (FreeAlgebra.gradedPart R X) :=
  Completion.equiv AlgEquiv.refl fun _ _ => Iff.rfl

/-- The isomorphism of the algebras of series keeps the terms of a series. -/
theorem component_freeSeriesEquiv {X : Type*} (d : ℕ) (Φ : Canon.FreeSeries R X) :
    GradedCompletion.component (FreeAlgebra.gradedPart R X) d (freeSeriesEquiv R X Φ) =
      Canon.GradedCompletion.component d Φ :=
  rfl

/-- **A series on three blocks.** For a series in two noncommuting variables, its value on three
blocks of strands in the sense of the proofs is the official associator of the three blocks. -/
theorem seriesEquiv_assoc {f : Fin m → Option (Fin 3)} (hA : ∀ a, f a = some 0 ↔ a ∈ A)
    (hB : ∀ b, f b = some 1 ↔ b ∈ B) (hC : ∀ c, f c = some 2 ↔ c ∈ C)
    (Φ : Canon.FreeSeries R (Fin 2)) :
    seriesEquiv R m (assoc A B C Φ) =
      StrandBlocks.blockAssociator (freeSeriesEquiv R (Fin 2) Φ) f := by
  have hf : f = blockMap A B C := funext fun a => by
    rcases h : f a with _ | i
    · simp [blockMap, ← hA, ← hB, ← hC, h]
    · fin_cases i <;> simp [blockMap, ← hA, ← hB, ← hC, h]
  have key : (horizontalEquiv R 3).toAlgHom.comp
      (FreeAlgebra.lift R ![Canon.chord 0 1, Canon.chord 1 2]) =
        FreeAlgebra.lift R ![HorizontalAlgebra.chord R (0 : Fin 3) 1 (by decide),
          HorizontalAlgebra.chord R 1 2 (by decide)] := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [horizontalEquiv_chord]
  rw [assoc, seriesEquiv_strandMapSeries, StrandBlocks.blockAssociator, hf]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [seriesEquiv, Completion.component_equiv, Canon.FiniteType.component_onThreeStrands,
    GradedCompletion.component_map, component_freeSeriesEquiv, ← key]
  rfl

end Published2.Links.HorizontalChord
