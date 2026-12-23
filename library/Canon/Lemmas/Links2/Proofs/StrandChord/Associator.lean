import Canon.Lemmas.Links2.Proofs.StrandChord.StrandMaps
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.InverseHexagon
import Canon.StrandChord.Associator
import Canon.StrandChord.Symmetric

/-!
# Associators

The series of chord diagrams on strands of the proofs are the elements of the official completed
algebra of chord diagrams. Under this isomorphism the exponential of half a chord, symmetric series
on two strands and associators are the official ones.

## Main statements

* `Published2.Links.StrandWords.chordSeriesEquiv_singleChord`,
  `Published2.Links.StrandWords.chordSeriesEquiv_expHalfChord`: a chord, and the exponential of half
  a chord.
* `Published2.Links.StrandWords.isSymmetric_iff`: symmetric series on two strands.
* `Published2.Links.StrandWords.isAssociator_iff`: associators.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram
open Canon.FiniteType (Skeleton ChordSeries ChordWord)

variable {m : ℕ}

/-- The diagram of the proofs with one chord between two strands is the official one. -/
theorem ofOther_singleChord (i j : Fin m) :
    ofOther (.mk (ChordWord.singleChord i j)) = Diagram.chord i j := by
  let L : Fin m → List (ℕ × Fin 1) := fun s =>
    (if s = i then [(0, 0)] else []) ++ if s = j then [(1, 0)] else []
  have hL : Increasing L := fun s => by
    simp only [L]
    split_ifs <;> simp
  have hw : ∀ s, (L s).map Prod.snd = (ChordWord.singleChord i j).word (.inr s) := fun s => by
    simp only [L, ChordWord.singleChord, Sum.elim_inr]
    split_ifs <;> rfl
  have hJ : joined (marks L) = {s((i, 0), (j, 1))} := by
    have h : ∀ {x : Fin m × ℕ} {a : Fin 1}, (x, a) ∈ marks L ↔ x = (i, 0) ∨ x = (j, 1) :=
      fun {x a} => by
        obtain rfl := Subsingleton.elim a 0
        rw [mem_marks, Prod.ext_iff, Prod.ext_iff]
        simp only [L]
        split_ifs <;> simp_all
    ext c
    induction c using Sym2.ind with
    | _ x y =>
      rw [mk_mem_joined, Finset.mem_singleton, Sym2.eq_iff]
      simp only [h]
      constructor
      · rintro ⟨hxy, -, rfl | rfl, rfl | rfl⟩ <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [ofOther_mk, ← funext hw, ← ofRaw_joined_marks hL fun a => ?_, hJ]
  · rfl
  · simp only [hw]
    exact (count_strandWord (ChordWord.singleChord i j) a).le

/-- The series of the proofs with one chord between two strands is the official one. -/
theorem chordSeriesEquiv_singleChord {R : Type*} [CommRing R] (i j : Fin m) :
    chordSeriesEquiv R m (ChordSeries.singleChord i j) =
      CompletedChordAlgebra.ofDiagram R (Diagram.chord i j) :=
  chordSeriesEquiv_eq fun n => by
    rw [CompletedChordAlgebra.ofDiagram, GradedCompletion.component_ofHomogeneous]
    split_ifs with h
    · obtain rfl := h.trans (degree_chord i j)
      rw [ChordSeries.component_singleChord, ofFramed_ofDiagram, ofOther_singleChord]
    · rw [ChordSeries.component_singleChord_of_ne i j fun e => h (e.trans (degree_chord i j).symm),
        map_zero]

section Exp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The exponential of half a chord between two strands, of the proofs, is the official element
`R_ij`.** -/
theorem chordSeriesEquiv_expHalfChord (i j : Fin m) :
    chordSeriesEquiv R m (ChordSeries.expHalfChord i j) =
      (CompletedChordAlgebra.rMatrix R i j : CompletedChordAlgebra R (Fin m)) := by
  refine (Completion.equiv_exp _ _).trans (congrArg GradedCompletion.exp ?_)
  refine (map_smul (chordSeriesEquiv R m) _ _).trans ?_
  rw [chordSeriesEquiv_singleChord, one_div]
  rfl

/-- The exponential of minus half a chord is the inverse of the official element `R_ij`. -/
theorem chordSeriesEquiv_expNegHalfChord (i j : Fin m) :
    chordSeriesEquiv R m (ChordSeries.expNegHalfChord i j) =
      (↑(CompletedChordAlgebra.rMatrix R i j)⁻¹ : CompletedChordAlgebra R (Fin m)) := by
  refine (Completion.equiv_exp _ _).trans (congrArg GradedCompletion.exp ?_)
  refine (map_smul (chordSeriesEquiv R m) _ _).trans ?_
  rw [chordSeriesEquiv_singleChord, map_neg, neg_smul, one_div]
  rfl

end Exp

variable {R : Type*} [CommRing R]

/-- Moving the strands of the proofs apart to make room for a strand without chords at the place `i`
is the official insertion of such a strand. -/
theorem chordSeriesEquiv_addStrand (i : Fin (m + 1)) {e : Fin m ↪ Fin (m + 1)}
    (he : ∀ s, e s = i.succAbove s) (x : ChordSeries R m) :
    chordSeriesEquiv R (m + 1) (ChordSeries.extendStrands e x) =
      CompletedChordAlgebra.addStrand R i (chordSeriesEquiv R m x) := by
  refine chordSeriesEquiv_extendStrands e (fun s => ?_) (fun j s h => ?_) x
  · rw [he, Fin.insertNth_apply_succAbove]
  · induction j using Fin.succAboveCases i with
    | x => simp at h
    | p j =>
      rw [Fin.insertNth_apply_succAbove] at h
      rw [he, Option.some_injective _ h]

/-- The series `D ⊗ id` of the proofs, whose last strand has no chords, is the official one. -/
theorem chordSeriesEquiv_tensorId (x : ChordSeries R m) :
    chordSeriesEquiv R (m + 1) (ChordSeries.tensorId x) =
      CompletedChordAlgebra.addStrand R (Fin.last m) (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_addStrand _ (fun s => (Fin.succAbove_last_apply s).symm) x

/-- The series `id ⊗ D` of the proofs, whose first strand has no chords, is the official one. -/
theorem chordSeriesEquiv_idTensor (x : ChordSeries R m) :
    chordSeriesEquiv R (m + 1) (ChordSeries.idTensor x) =
      CompletedChordAlgebra.addStrand R 0 (chordSeriesEquiv R m x) :=
  chordSeriesEquiv_addStrand _ (fun s => (Fin.succAbove_zero_apply s).symm) x

/-- **A series of chord diagrams on two strands is symmetric in the sense of the proofs exactly when
it is officially symmetric.** -/
theorem isSymmetric_iff (F : ChordSeries R 2) :
    ChordSeries.IsSymmetric F ↔ (chordSeriesEquiv R 2 F).IsSymmetric := by
  rw [CompletedChordAlgebra.IsSymmetric, ← chordSeriesEquiv_permuteStrands,
    (chordSeriesEquiv R 2).injective.eq_iff]
  rfl

/-- The pentagon relation of the proofs is the official one. -/
theorem satisfiesPentagon_iff (Φ : ChordSeries R 3) :
    ChordSeries.SatisfiesPentagon Φ ↔
      CompletedChordAlgebra.addStrand R 0 (chordSeriesEquiv R 3 Φ) *
          CompletedChordAlgebra.double R 1 (chordSeriesEquiv R 3 Φ) *
          CompletedChordAlgebra.addStrand R 3 (chordSeriesEquiv R 3 Φ) =
        CompletedChordAlgebra.double R 2 (chordSeriesEquiv R 3 Φ) *
          CompletedChordAlgebra.double R 0 (chordSeriesEquiv R 3 Φ) := by
  rw [ChordSeries.SatisfiesPentagon, ← (chordSeriesEquiv R 4).injective.eq_iff,
    ChordSeries.pentagonLeft, ChordSeries.pentagonRight]
  simp only [map_mul, chordSeriesEquiv_idTensor, chordSeriesEquiv_tensorId,
    chordSeriesEquiv_doubleStrand]
  rfl

/-- The hexagon relation of the proofs is the official one. -/
theorem satisfiesHexagon_iff [Algebra ℚ R] (Φ : ChordSeries R 3) :
    ChordSeries.SatisfiesHexagon Φ ↔
      CompletedChordAlgebra.permute R (finRotate 3) (chordSeriesEquiv R 3 Φ) *
          CompletedChordAlgebra.double R 1 (CompletedChordAlgebra.rMatrix R (0 : Fin 2) 1).val *
          chordSeriesEquiv R 3 Φ =
        (CompletedChordAlgebra.rMatrix R (0 : Fin 3) 2).val *
          CompletedChordAlgebra.permute R (Equiv.swap 0 1) (chordSeriesEquiv R 3 Φ) *
          (CompletedChordAlgebra.rMatrix R (0 : Fin 3) 1).val := by
  rw [ChordSeries.SatisfiesHexagon, ← (chordSeriesEquiv R 3).injective.eq_iff,
    ChordSeries.hexagonLeft, ChordSeries.hexagonRight]
  simp only [map_mul, chordSeriesEquiv_permuteStrands, chordSeriesEquiv_doubleStrand,
    chordSeriesEquiv_expHalfChord]

/-- **A series of chord diagrams on three strands is an associator in the sense of the proofs
exactly when it is an official associator.** The proofs also ask for the hexagon relation of the
inverse crossing, which follows from the other relations. -/
theorem isAssociator_iff [Algebra ℚ R] (Φ : ChordSeries R 3) :
    Canon.FiniteType.IsAssociator Φ ↔ StrandChord.IsAssociator R (chordSeriesEquiv R 3 Φ) := by
  have hd : ∀ i : Fin 3, ChordSeries.deleteStrand i Φ = 1 ↔
      CompletedChordAlgebra.delete R i (chordSeriesEquiv R 3 Φ) = 1 := fun i => by
    rw [← chordSeriesEquiv_deleteStrand, map_eq_one_iff _ (chordSeriesEquiv R 2).injective]
  have hs : ChordSeries.IsSkewSymmetric Φ ↔
      chordSeriesEquiv R 3 Φ *
          CompletedChordAlgebra.permute R (Equiv.swap 0 2) (chordSeriesEquiv R 3 Φ) = 1 ∧
        CompletedChordAlgebra.permute R (Equiv.swap 0 2) (chordSeriesEquiv R 3 Φ) *
          chordSeriesEquiv R 3 Φ = 1 := by
    simp only [← chordSeriesEquiv_permuteStrands, ← map_mul,
      map_eq_one_iff _ (chordSeriesEquiv R 3).injective]
    rfl
  constructor
  · rintro ⟨hi, hΦ, hp, hh, -⟩
    exact ⟨(hd 0).1 (hi 0), (hd 1).1 (hi 1), (hd 2).1 (hi 2), (hs.1 hΦ).1, (hs.1 hΦ).2,
      (satisfiesPentagon_iff Φ).1 hp, (satisfiesHexagon_iff Φ).1 hh⟩
  · intro h
    refine .of_hexagon (fun i => (hd i).2 ?_) (hs.2 ⟨h.mul_permute, h.permute_mul⟩)
      ((satisfiesPentagon_iff Φ).2 h.pentagon) ((satisfiesHexagon_iff Φ).2 h.hexagon)
    fin_cases i
    exacts [h.delete_zero, h.delete_one, h.delete_two]

end Published2.Links.StrandWords
