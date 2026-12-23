/-
The two presentations of the algebra of horizontal chord diagrams and their gradings.
-/
import Canon.Lemmas.ChordDiagram.OfSingularBraid
import Canon.Other.Proofs.FiniteType.DrinfeldKohno

/-!
# The algebra of horizontal chord diagrams

The official algebra `A_h(n)` has one generator for each unordered pair of distinct strands, while
`Canon.HorizontalChordAlgebra` has a generator `chord i j` for every ordered pair of strands, with
`chord i j = chord j i` and `chord i i = 0`.  The two algebras are isomorphic, chord by chord, and
the isomorphism respects the gradings by the number of chords.

## Main results

* `Published3.Links.horizontalEquiv`: the isomorphism.
* `Published3.Links.map_gradedPart_horizontalEquiv`: it carries the part of degree `d` onto the part
  of degree `d`.
-/

open ChordDiagram

noncomputable section

namespace Published3.Links

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The chord of the algebra with ordered pairs that joins the two strands of an unordered pair. -/
def chordOfPair (c : Chord m) : Canon.HorizontalChordAlgebra R m :=
  Sym2.lift ⟨fun i j => Canon.chord i j, Canon.chord_comm⟩ c.1

variable {R m}

/-- The chord of an unordered pair of strands, for a given order. -/
@[simp]
theorem chordOfPair_mk (i j : Fin m) (h : i ≠ j) :
    chordOfPair R m (Chord.mk i j h) = Canon.chord i j :=
  rfl

/-- The chord of two strands in the official algebra, and zero if the strands are equal. -/
def chordOrZero (i j : Fin m) : HorizontalAlgebra R m :=
  if h : i = j then 0 else HorizontalAlgebra.chord R i j h

/-- The chord of two distinct strands. -/
theorem chordOrZero_of_ne {i j : Fin m} (h : i ≠ j) :
    chordOrZero i j = HorizontalAlgebra.chord R i j h :=
  dif_neg h

/-- The official chords satisfy the relations imposed on the chords with ordered pairs. -/
theorem isInfinitesimalBraidFamily_chordOrZero :
    Canon.IsInfinitesimalBraidFamily (chordOrZero (R := R) (m := m)) where
  symm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [chordOrZero_of_ne h, chordOrZero_of_ne h.symm, HorizontalAlgebra.chord_comm]
  diag i := dif_pos rfl
  disjoint hij hkl hik hil hjk hjl := by
    rw [chordOrZero_of_ne hij, chordOrZero_of_ne hkl]
    exact HorizontalAlgebra.chord_mul_chord_of_disjoint _ _ _ _ _ _ hik hil hjk hjl
  fourTerm hij hik hjk := by
    rw [chordOrZero_of_ne hij, chordOrZero_of_ne hik, chordOrZero_of_ne hjk]
    exact HorizontalAlgebra.chord_mul_add _ _ _ _ _ _

variable (R m)

/-- The algebra map that sends the official chord joining two strands to the chord of the proofs
joining them. -/
def horizontalHom : HorizontalAlgebra R m →ₐ[R] Canon.HorizontalChordAlgebra R m :=
  HorizontalAlgebra.lift (chordOfPair R m)
    (fun i j l hij hil hjl => by
      simpa only [chordOfPair_mk] using (Canon.commute_chord_add hil hjl).eq)
    fun i j l k hij hlk hil hik hjl hjk => by
      simpa only [chordOfPair_mk] using (Canon.commute_chord hil hik hjl hjk).eq

variable {R m} in
/-- The algebra map sends the chord joining two strands to the chord joining them. -/
theorem horizontalHom_chord (i j : Fin m) (h : i ≠ j) :
    horizontalHom R m (HorizontalAlgebra.chord R i j h) = Canon.chord i j :=
  HorizontalAlgebra.lift_chord _ _ _ i j h

/-- The official algebra of horizontal chord diagrams and the one of the proofs are isomorphic by
the map that sends the chord joining two strands to the chord joining them. -/
def horizontalEquiv : HorizontalAlgebra R m ≃ₐ[R] Canon.HorizontalChordAlgebra R m :=
  AlgEquiv.ofAlgHom (horizontalHom R m)
    (Canon.HorizontalChordAlgebra.lift _ isInfinitesimalBraidFamily_chordOrZero)
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, Canon.HorizontalChordAlgebra.lift_chord]
      rcases eq_or_ne i j with rfl | h
      · rw [isInfinitesimalBraidFamily_chordOrZero.diag, map_zero, Canon.chord_self, map_zero]
      · rw [chordOrZero_of_ne h, horizontalHom_chord, AlgHom.id_apply])
    (HorizontalAlgebra.algHom_ext fun c => by
      obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
      have e := Canon.HorizontalChordAlgebra.lift_chord (R := R) chordOrZero
        (isInfinitesimalBraidFamily_chordOrZero (R := R)) i j
      rw [← horizontalHom_chord i j h, chordOrZero_of_ne h] at e
      exact e)

variable {R m}

/-- The isomorphism sends the chord joining two strands to the chord joining them. -/
@[simp]
theorem horizontalEquiv_chord (i j : Fin m) (h : i ≠ j) :
    horizontalEquiv R m (HorizontalAlgebra.chord R i j h) = Canon.chord i j :=
  horizontalHom_chord i j h

/-- The chords of the two algebras span corresponding submodules. -/
theorem map_span_chords :
    (Submodule.span R (Set.range (HorizontalAlgebra.ι R (n := m)))).map
        (horizontalEquiv R m).toAlgHom.toLinearMap =
      Submodule.span R (Set.range fun p : Fin m × Fin m => Canon.chord p.1 p.2) := by
  rw [Submodule.map_span, ← Set.range_comp]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, rfl⟩
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    exact ⟨(i, j), (horizontalEquiv_chord i j h).symm⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    rcases eq_or_ne i j with rfl | h
    · simp
    · exact Submodule.subset_span ⟨Chord.mk i j h, horizontalEquiv_chord i j h⟩

/-- The part of degree `d` of the official algebra is the `d`-th power of the span of the chords. -/
theorem gradedPart_eq_pow (d : ℕ) :
    HorizontalAlgebra.gradedPart R m d =
      Submodule.span R (Set.range (HorizontalAlgebra.ι R (n := m))) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, HorizontalAlgebra.gradedPart]
    congr 1
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [List.length_eq_zero_iff.1 hw]
      rfl
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
  | succ d ih =>
    rw [pow_succ', ← ih, HorizontalAlgebra.gradedPart, HorizontalAlgebra.gradedPart,
      Submodule.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
      exact ⟨_, ⟨c, rfl⟩, _, ⟨v, by simpa using hw, rfl⟩, by simp [HorizontalAlgebra.ofWord]⟩
    · rintro ⟨_, ⟨c, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨c :: w, by simpa using hw, by simp [HorizontalAlgebra.ofWord]⟩

/-- The isomorphism respects the gradings by the number of chords. -/
theorem map_gradedPart_horizontalEquiv (d : ℕ) :
    (HorizontalAlgebra.gradedPart R m d).map (horizontalEquiv R m).toAlgHom.toLinearMap =
      Canon.HorizontalChordAlgebra.degree R m d := by
  rw [gradedPart_eq_pow, Submodule.map_pow, map_span_chords]
  rfl

end Published3.Links
