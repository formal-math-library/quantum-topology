import Canon.ChordDiagram.HorizontalChordAlgebra
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Other.Proofs.FiniteType.DrinfeldKohno

/-!
# Horizontal chord diagrams

The algebra of horizontal chord diagrams on `m` strands is presented in the library twice. In
`ChordDiagram.HorizontalChordAlgebra` the generators are the chords between two distinct strands,
which are unordered pairs; in `Canon.HorizontalChordAlgebra` they are all ordered pairs of strands,
with relations that make a chord symmetric and the pairs `(i, i)` zero. The two algebras are
isomorphic, and the isomorphism keeps the chords.

## Main definitions

* `Published.Links.ChordDiagram.horizontalChordAlgebraEquiv`: the isomorphism.

## Main results

* `Published.Links.ChordDiagram.horizontalAlgebraEquiv_chord`: it keeps the chords.
* `Published.Links.ChordDiagram.horizontalChordAlgebraEquiv_prod`: it keeps the diagrams.
-/

noncomputable section

open ChordDiagram

namespace Published.Links.ChordDiagram

variable (R : Type*) [CommRing R] {m : ℕ}

/-- The chord between the strands `i` and `j` in the algebra `ChordDiagram.HorizontalAlgebra`, read
as zero when `i = j`. -/
def chordFamily (i j : Fin m) : HorizontalAlgebra R m :=
  if h : i = j then 0 else HorizontalAlgebra.chord R i j h

variable {R} in
/-- Between two distinct strands `chordFamily` is the chord. -/
theorem chordFamily_of_ne {i j : Fin m} (h : i ≠ j) :
    chordFamily R i j = HorizontalAlgebra.chord R i j h :=
  dif_neg h

/-- The chords of `ChordDiagram.HorizontalAlgebra` satisfy the infinitesimal pure braid
relations. -/
theorem isInfinitesimalBraidFamily_chordFamily :
    Canon.IsInfinitesimalBraidFamily (chordFamily R (m := m)) where
  symm i j := by
    obtain rfl | h := eq_or_ne i j
    · rfl
    · rw [chordFamily_of_ne h, chordFamily_of_ne h.symm, HorizontalAlgebra.chord_comm]
  diag i := dif_pos rfl
  disjoint hij hkl hik hil hjk hjl := by
    rw [chordFamily_of_ne hij, chordFamily_of_ne hkl]
    exact HorizontalAlgebra.chord_mul_chord_of_disjoint _ _ _ _ hij hkl hik hil hjk hjl
  fourTerm hij hik hjk := by
    rw [chordFamily_of_ne hij, chordFamily_of_ne hik, chordFamily_of_ne hjk]
    exact HorizontalAlgebra.chord_mul_add _ _ _ hij hik hjk

variable (m) in
/-- The two algebras of horizontal chord diagrams on `m` strands are isomorphic. The isomorphism
sends each chord to the chord between the same strands. -/
def horizontalAlgebraEquiv : Canon.HorizontalChordAlgebra R m ≃ₐ[R] HorizontalAlgebra R m :=
  AlgEquiv.ofAlgHom
    (Canon.HorizontalChordAlgebra.lift (chordFamily R)
      (isInfinitesimalBraidFamily_chordFamily R))
    (HorizontalAlgebra.liftFamily Canon.chord Canon.chord_comm
      (fun _ _ _ _ hil hjl => (Canon.commute_chord_add hil hjl).eq)
      fun _ _ _ _ _ _ hil him hjl hjm => (Canon.commute_chord hil him hjl hjm).eq)
    (HorizontalAlgebra.algHom_ext fun c => by
      obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
      change Canon.HorizontalChordAlgebra.lift _ _ (HorizontalAlgebra.liftFamily _ _ _ _
        (HorizontalAlgebra.chord R i j h)) = HorizontalAlgebra.chord R i j h
      rw [HorizontalAlgebra.liftFamily_chord, Canon.HorizontalChordAlgebra.lift_chord,
        chordFamily_of_ne h])
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j => by
      obtain rfl | h := eq_or_ne i j
      · simp
      · rw [AlgHom.comp_apply, Canon.HorizontalChordAlgebra.lift_chord, chordFamily_of_ne h,
          HorizontalAlgebra.liftFamily_chord, AlgHom.id_apply])

/-- The horizontal chord `Canon.chord` is the horizontal chord
`ChordDiagram.HorizontalAlgebra.chord`: the isomorphism `horizontalAlgebraEquiv` between the two
algebras carries the chord between two distinct strands to the chord between the same strands.
From a strand to itself there is a chord only in the former sense, and it is zero. -/
theorem horizontalAlgebraEquiv_chord (i j : Fin m) :
    horizontalAlgebraEquiv R m (Canon.chord i j) =
      if h : i = j then 0 else HorizontalAlgebra.chord R i j h :=
  Canon.HorizontalChordAlgebra.lift_chord _ _ i j

variable (m) in
/-- The algebra `Canon.HorizontalChordAlgebra` of horizontal chord diagrams on `m` strands is
isomorphic to the algebra `ChordDiagram.HorizontalChordAlgebra`. By
`horizontalChordAlgebraEquiv_prod` the isomorphism keeps the diagrams. -/
def horizontalChordAlgebraEquiv :
    Canon.HorizontalChordAlgebra R m ≃ₐ[R] HorizontalChordAlgebra R m :=
  horizontalAlgebraEquiv R m

/-- The isomorphism `horizontalChordAlgebraEquiv` sends the product of a list of chords in
`Canon.HorizontalChordAlgebra` to the class of the horizontal chord diagram that has these chords
from the top to the bottom. -/
theorem horizontalChordAlgebraEquiv_prod (w : List {p : Fin m × Fin m // p.1 ≠ p.2}) :
    horizontalChordAlgebraEquiv R m (w.map fun p => Canon.chord p.1.1 p.1.2).prod =
      HorizontalChordAlgebra.diagram R (w.map fun p => Chord.mk p.1.1 p.1.2 p.2) := by
  change horizontalAlgebraEquiv R m _ = HorizontalAlgebra.ofWord R _
  rw [HorizontalAlgebra.ofWord, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ =>
    (horizontalAlgebraEquiv_chord R p.1.1 p.1.2).trans (dif_neg p.2))

end Published.Links.ChordDiagram
