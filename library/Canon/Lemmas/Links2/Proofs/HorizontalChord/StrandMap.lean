import Canon.Lemmas.StrandChord.Chords
import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.StrandChord.Cabling

/-!
# Strand maps of horizontal chord diagrams and cabling maps of chord diagrams

The proofs define the algebra of horizontal chord diagrams on `m` strands by generators and
relations (`Canon.HorizontalChordAlgebra`), and for an assignment of new strands to old ones the
map that replaces a chord by the sum of its lifts (`Canon.HorizontalChordAlgebra.strandMap`). The
official cabling map `StrandChord.ChordAlgebra.pull` of the same assignment is defined on all chord
diagrams on strands. The two agree on horizontal chord diagrams.

## Main statements

* `Published2.Links.HorizontalChord.toDiagrams`: a horizontal chord diagram as a chord diagram.
* `Published2.Links.HorizontalChord.toDiagrams_strandMap`: the strand map is the cabling map.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open StrandChord StrandChord.ChordAlgebra Canon.HorizontalChordAlgebra

variable (R : Type*) [CommRing R] {m n : ℕ}

/-- The class of the chord diagram with one chord, which joins the strands `i` and `j`, and `0` for
`i = j`. -/
def chordClass (i j : Fin m) : ChordAlgebra R (Fin m) :=
  if i = j then 0 else of R (Fin m) (Diagram.chord i j)

/-- `chordClass` at two different strands. -/
theorem chordClass_of_ne {i j : Fin m} (h : i ≠ j) :
    chordClass R i j = of R (Fin m) (Diagram.chord i j) := if_neg h

/-- The classes of the chords satisfy the defining relations of horizontal chord diagrams. -/
theorem isInfinitesimalBraidFamily_chordClass :
    Canon.IsInfinitesimalBraidFamily (chordClass R (m := m)) where
  symm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [chordClass_of_ne R h, chordClass_of_ne R h.symm, Diagram.chord_comm h]
  diag i := if_pos rfl
  disjoint hij hkl hik hil hjk hjl := by
    rw [chordClass_of_ne R hij, chordClass_of_ne R hkl]
    exact of_chord_mul_comm hij hkl hik hil hjk hjl
  fourTerm hij hik hjk := by
    rw [chordClass_of_ne R hij, chordClass_of_ne R hik, chordClass_of_ne R hjk]
    exact of_chord_mul_add hij hik hjk

/-- The map from the presented algebra of horizontal chord diagrams to the algebra of all chord
diagrams on the same strands: a horizontal chord goes to the diagram with that chord. -/
def toDiagrams : Canon.HorizontalChordAlgebra R m →ₐ[R] ChordAlgebra R (Fin m) :=
  lift (chordClass R) (isInfinitesimalBraidFamily_chordClass R)

/-- The chord joining two different strands goes to the diagram with that chord. -/
theorem toDiagrams_chord {i j : Fin m} (h : i ≠ j) :
    toDiagrams R (Canon.chord i j) = of R (Fin m) (Diagram.chord i j) :=
  (lift_chord _ _ i j).trans (chordClass_of_ne R h)

/-- The strand map of the proofs is the official cabling map of the same assignment `f` of new
strands to old ones, on all horizontal chord diagrams. -/
theorem toDiagrams_strandMap (f : Fin n → Option (Fin m)) (x : Canon.HorizontalChordAlgebra R m) :
    toDiagrams R (strandMap f x) = pull R f (toDiagrams R x) := by
  have h : (toDiagrams R).comp (strandMap f) = (pull R f).comp (toDiagrams R) := by
    refine algHom_ext fun i j => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, strandMap_chord, blockChord]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, toDiagrams_chord R hij, pull_of_chord R f hij, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b hb => toDiagrams_chord R ?_
      rintro rfl
      simp_all
  exact DFunLike.congr_fun h x

end Published2.Links.HorizontalChord
