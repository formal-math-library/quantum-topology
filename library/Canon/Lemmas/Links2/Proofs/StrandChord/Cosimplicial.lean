/-
The strand system of chord diagrams and the official cosimplicial module.
-/
import Canon.Lemmas.Links2.Proofs.StrandChord.AssociatorRelations
import Canon.Lemmas.Links2.Proofs.StrandChord.Substitution
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandSystem
import Canon.Published2.ChordAssociator.Cosimplicial

/-!
# The cosimplicial module of chord diagrams in the strand system of the proofs

`Canon.FiniteType.FramedChordSpace.strandSystem` consists of the modules of chord diagrams with `n`
chords on `0, 1, 2, …` strands and of a map for every substitution, which makes each new strand out
of a list of copies of old strands.  The official cosimplicial module has the same modules.  Its
maps are those of the substitutions that come from monotone maps: every new strand is a copy of at
most one old strand, the copies keep the order of the strands, and the copies of one strand lie next
to each other.

## Main statements

* `Published2.Links.StrandWords.strandEquiv`: the modules are the same.
* `Published2.Links.StrandWords.strandEquiv_subst`: the maps of the cosimplicial module.
-/

noncomputable section

open CategoryTheory StrandChord
open Canon.FiniteType (Skeleton FramedChordSpace)

namespace Published2.Links.StrandWords

variable (R : Type*) [CommRing R]

/-- The space of framed chord diagrams with `n` chords on `m` strands of the proofs is the official
part of degree `n`. -/
def strandEquiv (m n : ℕ) :
    FramedChordSpace R (Skeleton.strands m) n ≃ₗ[R] ChordAlgebra.degreePart R (Fin m) n :=
  (LinearEquiv.ofInjective (ofFramed R m n) (ofFramed_injective n)).trans
    (LinearEquiv.ofEq _ _ (range_ofFramed R))

/-- **The cosimplicial module of chord diagrams is part of the strand system**: for every monotone
map `φ` the official map of `φ` is the map of the proofs for the substitution that makes the new
strand `j` out of the old strand that contains `j`, if there is one. -/
theorem strandEquiv_subst (n : ℕ) {Δ Δ' : SimplexCategory} (φ : Δ ⟶ Δ')
    (x : FramedChordSpace R (Skeleton.strands Δ.len) n) :
    strandEquiv R Δ'.len n ((FramedChordSpace.strandSystem R n).subst
        (fun j => (ChordAssociator.strandBelow φ.toOrderHom j).toList) x) =
      (ChordAssociator.cosimplicialModule R n).map φ (strandEquiv R Δ.len n x) :=
  Subtype.ext (ofFramed_substStrands R (ChordAssociator.strandBelow φ.toOrderHom) x)

end Published2.Links.StrandWords

end
