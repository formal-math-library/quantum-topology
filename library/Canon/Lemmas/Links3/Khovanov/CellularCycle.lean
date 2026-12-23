/-
The Khovanov cycle of a cellular cocycle of a Khovanov functor.
-/
import Canon.Khovanov.CellularIdentification
import Canon.Lemmas.Khovanov.BurnsideCochain

/-!
# The Khovanov cycle of a cellular cocycle

For a matching of the sets of a functor to the Burnside category with the Khovanov generators of one
quantum grading, the chain of a cellular cocycle is a Khovanov cycle.

* `Published3.Khovanov.bracketMatching e`: the matching, with the grading of the bracket.
* `Published3.Khovanov.toChain_mem_cycles`: the chain of a cocycle is a cycle.
-/

universe u

open CategoryTheory Burnside KhovanovB

namespace Published3.Khovanov

variable {D : Diagram.PD} {o : D.Orientation} {j : ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}

/-- The matching of the elements of a Khovanov functor with the generators of quantum grading `j`,
read in the grading of the bracket, which is `j - n₊ + 2 n₋`. -/
def bracketMatching (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}) (s : D.State) :
    (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // (EnhancedState.mk s l).qDegree =
      j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card} :=
  (e s).trans (Equiv.subtypeEquivRight fun l => by
    rw [Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith)

variable (R : Type u) [CommRing R] {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}

/-- A piece of the Khovanov bracket depends on the height only through its value. -/
theorem mem_bracketPiece_of_eq {i i' q : ℤ} (h : i = i') {f : EnhancedState D → R}
    (hf : f ∈ bracketPiece R D i q) : f ∈ bracketPiece R D i' q :=
  h ▸ hf

/-- The chain of a cellular cocycle of a Khovanov functor is a Khovanov cycle. -/
theorem toChain_mem_cycles (he : IsGeneratorMatching D o {j} F e) (m : ℕ) {i : ℤ} (hm : i = m)
    (c : LinearMap.ker (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m)) :
    BurnsideCochain.toChain R (bracketMatching e) m c.1 ∈
      LinearMap.ker (KhovanovB.differential R D) ⊓ bracketPiece R D i
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) := by
  subst hm
  refine ⟨LinearMap.mem_ker.2 ?_, BurnsideCochain.toChain_mem R _ m c.1⟩
  rw [BurnsideCochain.differential_toChain R (bracketMatching e)
    (fun s x hs f a b => he.1 s x hs f a b), LinearMap.mem_ker.1 c.2, map_zero]

end Published3.Khovanov
