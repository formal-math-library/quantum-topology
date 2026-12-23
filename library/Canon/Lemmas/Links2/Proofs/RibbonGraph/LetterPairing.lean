/-
The pairing of a letter of a ribbon diagram is the duality of a signed colour.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Plug
import Canon.Published2.SignedPairing

/-!
# The pairing of a letter of a ribbon diagram

The proofs on the values of ribbon diagrams pair the object of a colour with a sign with the object
of the opposite sign, for every automorphism of the identity functor. The published dualities of the
signed colours are those of a ribbon category.

* `Published2.Links.RibbonGraph.signedObj_eq`: the objects of the signed colours are the same.
* `Published2.Links.RibbonGraph.letterPairing_eq_pairing`: for the twist of a ribbon category the
  dualities are the same.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- The object that the proofs attach to a colour with a sign is the published one: the colour for
the sign `+`, its dual for the sign `-`. -/
theorem signedObj_eq [RightRigidCategory V] (x : V × Bool) :
    TangleB.RibbonCat.signedObj x = RibbonDiagramB.signedObj x := by
  obtain ⟨X, _ | _⟩ := x <;> rfl

/-- The pairing of the object of a colour with a sign with the object of the opposite sign, which
the proofs use for every automorphism `θ` of the identity functor, is the published duality of the
signed colour when `θ` is the twist of a ribbon category: for both signs the two have the same
coevaluation and the same evaluation. -/
theorem letterPairing_eq_pairing [BraidedCategory V] [RightRigidCategory V]
    (r : TensorCat.RibbonStructure V) (X : V) :
    RibbonGraphB.letterPairing r.twist (X, true) = SignedPairing.pairing r (X, true) ∧
      RibbonGraphB.letterPairing r.twist (X, false) = SignedPairing.pairing r (X, false) := by
  have h := ModifiedTrace.twistedCoevaluation_eq_coevaluation r.isRibbon X
  refine ⟨rfl, Eq.symm (a := SignedPairing.pairing r (X, false))
    (b := TensorCat.twistedPairing r.twist X) ?_⟩
  simp only [SignedPairing.pairing, Published3.twistedDuality]
  congr 1

end Published2.Links.RibbonGraph
