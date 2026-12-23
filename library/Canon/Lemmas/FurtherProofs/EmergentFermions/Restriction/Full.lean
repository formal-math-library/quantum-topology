/-
All 1-morphisms between marked objects.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Homomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# All 1-morphisms between marked objects

Let `R` be a restriction of a monoidal bicategory. If every object has a mark, then the marked
objects with all 1-morphisms between them are equivalent to the monoidal bicategory.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Restriction.full`: the restriction with all 1-morphisms.
* `FurtherProofs.EmergentFermions.Restriction.areMonoidallyEquivalent_full`
-/

universe x w w₁ v u

open CategoryTheory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M} (R : Restriction.{x} MC)

/-- The restriction with all 1-morphisms between marked objects. -/
def full : Restriction.{x} MC where
  Mark := R.Mark
  Mem _ _ := ⊤
  id_mem _ := trivial
  comp_mem _ _ := trivial
  tensorMark := R.tensorMark
  tensor_mem _ _ := trivial
  assoc_mem _ _ _ := trivial
  assocInv_mem _ _ _ := trivial
  unitMark := R.unitMark
  left_mem _ := trivial
  leftInv_mem _ := trivial
  right_mem _ := trivial
  rightInv_mem _ := trivial

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- **Marked objects with all 1-morphisms.** If every object has a mark, they are equivalent to all
objects. -/
theorem areMonoidallyEquivalent_full (m : ∀ c, R.Mark c) :
    AreMonoidallyEquivalent k MC R.full.monoidal := by
  let I : MonoidalHomomorphism MC MC := .ofData (SymBicatId.monoidalId MC.tensorUnit)
    (SymBicatId.monoidalId_hta1 MC) (SymBicatId.monoidalId_hta2 MC)
  have hI : R.full.MonoidalLifts I m :=
    ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial⟩
  have hb : hI.homomorphism.toPseudofunctor.IsBiequivalence :=
    ⟨fun X => ⟨X.obj, ⟨R.full.equivalence (X := ⟨X.obj, m X.obj⟩) (.id X.obj) trivial trivial⟩⟩,
      fun a b =>
        { faithful := ⟨fun h => congrArg Cell.val h⟩
          full := ⟨fun η => ⟨η.val, rfl⟩⟩
          essSurj := ⟨fun f => ⟨f.hom, ⟨Iso.refl _⟩⟩⟩ }⟩
  exact ⟨hI.homomorphism, ⟨⟨fun _ _ => ⟨rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩, hb.isEquivalence⟩⟩

end FurtherProofs.EmergentFermions.Restriction

end
