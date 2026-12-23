/-
The unit of the centre centralizes all central homomorphisms.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.UniqueCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Composite
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Factors
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Passage

/-!
# The unit centralizes all central homomorphisms

The double braiding of the unit with a half-braided object is trivial, naturally and compatibly with
tensor products. This is proved for the endofunctors of a module 2-category. Every fusion 2-category
is monoidally equivalent to such endofunctors.

* `FurtherProofs.EmergentFermions.centralizes_unit_oppEnd`: endofunctors.
* `FurtherProofs.EmergentFermions.centralizes_unitBraided`: fusion 2-categories.
-/

universe w w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {k : Type w} [Field k]
  {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **The unit centralizes every central homomorphism** into the endofunctors of a module
2-category. -/
theorem centralizes_unit_oppEnd {M : Type u₂} [Bicategory.{w₂, v₂} M]
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
    (A : ModuleTwoCategory MC M) (K : CentralHomomorphism Br (OppEnd.monoidal k A)) :
    Centralizes K (unitBraided (centreUnitOppEnd k A)) := by
  choose t e he ht using fun y ↦ exists_trivialPassage k A (K.halfBraiding y)
  refine ⟨t, fun {y y'} g ↦ ?_, fun y z ↦ ?_⟩
  · exact (isUnitSquare_passage k A (K.cell_natural g) (K.cell_monoidal g) (he y) (he y') (ht y)
      (ht y')).trans (congrArg (_ ≫ ·) (Category.comp_id _))
  · obtain ⟨T, e₂, he₂, hT⟩ := exists_trivialPassage k A
      ((centreLaws_oppEnd k A).toTensorLaws.tensorBraiding (K.halfBraiding y) (K.halfBraiding z))
    refine ⟨T, ?_, ?_⟩
    · have h := isUnitSquare_passage k A (K.tensorLift_natural y z) (K.tensorLift_monoidal y z) he₂
        (he _) hT (ht _)
      exact core_legsComm_of_isUnitSquare
        (h.of_eq (congrArg Iso.hom (Bicategory.sqVPaste_symm _ _)) rfl) (IsUnitSquare.refl _)
        (Category.comp_id _) (Category.comp_id _)
    · exact tensorCell_eq_factorsCell_unit k A (ht y) (ht z) fun m ↦ OppEnd.core_isTriv_congr
        (Q := M) (hT m) (congrArg (trivComp (Q := M) _)
          ((he₂ m).unique (trivialAt_tensorFamily k A (he y _) (he z m)))) rfl

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]

/-- **The unit of the centre of a fusion 2-category centralizes every central homomorphism.** -/
theorem centralizes_unitBraided (hC : IsFusionTwoCategory k MC) (U : CentreUnit MC)
    (K : CentralHomomorphism Br MC) : Centralizes K (unitBraided U) := by
  have := hC.isLinear.toLocallyLinear
  have := isLinear_regular k hC.isLinear
  obtain ⟨R⟩ := nonempty_freeRetraction_regular (MC := MC) (k := k)
  have hM (x y : C) : IsIdempotentComplete (x ⟶ y) :=
    have := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1
    inferInstance
  have := hC.simple_unit
  have := isLinear_evalModule k (ModuleTwoCategory.regular MC)
  obtain ⟨H, hl, he⟩ := areMonoidallyEquivalent_commutant hC hM R (m := MC.tensorUnit.unit)
    (Simple.not_isZero _)
  have := locallyLinear_linearEnd_of_isBiequivalence he.isBiequivalence hl
  exact centralizes_unitBraided_of_areMonoidallyEquivalent k
    (areMonoidallyEquivalent_symm k ⟨H, hl, he⟩) (centreLaws_oppEnd k _).toTensorLaws
    (centreUnitOppEnd k _) (centralizes_unit_oppEnd _) U K

end FurtherProofs.EmergentFermions

end
