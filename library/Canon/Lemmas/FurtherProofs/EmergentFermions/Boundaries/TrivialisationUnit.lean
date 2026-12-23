/-
Trivialisations of central homomorphisms into fusion 2-categories at units of the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.UnitalTrivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.UniqueCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.ReturnCentral
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.ReturnProduct
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.ReturnTensor

/-!
# Central homomorphisms have trivialisations at the unit

The double half-braidings of the unit of the centre with the images of a central homomorphism are
trivial, naturally and compatibly with tensor products and with the product of the unit. This is
proved for the endofunctors of a module 2-category. Every fusion 2-category is monoidally equivalent
to such endofunctors.

* `FurtherProofs.EmergentFermions.Trivialisation.exists_isUnital_oppEnd`: endofunctors.
* `FurtherProofs.EmergentFermions.Trivialisation.exists_isUnital`: fusion 2-categories.
-/

universe w w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Trivialisation

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {k : Type w} [Field k]
  {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **Central homomorphisms have unital trivialisations** if they go into the endofunctors of a
module 2-category. -/
theorem exists_isUnital_oppEnd {M : Type u₂} [Bicategory.{w₂, v₂} M]
    [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
    {A : ModuleTwoCategory MC M} (K : CentralHomomorphism Br (OppEnd.monoidal k A)) :
    ∃ t : Trivialisation K (unitBraided (centreUnitOppEnd k A)),
      t.IsUnital (centreUnitOppEnd k A) := by
  let L := (centreLaws_oppEnd k A).toTensorLaws
  let F := toHalfBraided K
  choose t ht using fun b => exists_isTrivialReturn (K.halfBraiding b)
  have hT (b b' : Z) :=
    exists_isTrivialReturn (L.tensorBraiding (K.halfBraiding b) (K.halfBraiding b'))
  refine ⟨⟨t, fun b => (ht b).isCentralTrivialisation, fun {b b'} f => ?_, fun b b' => ?_⟩,
    fun b => IsTrivialReturn.multiply (X := F.obj b) (ht b)⟩
  · exact IsTrivialReturn.squareComm (X := F.obj b) (X' := F.obj b') (F.map f) (ht b) (ht b')
  · obtain ⟨T, hT⟩ := hT b b'
    exact ⟨T, IsTrivialReturn.isTensorTrivialisation L (X := F.obj b) (X' := F.obj b') (ht b)
      (ht b') hT, IsTrivialReturn.squareComm
        (X := ⟨_, L.tensorBraiding (K.halfBraiding b) (K.halfBraiding b')⟩)
        (X' := F.obj (MZ.tensorObj b b')) ⟨K.χ.hom.app (b, b'), K.tensorLift b b',
          K.tensorLift_natural b b', K.tensorLift_monoidal b b'⟩ hT (ht _)⟩

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]

/-- **Central homomorphisms into fusion 2-categories have unital trivialisations.** -/
theorem exists_isUnital (hC : IsFusionTwoCategory k MC) (K : CentralHomomorphism Br MC)
    (U : CentreUnit MC) : ∃ t : Trivialisation K (unitBraided U), t.IsUnital U := by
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
  exact exists_isUnital_of_areMonoidallyEquivalent k (areMonoidallyEquivalent_symm k ⟨H, hl, he⟩)
    (centreLaws_oppEnd k _) exists_isUnital_oppEnd K U

end FurtherProofs.EmergentFermions.Trivialisation

end
