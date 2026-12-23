/-
Gluing data are homomorphisms to the Brauer–Picard 2-group.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Canon.Lemmas.TensorCat.Picard.UnitCoherence
import Canon.Published2.TwoGroupHom
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Gluing data and homomorphisms to the Brauer–Picard 2-group

`TensorCat.GluingData M` consists of products of the bimodule categories `M g` over `C`, their
associativity isomorphisms with the pentagon, and an equivalence of `C` with `M 1`.  A homomorphism
of 2-groups `Published2.TwoGroupHom` from `G` to `BrPic(C)` has the same data and an isomorphism
that makes the equivalence carry the tensor product of `C` to the product of `M 1`.  This is no
restriction: for all gluing data the equivalence can be replaced by one with such an isomorphism.

## Main definitions

* `Published2.Links.TwoGroupHom.gluingData`: the gluing data of a homomorphism.
* `Published2.Links.TwoGroupHom.ofGluingData`: the homomorphism of gluing data.

## Main results

* `Published2.Links.TwoGroupHom.gluingData_ofGluingData`: the second, followed by the first, gives
  the same categories, products and associativity isomorphisms.
-/

noncomputable section

universe w t u

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.FinBimodCat.Composite

namespace Published2.Links.TwoGroupHom

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

/-- The gluing data of a homomorphism from a group to a 2-group of bimodule categories over `C`: its
products, its associativity isomorphisms and its equivalence of `C` with the category of `1`. -/
def gluingData {S : BimodClass.{w, w, w + 1, u} k C} (T : Published2.TwoGroupHom S G) :
    GluingData fun g => S.toBimod (T.obj g) where
  prod := T.product
  assoc := T.assoc
  pentagon := T.pentagon
  unit := T.unit
  unit_isEquivalence := T.isEquivalence_unit

/-- An invertible bimodule category `X` with a product `X ⊠ X ≃ X` is equivalent to `C`, by an
equivalence that carries the tensor product of `C` to this product. -/
theorem exists_unit {X : FinBimodCat k C C} (c : Composite X X X)
    (hX : ∃ N : FinBimodCat k C C, Nonempty (Composite X N (regular C))) :
    ∃ V : regular C ⟶ X, V.toFunctor.IsEquivalence ∧ (leftUnit (regular C)).IsInduced c V V V := by
  obtain ⟨U, hU, h⟩ := exists_unit_of_idempotent c hX
  obtain ⟨V, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence U hU
  have hV : V.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' U.toFunctor (toFunctorIso ε).symm (toFunctorIso η)
  obtain ⟨H, hH, -⟩ := (leftUnit (regular C)).exists_isInduced_isEquivalence c V V hV hV
  obtain ⟨e⟩ := IsInduced.iso_of_iso (IsInducedFunctor.comp hH h)
    (isInducedFunctor_id (leftUnit (regular C)).functor) ε ε
  have i : H ≅ V := (Bicategory.rightUnitor H).symm ≪≫ Bicategory.whiskerLeftIso H η.symm ≪≫
    (Bicategory.associator H U V).symm ≪≫ Bicategory.whiskerRightIso e V ≪≫ Bicategory.leftUnitor V
  exact ⟨V, hV, IsInducedFunctor.of_iso i hH⟩

variable {M : G → FinBimodCat k C C} (Γ : GluingData M)

include Γ in
/-- The bimodule categories of gluing data are invertible. -/
theorem isInvertible (g : G) : (M g).IsInvertible := by
  obtain ⟨V, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence Γ.unit Γ.unit_isEquivalence
  have hV : V.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' Γ.unit.toFunctor (toFunctorIso ε).symm (toFunctorIso η)
  exact ⟨M g⁻¹, ⟨(Γ.prod (mul_inv_cancel g)).postcomp V hV⟩,
    ⟨(Γ.prod (inv_mul_cancel g)).postcomp V hV⟩⟩

/-- The homomorphism to the Brauer–Picard 2-group that gluing data define. -/
def ofGluingData : Published2.TwoGroupHom (brauerPicardClass k C) G :=
  have h := exists_unit (Γ.prod (one_mul 1)) ((isInvertible Γ 1).imp fun _ h => h.1)
  { obj g := ⟨M g, isInvertible Γ g⟩
    product := Γ.prod
    isComposite_product _ := trivial
    assoc := Γ.assoc
    pentagon := Γ.pentagon
    unit := h.choose
    isEquivalence_unit := h.choose_spec.1
    unitIso := h.choose_spec.2.choose
    isInducedIso_unitIso := h.choose_spec.2.choose_spec }

/-- The homomorphism of gluing data gives these data back, except that the equivalence of `C` with
`M 1` may be another one. -/
theorem gluingData_ofGluingData :
    ∃ (V : regular C ⟶ M 1) (hV : V.toFunctor.IsEquivalence),
      gluingData (ofGluingData Γ) = { Γ with unit := V, unit_isEquivalence := hV } :=
  ⟨_, (ofGluingData Γ).isEquivalence_unit, rfl⟩

end Published2.Links.TwoGroupHom

end
