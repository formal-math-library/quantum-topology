/-
The modular category of a field theory with finite semisimple values.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Restrict.Relation
import Canon.Lemmas.FurtherTheorems.CellRelation.PseudomonoidImage
import Canon.FurtherTheorems.CauchyTarget

/-!
# The modular category of a field theory with finite semisimple values

The finite semisimple categories have the tensor product of the Cauchy complete ones, so the cells
of a braided pseudomonoid make the same structure on a finite semisimple category in both targets.
A homomorphism to the Cauchy complete categories and a related one to the finite semisimple
categories therefore have the same modular categories with roots of the anomaly.

## Main results

* `FurtherTheorems.CauchyTarget.isModularCategoryOf_iff`: the modular categories of a homomorphism to
  the Cauchy complete categories, in terms of a related one to the finite semisimple categories.
-/

universe w v u₁ u

open CategoryTheory Bicategory TensorCat HandleCalculus.CompletedTensor

attribute [local instance 10000] Bicategory.toCategoryStruct Bicategory.homCategory

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] [IsAlgClosed k] (V : CompletedSymMonBicat k)
  (Q : AnomalyRootedModularCat.{u, u, u + 1} k)

/-- Related cells make the same modular categories with roots. -/
theorem exists_equivalence_iff {A₀ : SemisimpleLinCat k} {A : TwoVect.{u, u, u + 1} k}
    (hA : SameObj A₀ A) {m₀ : (restriction V).monoidal.tensorObj A₀ A₀ ⟶ A₀}
    {m : V.monoidal.tensorObj A A ⟶ A} (hm : SameHom m₀ m)
    {e₀ : (restriction V).monoidal.tensorUnit.unit ⟶ A₀} {e : V.monoidal.tensorUnit.unit ⟶ A}
    (he : SameHom e₀ e)
    {α₀ : (restriction V).monoidal.tensorHom m₀ (𝟙 A₀) ≫ m₀ ≅
      (restriction V).monoidal.assocApp A₀ A₀ A₀ ≫
        (restriction V).monoidal.tensorHom (𝟙 A₀) m₀ ≫ m₀}
    {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m} (hα : (same k).Iso α₀ α)
    {l₀ : (restriction V).monoidal.tensorHom e₀ (𝟙 A₀) ≫ m₀ ≅
      (restriction V).monoidal.tensorUnit.lApp A₀}
    {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A} (hl : (same k).Iso l₀ l)
    {r₀ : (restriction V).monoidal.tensorHom (𝟙 A₀) e₀ ≫ m₀ ≅
      (restriction V).monoidal.tensorUnit.rApp A₀}
    {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A} (hr : (same k).Iso r₀ r)
    {c₀ : m₀ ≅ (restriction V).symmetric.braiding.bApp A₀ A₀ ≫ m₀}
    {c : m ≅ V.symmetric.braiding.bApp A A ≫ m} (hc : (same k).Iso c₀ c) {t₀ x₀ : 𝟙 A₀ ≅ 𝟙 A₀}
    {t x : 𝟙 A ≅ 𝟙 A} (ht : (same k).Iso t₀ t) (hx : (same k).Iso x₀ x) :
    (∃ E : Q.carrier ≌ Ob A,
      IsBraidedEquivalenceOf V m e α l r c E ∧ CarriesTwistAndRoots E t x) ↔
      ∃ E : Q.carrier ≌ A₀, (restriction V).IsBraidedEquivalenceOf m₀ e₀ α₀ l₀ r₀ c₀ E ∧
        (∀ X, E.functor.map (Q.twist.hom.app X) =
          (FinSemisimpleLinCat.appIso t₀ (E.functor.obj X)).hom) ∧
        ∀ s : UnitFactor Q.carrier,
          (FinSemisimpleLinCat.appIso x₀ (E.functor.obj s.subobject)).hom =
            Q.root s • 𝟙 (E.functor.obj (s.subobject : Q.carrier)) := by
  cases hA
  obtain rfl := hm.eq
  obtain rfl := he.eq
  obtain rfl := eq_inclIso hα
  obtain rfl := eq_inclIso hl
  obtain rfl := eq_inclIso hr
  obtain rfl := eq_inclIso hc
  obtain rfl := eq_inclIso ht
  obtain rfl := eq_inclIso hx
  exact Iff.rfl

/-- The modular categories with roots of a homomorphism to the Cauchy complete categories, in terms
of a related homomorphism to the finite semisimple categories. -/
theorem isModularCategoryOf_iff {M : SymMonBicat.{w, v, u₁}}
    {Z₀ : SymmetricMonoidalHomomorphism M (restriction V).toSymMonBicat}
    {Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat} (hZ : (sameCells V).Homomorphism Z₀ Z)
    {D : ModularObjectData M} (h : D.IsModular) :
    letI A := (restriction V).imageObj Z₀ D.obj
    IsModularCategoryOf V Z D Q ↔ ∃ (x : 𝟙 D.obj ≅ 𝟙 D.obj) (E : Q.carrier ≌ A),
      x.hom = cylinderAnomaly D ∧
      (restriction V).IsBraidedEquivalenceOfImage Z₀ (balancedPart h.1) E ∧
      (∀ X, E.functor.map (Q.twist.hom.app X) =
        (FinSemisimpleLinCat.appIso (C := A) (D := A) (Z₀.mapTwist D.twist)
          (E.functor.obj X)).hom) ∧
      ∀ s : UnitFactor Q.carrier,
        (FinSemisimpleLinCat.appIso (C := A) (D := A) (Z₀.mapTwist x)
          (E.functor.obj s.subobject)).hom =
            Q.root s • 𝟙 (E.functor.obj (s.subobject : Q.carrier)) := by
  have key (x : 𝟙 D.obj ≅ 𝟙 D.obj) := exists_equivalence_iff V Q (hZ.obj D.obj).out
    ((sameCells V).hom_mapMul (balancedPart h.1).toPseudomonoid).out
    ((sameCells V).hom_mapOne (balancedPart h.1).toPseudomonoid).out
    ((sameCells V).iso_mapAssoc (balancedPart h.1).toPseudomonoid)
    ((sameCells V).iso_mapLeftUnit (balancedPart h.1).toPseudomonoid)
    ((sameCells V).iso_mapRightUnit (balancedPart h.1).toPseudomonoid)
    ((sameCells V).iso_mapBraid D.braid) ((sameCells V).iso_mapTwist D.twist)
    ((sameCells V).iso_mapTwist x)
  constructor
  · rintro ⟨_, E, x, hE, hx, ht⟩
    obtain ⟨E, h⟩ := (key x).1 ⟨E, hE, ht⟩
    exact ⟨x, E, hx, h⟩
  · rintro ⟨x, E, hx, hE⟩
    obtain ⟨E, hE, ht⟩ := (key x).2 ⟨E, hE⟩
    exact ⟨h, E, x, hE, hx, ht⟩

end FurtherTheorems.CauchyTarget
