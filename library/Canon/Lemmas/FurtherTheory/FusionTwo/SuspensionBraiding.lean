import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.HigherFusion.Suspension.InclusionEquivalence
import Canon.Lemmas.HigherFusion.Suspension.ProductUnique
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided
import Canon.Lemmas.TensorCat.Suspension.ModLinear
import Canon.TensorCat.Suspension.Basic
import Canon.TensorCat.Suspension.CompositeHomomorphism

/-!
# Self-braidings of simple objects in a suspension

Let a monoidal structure on the module categories of a braided fusion category `B` extend the
delooping of `B`. Then the simple endomorphisms of its unit, and of the unit of any monoidal
2-category linearly equivalent to it, braid with themselves by the scalars by which the simple
objects of `B` do (`HigherFusion.DeloopingExtension.exists_simple_braiding_iff`).
-/

universe w v u w' v' u'

open CategoryTheory MonoidalCategory Bicategory
open scoped Pseudofunctor.StrongTrans

/-- An automorphism is multiplication by `c` exactly if its inverse is so by `c⁻¹`. -/
theorem FurtherTheory.inv_eq_smul_iff {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {X : C} (e : X ≅ X) (c : kˣ) :
    e.inv = (c : k) • 𝟙 X ↔ e.hom = ((c⁻¹ : kˣ) : k) • 𝟙 X := by
  constructor <;> intro h
  · rw [← cancel_mono e.inv, e.hom_inv_id, h]
    simp [smul_smul]
  · rw [← cancel_epi e.hom, e.hom_inv_id, h]
    simp [smul_smul]

namespace HigherFusion.DeloopingExtension

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]
  [TensorCat.IsFusion k B] {M : MonoidalBicategory (SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ)}

/-- The extension is an equivalence on 1-morphisms of the delooping. -/
theorem isEquivalence_mapFunctor (d : DeloopingExtension M) :
    (d.extension.toPseudofunctor.mapFunctor
      (MonoidalSingleObj.star B) (MonoidalSingleObj.star B)).IsEquivalence :=
  have := Suspension.inclusion_mapFunctor_isEquivalence k B
    (MonoidalSingleObj.star B) (MonoidalSingleObj.star B)
  FurtherTheory.isEquivalence_mapFunctor_of_equivalence
    (show Bicategory.Equivalence _ (Suspension.inclusion k B) from d.extensionIso) _ _

/-- Along a linear monoidal equivalence from an extension the simple endomorphisms of the unit braid
with themselves by the scalars by which the simple objects of `B` do. -/
theorem exists_simple_braiding_iff (d : DeloopingExtension M) {D : Type u'}
    [Bicategory.{w', v'} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
    [LocallyLinear k D] {N : MonoidalBicategory D} (H : MonoidalHomomorphism M N)
    [∀ X Y, (H.toPseudofunctor.mapFunctor X Y).IsEquivalence]
    [∀ X Y, (H.toPseudofunctor.mapFunctor X Y).Linear k] (c : kˣ) :
    (∃ f : N.tensorUnit.unit ⟶ N.tensorUnit.unit, Simple f ∧
        ((Supplements.endUnitBraided N).braiding f f).hom = (c : k) • 𝟙 (f ≫ f)) ↔
      ∃ b : B, Simple b ∧ (β_ b b).hom = (c : k) • 𝟙 (b ⊗ b) := by
  have := SemisimpleModuleCat.locallyLinear.{v, u} (k := k) (A := Bᴹᵒᵖ)
  have hE := d.isEquivalence_mapFunctor
  obtain ⟨E, i⟩ := d
  let θ := (Checks.MonoidalBicategory.monoidalUnit N).twoUnitors.unitorsIso
  have h : (∃ f : N.tensorUnit.unit ⟶ N.tensorUnit.unit, Simple f ∧
        (N.tensorUnit.endSwap θ f f).hom = ((c⁻¹ : kˣ) : k) • 𝟙 (f ≫ f)) ↔
      ∃ b : B, Simple b ∧ (β_ b b).inv = ((c⁻¹ : kˣ) : k) • 𝟙 (b ⊗ b) := by
    let _ := reverseBraiding B
    let F := FurtherNotions.compHomomorphism E H
    have := FurtherTheory.isEquivalence_unitEndFunctor F
      (@Functor.isEquivalence_trans _ _ _ _ _ _ (E.toPseudofunctor.mapFunctor _ _)
        (H.toPseudofunctor.mapFunctor _ _) hE inferInstance)
    have : (FurtherTheory.unitEndFunctor F).Linear k :=
      FurtherTheory.linear_unitEndFunctor F (Bicategory.Equivalence.id _) fun t c =>
        (congrArg H.map₂ (FurtherTheory.map₂_eq_smul_of_equivalence i
          (inclusion_map₂_smul k c t))).trans
            ((H.toPseudofunctor.mapFunctor _ _).map_smul c (E.map₂ t))
    exact FurtherTheory.exists_simple_endSwap_iff F θ _
  simp only [FurtherTheory.inv_eq_smul_iff, inv_inv] at h
  have h' : ∀ f : N.tensorUnit.unit ⟶ N.tensorUnit.unit,
      ((Supplements.endUnitBraided N).braiding f f).hom = (c : k) • 𝟙 (f ≫ f) ↔
        (N.tensorUnit.endSwap θ f f).hom = ((c⁻¹ : kˣ) : k) • 𝟙 (f ≫ f) := fun f =>
    FurtherTheory.inv_eq_smul_iff (N.tensorUnit.endSwap θ f f) c
  simp only [h', h]

end HigherFusion.DeloopingExtension
