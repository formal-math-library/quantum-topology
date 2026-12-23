/-
The products of the categories of regions are unique.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.RegionProduct
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.FurtherTheory.RTDefect.BraidedCompletion
import Canon.Lemmas.FurtherTheory.RTDefect.MultilinearLift

/-!
# A product of the categories of regions is their braided Deligne product

The functors of the factors of a product of regions have images that centralise each other.  So the
functor `(X i) ↦ ⊗ᵢ X i` of the families of objects is braided for the braidings `(c, …, c)`, taken
factor by factor, and the product is the completion under direct sums of the linear product of the
categories of the regions (`FurtherTheory.RTDefect.exists_equivalence_piDeligne`).  In particular
two products of the same regions, in any orders, are equivalent
(`FurtherTheory.RTDefect.exists_braidedEquivalence`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT.RTDefect
open Functor.LaxMonoidal PiTensorProduct
open scoped TensorProduct

noncomputable section

universe v v' u u'

namespace FurtherTheory.RTDefect

section Ordered

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- The ordered tensor product of identities is the identity. -/
theorem orderedTensorHom_id : ∀ {m : ℕ} (X : Fin m → E),
    (orderedTensorHom fun i => 𝟙 (X i)) = 𝟙 (orderedTensor X)
  | 0, _ => rfl
  | _ + 1, X => (congrArg (𝟙 (X 0) ⊗ₘ ·) (orderedTensorHom_id fun i => X i.succ)).trans
      (id_tensorHom_id _ _)

/-- The ordered tensor product of composites is the composite. -/
theorem orderedTensorHom_comp : ∀ {m : ℕ} {X Y Z : Fin m → E} (f : ∀ i, X i ⟶ Y i)
    (g : ∀ i, Y i ⟶ Z i),
    (orderedTensorHom fun i => f i ≫ g i) = orderedTensorHom f ≫ orderedTensorHom g
  | 0, _, _, _, _, _ => (Category.id_comp _).symm
  | _ + 1, _, _, _, f, g => (congrArg ((f 0 ≫ g 0) ⊗ₘ ·)
      (orderedTensorHom_comp (fun i => f i.succ) fun i => g i.succ)).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm

variable {D : Type u'} [Category.{v'} D]

/-- The ordered tensor product of functors. -/
def orderedFunctor {m : ℕ} (A : Fin m → D ⥤ E) : D ⥤ E where
  obj X := orderedTensor fun i => (A i).obj X
  map f := orderedTensorHom fun i => (A i).map f
  map_id X := (congrArg orderedTensorHom (funext fun i => (A i).map_id X)).trans
    (orderedTensorHom_id _)
  map_comp f g := (congrArg orderedTensorHom (funext fun i => (A i).map_comp f g)).trans
    (orderedTensorHom_comp _ _)

variable [BraidedCategory E]

/-- An object that centralises the members of an ordered tensor product centralises it. -/
theorem centralize_orderedTensor : ∀ {m : ℕ} {X : E} {Y : Fin m → E},
    (∀ i, Centralize X (Y i)) → Centralize X (orderedTensor Y)
  | 0, X, _, _ => centralize_unit_right X
  | _ + 1, _, _, h => (h 0).tensor_right (centralize_orderedTensor fun i => h i.succ)

/-- On objects that centralise each other a twist is the tensor product of its values. -/
theorem twist_orderedTensor {τ : 𝟭 E ≅ 𝟭 E} (hτ : IsTwist τ) : ∀ {m : ℕ} {Z : Fin m → E},
    (∀ i j, i ≠ j → Centralize (Z i) (Z j)) →
      τ.hom.app (orderedTensor Z) = orderedTensorHom fun i => τ.hom.app (Z i)
  | 0, _, _ => hτ.app_unit
  | _ + 1, Z, h => by
    have hc : Centralize (Z 0) (orderedTensor fun i => Z i.succ) :=
      centralize_orderedTensor fun i => h _ _ (Fin.succ_ne_zero i).symm
    refine (hτ (Z 0) (orderedTensor fun i => Z i.succ)).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) hc).trans ((Category.id_comp _).trans ?_)
    exact congrArg (τ.hom.app (Z 0) ⊗ₘ ·) (twist_orderedTensor hτ fun i j hij =>
      h _ _ fun e => hij (Fin.succ_injective _ e))

variable [MonoidalCategory D] [BraidedCategory D]

/-- The tensor product of two braided functors whose images centralise each other is braided. -/
@[instance_reducible]
def tensorBraided (A B : D ⥤ E) [A.Braided] [B.Braided]
    (h : ∀ X Y, Centralize (A.obj X) (B.obj Y)) : (Functor.prod' A B ⋙ tensor E).Braided where
  braided X Y := by
    have hμ : ∀ X Y : D, μ (Functor.prod' A B ⋙ tensor E) X Y =
        tensorμ (A.obj X) (B.obj X) (A.obj Y) (B.obj Y) ≫ (μ A X Y ⊗ₘ μ B X Y) := fun X Y => by
      rw [comp_μ]
      simp
    rw [hμ, hμ]
    change (tensorμ _ _ _ _ ≫ (μ A X Y ⊗ₘ μ B X Y)) ≫
      (A.map (β_ X Y).hom ⊗ₘ B.map (β_ X Y).hom) = _
    rw [Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided,
      Functor.LaxBraided.braided, ← tensorHom_comp_tensorHom, ← Category.assoc,
      tensorμ_comp_tensorHom_braiding (h X Y), Category.assoc]
    rfl

/-- The ordered tensor product of braided functors whose images centralise each other is
braided. -/
@[instance_reducible]
def orderedBraided : ∀ {m : ℕ} (A : Fin m → D ⥤ E) [∀ i, (A i).Braided]
    (_ : ∀ i j, i ≠ j → ∀ X Y, Centralize ((A i).obj X) ((A j).obj Y)), (orderedFunctor A).Braided
  | 0, _, _, _ => Functor.constUnitBraided D
  | _ + 1, A, _, h =>
    let _ := orderedBraided (fun i => A i.succ) fun _ _ hij =>
      h _ _ fun e => hij (Fin.succ_injective _ e)
    tensorBraided (A 0) (orderedFunctor fun i => A i.succ) fun X Y =>
      centralize_orderedTensor fun i => h _ _ (Fin.succ_ne_zero i).symm X Y

end Ordered

variable {k : Type v} [Field k] {m n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear

/-- Every product of the categories of regions, in any order, is the completion of their linear
product under finite direct sums, with its braiding, its twist and its functors of the factors. -/
theorem exists_equivalence_piDeligne [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
    (σ : Fin m ≃ Fin n) (R : RegionProduct k fun a => θ (σ a)) :
    ∃ (G : PiDeligne k C ⥤ R.carrier) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
      G.IsEquivalence ∧
      (∀ a, Nonempty ((PiLinearProduct.place (k := k) (σ a) ⋙ Mat_.embedding _) ⋙ G ≅ R.slot a)) ∧
      ∀ Z, G.map ((Mat_.twist (PiLinearProduct.piTwist θ)).hom.app Z) =
        R.twist.hom.app (G.obj Z) := by
  have := R.hasFiniteBiproducts
  let _ := R.slotBraided
  let A : ∀ a, (∀ i, C i) ⥤ R.carrier := fun a => Pi.eval C (σ a) ⋙ R.slot a
  let _ : (orderedFunctor A).Braided := orderedBraided A fun a b hab X Y =>
    R.braiding_slot a b hab (X (σ a)) (Y (σ b))
  have hR : ∀ X Y : ∀ i, C i, ∃ e : (⨂[k] i, (X i ⟶ Y i)) ≃ₗ[k]
      ((orderedFunctor A).obj X ⟶ (orderedFunctor A).obj Y),
      ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = (orderedFunctor A).map f := fun X Y => by
    obtain ⟨e, he⟩ := R.exists_homEquiv (fun a => X (σ a)) fun a => Y (σ a)
    refine ⟨(PiTensorProduct.reindex k (fun i => X i ⟶ Y i) σ.symm).trans e, fun f => ?_⟩
    exact (congrArg e (reindex_tprod σ.symm f)).trans (he fun a => f (σ a))
  have hH : ∀ X Y : ∀ i, C i, ∃ e : (⨂[k] i, (X i ⟶ Y i)) →ₗ[k]
      ((orderedFunctor A).obj X ⟶ (orderedFunctor A).obj Y),
      ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = (orderedFunctor A).map f := fun X Y => by
    obtain ⟨e, he⟩ := hR X Y
    exact ⟨e.toLinearMap, he⟩
  let J := multilinearLift hH
  let _ : J.Monoidal := multilinearLiftMonoidal hH
  let _ : J.Braided := multilinearLiftBraided hH
  have hJ : ∀ p q, Function.Bijective (J.map : (p ⟶ q) → _) := fun p q => by
    obtain ⟨e, he⟩ := hR p.obj q.obj
    exact bijective_multilinearLift_map hH e he
  have : J.Full := ⟨fun {p q} => (hJ p q).2⟩
  have : J.Faithful := ⟨fun {p q} _ _ h => (hJ p q).1 h⟩
  obtain ⟨G, hG, hG', hG'', hE, ⟨i⟩, ht⟩ := exists_completionEquivalence_iso (k := k) J fun Z => by
    obtain ⟨l, X, b, hb, hZ⟩ := R.exists_biproduct Z
    obtain ⟨Y, rfl⟩ : ∃ Y : Fin l → ∀ i, C i, (fun c a => Y c (σ a)) = X :=
      ⟨fun c => Equiv.piCongrLeft C σ (X c), funext fun c => funext fun a =>
        Equiv.piCongrLeft_apply_apply C σ (X c) a⟩
    exact ⟨l, fun a => ⟨Y a⟩, b, hb, hZ⟩
  refine ⟨G, hG, hG', hG'', hE, fun a => ⟨?_⟩, ht fun p => ?_⟩
  · have hne {b} (hb : b ≠ a) : σ a ≠ σ b := σ.injective.ne hb.symm
    let j : PiLinearProduct.place (k := k) (σ a) ⋙ J ≅ R.slot a := NatIso.ofComponents
      (fun X => collapseIso a _ ((R.slot a).mapIso ((PiLinearProduct.slotSelfIso (σ a)).app X))
        fun b hb => (R.slot b).mapIso ((PiLinearProduct.slotNeIso (hne hb)).app X) ≪≫
          (Functor.Monoidal.εIso (R.slot b)).symm) fun {X Y} f => by
        refine (congrArg (· ≫ _) (multilinearLift_map_homMk hH _)).trans ?_
        refine collapseIso_naturality a _ _ _ _ _ ((R.slot a).map f) ?_ fun b hb => ?_
        · exact ((R.slot a).map_comp _ _).symm.trans ((congrArg (R.slot a).map
            ((PiLinearProduct.slotSelfIso (σ a)).hom.naturality f)).trans ((R.slot a).map_comp _ _))
        · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
          exact ((R.slot b).map_comp _ _).symm.trans (congrArg (R.slot b).map
            (((PiLinearProduct.slotNeIso (hne hb)).hom.naturality f).trans (Category.comp_id _)))
    exact Functor.isoWhiskerLeft (PiLinearProduct.place (σ a)) i ≪≫ j
  · refine (multilinearLift_map_homMk hH _).trans ((congrArg orderedTensorHom
      (funext fun a => (R.twist_slot a (p.obj (σ a))).symm)).trans ?_)
    exact (twist_orderedTensor R.isTwist fun a b hab => R.braiding_slot a b hab _ _).symm

/-- **The product of the categories of regions is unique**, and the order of the regions is no
choice: between any two there is a linear braided equivalence that carries the functors of the
factors and the twist of one to those of the other. -/
theorem exists_braidedEquivalence (σ : Fin m ≃ Fin n) (R : RegionProduct k θ)
    (R' : RegionProduct k fun a => θ (σ a)) :
    ∃ (F : R.carrier ⥤ R'.carrier) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      F.IsEquivalence ∧ (∀ a, Nonempty (R.slot (σ a) ⋙ F ≅ R'.slot a)) ∧
        ∀ Z, F.map (R.twist.hom.app Z) = R'.twist.hom.app (F.obj Z) := by
  have := R.monoidalPreadditive_regions
  have := R.monoidalLinear_regions
  obtain ⟨G, _, _, _, _, i, hG⟩ := exists_equivalence_piDeligne (Equiv.refl _) R
  obtain ⟨G', _, _, _, _, i', hG'⟩ := exists_equivalence_piDeligne σ R'
  let e := G.asEquivalence
  let _ : e.functor.Braided := ‹G.Braided›
  have : e.functor.Additive := ‹G.Additive›
  have : e.functor.Linear k := ‹G.Linear k›
  let _ := inverseBraided e
  have ht : PreservesTwist e.functor (Mat_.twist (PiLinearProduct.piTwist θ)) R.twist := hG
  have ht' : PreservesTwist G' (Mat_.twist (PiLinearProduct.piTwist θ)) R'.twist := hG'
  refine ⟨e.inverse ⋙ G', inferInstance, inferInstance, inferInstance, inferInstance, fun a => ?_,
    (ht.inverse e).comp ht'⟩
  obtain ⟨j⟩ := i (σ a)
  obtain ⟨j'⟩ := i' a
  exact ⟨(Functor.isoWhiskerRight j.symm (e.inverse ⋙ G') :) ≪≫
    (Functor.isoWhiskerLeft (PiLinearProduct.place (σ a) ⋙ Mat_.embedding _)
      (Functor.isoWhiskerRight e.unitIso.symm G') :) ≪≫ j'⟩

end FurtherTheory.RTDefect

end
