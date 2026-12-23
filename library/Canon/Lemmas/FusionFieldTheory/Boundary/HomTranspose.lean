/-
Whiskering as a linear functor between categories of bimodule functors, and linear functors with
round trips that are isomorphisms on objects.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.SimpleBasis
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint

/-!
# Functors between categories of bimodule functors

Whiskering by a bimodule functor is a linear functor between categories of bimodule functors on
composites. Two linear functors between categories with regular morphisms whose round trips are
isomorphisms on objects are equivalences; so transposition along an adjunction of bimodule
categories is one.

## Main results

* `FusionFieldTheory.Boundary.exists_inducedHomFunctor`: whiskering as a functor.
* `FusionFieldTheory.Boundary.isEquivalence_of_obj_iso`: linear functors with round trips that
  are isomorphisms on objects.
-/

open CategoryTheory CategoryTheory.Limits Module TensorCat TensorCat.FinBimodCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

universe w w₁ v₁ u₁ u v u' v'

section Induced

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A B} {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- **Whiskering as a functor.** The functors induced on two composites by bimodule functors
`M ⟶ M'` and a fixed `G : N ⟶ N'` form an additive linear functor. -/
theorem exists_inducedHomFunctor (c : Composite M N P) (c' : Composite M' N' P') (G : N ⟶ N') :
    ∃ Φ : (M ⟶ M') ⥤ (P ⟶ P'),
      Φ.Additive ∧ Φ.Linear k ∧ ∀ F, c.IsInduced c' F G (Φ.obj F) := by
  choose H e he using fun F : M ⟶ M' ↦ c.isRelativeDeligneProduct.exists_isInducedFunctor
    P'.isFiniteAbelian.abelian c.isBimoduleBalanced c'.isBimoduleBalanced
    (fun a ↦ P.leftAction_bilinear.1 a) (fun x ↦ P.rightAction_bilinear.1 x)
    (fun a ↦ P'.leftAction_bilinear.1 a) (fun x ↦ P'.rightAction_bilinear.1 x) F G
  choose γ hγ using fun (F F' : M ⟶ M') (α : F ⟶ F') ↦
    Composite.IsInducedIso.exists_hom (c := c) (c' := c') (he F) (he F') α (𝟙 G)
  let at' : ∀ {F F' : M ⟶ M'} (_ : H F ⟶ H F') (m : M.carrier) (n : N.carrier),
      (H F).toFunctor.obj ((c.functor.functor.obj m).obj n) ⟶
        (H F').toFunctor.obj ((c.functor.functor.obj m).obj n) :=
    fun x m n ↦ x.1.app ((c.functor.functor.obj m).obj n)
  -- the value of the induced transformation at a pure tensor
  have hv : ∀ {F F' : M ⟶ M'} (α : F ⟶ F') (m : M.carrier) (n : N.carrier),
      at' (γ F F' α) m n ≫ (e F' m n).hom =
        (e F m n).hom ≫ (c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) := by
    intro F F' α m n
    have h := hγ F F' α m n
    have h1 : (c'.functor.functor.obj (F'.toFunctor.obj m)).map ((𝟙 G : G ⟶ G).1.app n) = 𝟙 _ :=
      ((c'.functor.functor.obj (F'.toFunctor.obj m)).map_id _)
    rw [h1, Category.comp_id] at h
    exact h
  have hext : ∀ {F F' : M ⟶ M'} {x y : H F ⟶ H F'},
      (∀ m n, at' x m n = at' y m n) → x = y := fun {F F' x y} h ↦
    BimoduleFunctor.hom_ext (c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
      (H F).isRightExactLinear (H F').isRightExactLinear h)
  let Φ : (M ⟶ M') ⥤ (P ⟶ P') :=
    { obj := H
      map := fun {F F'} α ↦ γ F F' α
      map_id := fun F ↦ hext fun m n ↦ (cancel_mono (e F m n).hom).1 <| by
        rw [hv]
        change _ ≫ (c'.functor.functor.map (𝟙 _)).app _ = 𝟙 _ ≫ _
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
        exact Category.comp_id _
      map_comp := fun {F F' F''} α β ↦ hext fun m n ↦ (cancel_mono (e F'' m n).hom).1 <| by
        rw [hv]
        change _ ≫ (c'.functor.functor.map (α.1.app m ≫ β.1.app m)).app _ =
          (at' (γ F F' α) m n ≫ at' (γ F' F'' β) m n) ≫ _
        rw [Category.assoc, hv, ← Category.assoc, hv, Category.assoc, Functor.map_comp,
          NatTrans.comp_app] }
  have hadd : ∀ n : N'.carrier, (c'.functor.functor.flip.obj n).Additive := fun n ↦
    (c'.functor.isRightExactBilinear.2 n).1
  have hlin : ∀ n : N'.carrier, (c'.functor.functor.flip.obj n).Linear k := fun n ↦
    (c'.functor.isRightExactBilinear.2 n).2.1
  refine ⟨Φ, ⟨fun {F F' α β} ↦ hext fun m n ↦ (cancel_mono (e F' m n).hom).1 ?_⟩,
    ⟨fun {F F'} α r ↦ hext fun m n ↦ (cancel_mono (e F' m n).hom).1 ?_⟩, fun F ↦ ⟨e F, he F⟩⟩
  · change at' (γ F F' (α + β)) m n ≫ _ = (at' (γ F F' α) m n + at' (γ F F' β) m n) ≫ _
    rw [Preadditive.add_comp, hv, hv, hv, ← Preadditive.comp_add]
    exact congrArg _ ((c'.functor.functor.flip.obj (G.toFunctor.obj n)).map_add)
  · change at' (γ F F' (r • α)) m n ≫ _ = (r • at' (γ F F' α) m n) ≫ _
    rw [Linear.smul_comp, hv, hv, ← Linear.comp_smul]
    exact congrArg _ ((c'.functor.functor.flip.obj (G.toFunctor.obj n)).map_smul _ _)

end Induced

section RoundTrip

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- An additive functor out of an idempotent complete category with regular morphisms, with a
round trip that is an isomorphism on objects, is faithful. -/
theorem faithful_of_obj_iso [IsIdempotentComplete C]
    (hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) (F : C ⥤ D) [F.Additive]
    (G : D ⥤ C) [G.Additive] (h : ∀ X, Nonempty (G.obj (F.obj X) ≅ X)) : F.Faithful := by
  have h0 : ∀ {X Y : C} (f : X ⟶ Y), F.map f = 0 → f = 0 := by
    intro X Y f hf
    obtain ⟨g, hg⟩ := hreg f
    obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X (f ≫ g)
      (by rw [Category.assoc, reassoc_of% hg])
    have hfg : F.map (f ≫ g) = 0 := by rw [F.map_comp, hf, zero_comp]
    have hi : i ≫ f ≫ g = i := by rw [← hpi, reassoc_of% hip]
    have hZ : F.map (𝟙 Z) = 0 := by
      rw [← hip, ← hi, F.map_comp, F.map_comp, hfg, comp_zero, zero_comp]
    obtain ⟨j⟩ := h Z
    have hz : 𝟙 Z = 0 := by
      have h' : 𝟙 (G.obj (F.obj Z)) = 0 := by
        rw [← G.map_id, ← F.map_id, hZ, G.map_zero]
      rw [← j.inv_hom_id, ← Category.id_comp j.hom, h', zero_comp, comp_zero]
    have hp : p = 0 := by rw [← Category.comp_id p, hz, comp_zero]
    rw [← hg, ← Category.assoc, ← hpi, hp, zero_comp, zero_comp]
  exact ⟨fun {X Y a b} hab ↦ sub_eq_zero.1 (h0 _ (by rw [F.map_sub, hab, sub_self]))⟩

/-- Linear functors in both directions between idempotent complete categories with regular
morphisms and finite-dimensional spaces of morphisms are equivalences when both round trips are
isomorphisms on objects. -/
theorem isEquivalence_of_obj_iso [IsIdempotentComplete C] [IsIdempotentComplete D]
    (hC : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hD : ∀ {X Y : D} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (hfin' : ∀ X Y : D, Module.Finite k (X ⟶ Y))
    (F : C ⥤ D) [F.Additive] [F.Linear k] (G : D ⥤ C) [G.Additive] [G.Linear k]
    (hFG : ∀ X, Nonempty (G.obj (F.obj X) ≅ X)) (hGF : ∀ Y, Nonempty (F.obj (G.obj Y) ≅ Y)) :
    F.IsEquivalence := by
  have := faithful_of_obj_iso hC F G hFG
  have := faithful_of_obj_iso hD G F hGF
  have : F.EssSurj := ⟨fun Y ↦ ⟨G.obj Y, hGF Y⟩⟩
  have : F.Full := ⟨fun {X Y} ↦ by
    obtain ⟨i⟩ := hFG X
    obtain ⟨j⟩ := hFG Y
    have := hfin X Y
    have := hfin' (F.obj X) (F.obj Y)
    have := hfin (G.obj (F.obj X)) (G.obj (F.obj Y))
    have h₁ : finrank k (X ⟶ Y) ≤ finrank k (F.obj X ⟶ F.obj Y) :=
      LinearMap.finrank_le_finrank_of_injective (f := F.mapLinearMap k) F.map_injective
    have h₂ : finrank k (F.obj X ⟶ F.obj Y) ≤ finrank k (G.obj (F.obj X) ⟶ G.obj (F.obj Y)) :=
      LinearMap.finrank_le_finrank_of_injective (f := G.mapLinearMap k) G.map_injective
    have h₃ := (Linear.homCongr k i j).finrank_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.mapLinearMap k)
      (by omega)).1 F.map_injective⟩
  exact Functor.IsEquivalence.mk

end RoundTrip

end FusionFieldTheory.Boundary
