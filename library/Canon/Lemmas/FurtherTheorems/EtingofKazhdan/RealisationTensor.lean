/-
Lie bialgebras from strong realisations.
-/
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Realisation

/-!
# Lie bialgebras from strong realisations

A realisation of a symmetric monoidal category by modules is strong if the module of a tensor
product is the tensor product of the modules.  Such a realisation turns Lie bialgebras into Lie
bialgebras.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Realisation.tensorMap`: the comparison of tensor products.

## Main results

* `FurtherTheorems.EtingofKazhdan.Realisation.exists_lieBialgebra`: the Lie bialgebra, with the
  opposite cobracket.
-/

universe v u w t

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace FurtherTheorems.EtingofKazhdan.Realisation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {K : Type t} [CommRing K] (E : Realisation.{v, u, w, t} C K) {X Y Z X' : C}

/-- The map from the tensor product of the modules to the module of the tensor product. -/
noncomputable def tensorMap (X Y : C) : E.obj X ⊗[K] E.obj Y →ₗ[K] E.obj (X ⊗ Y) :=
  TensorProduct.lift E.pair

@[simp]
theorem tensorMap_tmul (x : E.obj X) (y : E.obj Y) : E.tensorMap X Y (x ⊗ₜ y) = E.pair x y :=
  TensorProduct.lift.tmul x y

/-- The comparison of tensor products respects the exchange of the factors. -/
theorem map_braiding_tensorMap (t : E.obj X ⊗[K] E.obj Y) :
    E.map (β_ X Y).hom (E.tensorMap X Y t) = E.tensorMap Y X (TensorProduct.comm K _ _ t) := by
  refine LinearMap.congr_fun (f := E.map (β_ X Y).hom ∘ₗ E.tensorMap X Y)
    (g := E.tensorMap Y X ∘ₗ (TensorProduct.comm K _ _).toLinearMap)
    (TensorProduct.ext' fun x y => ?_) t
  simp

/-- The comparison of tensor products respects maps of the second factor. -/
theorem map_whiskerLeft_tensorMap (f : X ⟶ Y) (t : E.obj Z ⊗[K] E.obj X) :
    E.map (Z ◁ f) (E.tensorMap Z X t) = E.tensorMap Z Y ((E.map f).lTensor _ t) := by
  refine LinearMap.congr_fun (f := E.map (Z ◁ f) ∘ₗ E.tensorMap Z X)
    (g := E.tensorMap Z Y ∘ₗ (E.map f).lTensor _) (TensorProduct.ext' fun x y => ?_) t
  simp

/-- The comparison of tensor products respects maps of the first factor. -/
theorem map_whiskerRight_tensorMap (f : X ⟶ Y) (t : E.obj X ⊗[K] E.obj Z) :
    E.map (f ▷ Z) (E.tensorMap X Z t) = E.tensorMap Y Z ((E.map f).rTensor _ t) := by
  refine LinearMap.congr_fun (f := E.map (f ▷ Z) ∘ₗ E.tensorMap X Z)
    (g := E.tensorMap Y Z ∘ₗ (E.map f).rTensor _) (TensorProduct.ext' fun x y => ?_) t
  simp

/-- The comparison of triple tensor products respects the associator. -/
theorem map_associator_tensorMap (t : (E.obj X ⊗[K] E.obj Y) ⊗[K] E.obj Z) :
    E.map (α_ X Y Z).hom (E.tensorMap _ _ ((E.tensorMap X Y).rTensor _ t)) =
      E.tensorMap _ _ ((E.tensorMap Y Z).lTensor _ (TensorProduct.assoc K _ _ _ t)) := by
  refine LinearMap.congr_fun
    (f := E.map (α_ X Y Z).hom ∘ₗ E.tensorMap _ _ ∘ₗ (E.tensorMap X Y).rTensor _)
    (g := E.tensorMap _ _ ∘ₗ (E.tensorMap Y Z).lTensor _ ∘ₗ
      (TensorProduct.assoc K _ _ _).toLinearMap) (TensorProduct.ext_threefold fun x y z => ?_) t
  simp

/-- The comparison of triple tensor products respects the exchange of the first two factors. -/
theorem map_swapLeft_tensorMap (t : E.obj X ⊗[K] (E.obj Y ⊗[K] E.obj Z)) :
    E.map (swapLeft X Y Z) (E.tensorMap _ _ ((E.tensorMap Y Z).lTensor _ t)) =
      E.tensorMap _ _ ((E.tensorMap X Z).lTensor _ (TensorProduct.assoc K _ _ _
        ((TensorProduct.comm K _ _).toLinearMap.rTensor _
          ((TensorProduct.assoc K _ _ _).symm t)))) := by
  refine LinearMap.congr_fun
    (f := E.map (swapLeft X Y Z) ∘ₗ E.tensorMap _ _ ∘ₗ (E.tensorMap Y Z).lTensor _)
    (g := E.tensorMap _ _ ∘ₗ (E.tensorMap X Z).lTensor _ ∘ₗ
      (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
        (TensorProduct.comm K _ _).toLinearMap.rTensor _ ∘ₗ
          (TensorProduct.assoc K _ _ _).symm.toLinearMap)
    (TensorProduct.ext_threefold' fun x y z => ?_) t
  simp

section Lie

variable [Algebra ℚ K] {L : C} [LieBialgObj L]

/-- The comparison of tensor products respects the adjoint action. -/
theorem map_lie_tensorMap (x : E.obj L) (t : E.obj L ⊗[K] E.obj L) :
    E.map ((α_ L L L).inv ≫ LieBialgObj.bracket ▷ L + swapLeft L L L ≫ L ◁ LieBialgObj.bracket)
      (E.pair x (E.tensorMap L L t)) = E.tensorMap L L ⁅x, t⁆ := by
  refine LinearMap.congr_fun
    (f := E.map ((α_ L L L).inv ≫ LieBialgObj.bracket ▷ L +
      swapLeft L L L ≫ L ◁ LieBialgObj.bracket) ∘ₗ E.pair x ∘ₗ E.tensorMap L L)
    (g := E.tensorMap L L ∘ₗ (LieModule.toEnd K (E.obj L) (E.obj L ⊗[K] E.obj L) x))
    (TensorProduct.ext' fun a b => ?_) t
  simp [lie_def]

variable (L) in
/-- A strong realisation turns a Lie bialgebra into a Lie bialgebra.  Here it is given the opposite
cobracket. -/
theorem exists_lieBialgebra (hE : ∀ X Y : C, Function.Bijective (E.tensorMap X Y)) :
    ∃ B : LieBialgebra K (E.obj L),
      ∀ x, E.tensorMap L L (B.cobracket x) = -E.map LieBialgObj.cobracket x := by
  let e := LinearEquiv.ofBijective (E.tensorMap L L) (hE L L)
  obtain ⟨d, hd⟩ : ∃ d : E.obj L →ₗ[K] E.obj L ⊗[K] E.obj L,
      ∀ x, E.tensorMap L L (d x) = -E.map LieBialgObj.cobracket x :=
    ⟨e.symm.toLinearMap ∘ₗ (-E.map LieBialgObj.cobracket), fun x => e.apply_symm_apply _⟩
  have hd' : E.tensorMap L L ∘ₗ d = -E.map LieBialgObj.cobracket := LinearMap.ext hd
  have h3 : Function.Injective fun t : E.obj L ⊗[K] (E.obj L ⊗[K] E.obj L) =>
      E.tensorMap L (L ⊗ L) ((E.tensorMap L L).lTensor _ t) :=
    (hE L (L ⊗ L)).1.comp (e.lTensor (E.obj L)).injective
  refine ⟨{ cobracket := d, cobracket_mem_span := fun x => ?_, coJacobi := ?_, cocycle := ?_ }, hd⟩
  · have h1 : TensorProduct.comm K _ _ (d x) = -d x := by
      refine (hE L L).1 ?_
      rw [← map_braiding_tensorMap, hd, _root_.map_neg, _root_.map_neg, hd, ← E.map_comp,
        LieBialgObj.cobracket_symm, E.map_neg]
    have h2 : d x = algebraMap ℚ K 2⁻¹ • (d x - TensorProduct.comm K _ _ (d x)) := by
      have h : algebraMap ℚ K 2⁻¹ * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
      rw [h1, sub_neg_eq_add, ← two_smul K, smul_smul, h, one_smul]
    rw [h2]
    refine Submodule.smul_mem _ _ ?_
    generalize d x = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact Submodule.subset_span ⟨a, b, by simp⟩
    | add s t hs ht =>
      rw [_root_.map_add, add_sub_add_comm]
      exact add_mem hs ht
  · have hl : ∀ t, (E.tensorMap L L).lTensor (E.obj L) (d.lTensor (E.obj L) t) =
        -(E.map LieBialgObj.cobracket).lTensor (E.obj L) t := fun t => by
      rw [← LinearMap.lTensor_comp_apply, hd', LinearMap.lTensor_neg, LinearMap.neg_apply]
    have hr : ∀ t, (E.tensorMap L L).rTensor (E.obj L) (d.rTensor (E.obj L) t) =
        -(E.map LieBialgObj.cobracket).rTensor (E.obj L) t := fun t => by
      rw [← LinearMap.rTensor_comp_apply, hd', LinearMap.rTensor_neg, LinearMap.neg_apply]
    refine LinearMap.ext fun x => h3 ?_
    have h := congrArg (fun f => E.map f x) (LieBialgObj.coleibniz (L := L))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, _root_.map_add, LinearEquiv.coe_coe]
    rw [← map_swapLeft_tensorMap, ← map_associator_tensorMap, hl, hr]
    simp only [_root_.map_neg, ← map_whiskerLeft_tensorMap, ← map_whiskerRight_tensorMap, hd,
      neg_neg]
    simpa only [E.map_comp, E.map_add] using h
  · refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => (hE L L).1 ?_)
    have h := congrArg (fun f => E.map f (E.pair x y)) (LieBialgObj.cocycle (L := L))
    change E.tensorMap L L (⁅x, d y⁆ - ⁅y, d x⁆ - d ⁅x, y⁆) = E.tensorMap L L 0
    rw [_root_.map_sub, _root_.map_sub, ← map_lie_tensorMap, ← map_lie_tensorMap, hd, hd, hd,
      _root_.map_neg, _root_.map_neg, _root_.map_neg, _root_.map_neg, _root_.map_zero, lie_def,
      ← E.map_comp, h, Preadditive.sub_comp, Category.id_comp, E.map_sub, E.map_comp (L ◁ _),
      E.map_whiskerLeft, E.map_comp (β_ L L).hom, E.map_braiding, E.map_comp (L ◁ _),
      E.map_whiskerLeft]
    abel

end Lie

end FurtherTheorems.EtingofKazhdan.Realisation
