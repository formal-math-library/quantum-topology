import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SheafTensor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Twist

/-!
# Functors that commute with tensor products

The tensor product of a presheaf with a sheaf commutes with tensor products, with inverse images and
with twists by units. The isomorphisms are natural in the presheaf.

## Main definitions

* `WebsterWilliamson.tensorTwistIso P u`: the tensor product with a twist.

## Main results

* `WebsterWilliamson.map_comp_sheafTensorComm`, `WebsterWilliamson.map_comp_pulledTensorIso`,
  `WebsterWilliamson.map_comp_tensorTwistIso`: the isomorphisms are natural.
* `WebsterWilliamson.tensorTwistMap_tensorSection`: the value of `tensorTwistIso P u` at the tensor
  product of two sections.
-/

open CategoryTheory MonoidalCategory Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

section Sites

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {R : Type}
  [CommRing R]

/-- The isomorphism of tensor products with two presheaves is natural in the second presheaf. -/
theorem map_comp_sheafTensorComm (Q : Cᵒᵖ ⥤ ModuleCat.{0} R) {P P' : Cᵒᵖ ⥤ ModuleCat.{0} R}
    (f : P ⟶ P') (N : Sheaf J (ModuleCat.{0} R)) :
    ((sheafTensor J R).map f).app (((sheafTensor J R).obj Q).obj N) ≫
        (sheafTensorComm J Q P').hom.app N =
      (sheafTensorComm J Q P).hom.app N ≫
        ((sheafTensor J R).obj Q).map (((sheafTensor J R).map f).app N) := by
  refine sheafTensor_hom_ext₂ fun X q p n ↦ ?_
  have h₁ := sheafTensor_map_tensorSection (N := ((sheafTensor J R).obj Q).obj N) f p
    (tensorSection N q n)
  have h₂ := sheafTensorComm_tensorSection (J := J) (N := N) q (f.app X p) n
  have h₃ := sheafTensorComm_tensorSection (J := J) (N := N) q p n
  have h₄ := sheafTensor_obj_map_tensorSection (((sheafTensor J R).map f).app N) q
    (tensorSection N p n)
  have h₅ := congrArg (tensorSection _ q) (sheafTensor_map_tensorSection (N := N) f p n)
  exact (congrArg (((sheafTensorComm J Q P').hom.app N).hom.app X) h₁).trans
    (h₂.trans ((h₄.trans h₅).symm.trans (congrArg ((((sheafTensor J R).obj Q).map
      (((sheafTensor J R).map f).app N)).hom.app X) h₃.symm)))

/-- The inverse image of a tensor product is natural in the presheaf. -/
theorem map_comp_pulledTensorIso (s : C ⥤ D) [s.IsContinuous J K] [s.IsCocontinuous J K]
    {P P' : Dᵒᵖ ⥤ ModuleCat.{0} R} (f : P ⟶ P') (N : Sheaf K (ModuleCat.{0} R)) :
    ((sheafTensor J R).map (Functor.whiskerLeft s.op f)).app
        ((s.sheafPushforwardContinuous _ J K).obj N) ≫ (pulledTensorIso J K s P').hom.app N =
      (pulledTensorIso J K s P).hom.app N ≫
        (s.sheafPushforwardContinuous _ J K).map (((sheafTensor K R).map f).app N) :=
  (s.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} R) J K).hom.naturality
    (f ▷ N.obj)

end Sites

section Twist

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {P P' : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R}
  {N N' : WeilSheaf S F R} (u : Rˣ)

/-- Twists preserve the maps that become isomorphisms of sheaves. -/
theorem W_presheafTwist_map {f : P ⟶ P'} (hf : (etaleTopology S F).W f) :
    (etaleTopology S F).W ((presheafTwist S F u).map f) := by
  have := ((etaleTopology S F).W_iff f).1 hf
  exact ((etaleTopology S F).W_iff _).2 ((NatIso.isIso_map_iff (sheafifyTwistIso u) f).2
    (inferInstanceAs (IsIso ((unitTwist S F u).map _))))

theorem map_unitTwist_tensorSection {X Y : (Chart S F)ᵒᵖ} (f : X ⟶ Y) (p : P.obj X)
    (n : N.obj.obj X) : tensorSection N (P.map f p) (((unitTwist S F u).obj N).obj.map f n) =
      ((unitTwist S F u).obj (((sheafTensor (etaleTopology S F) R).obj P).obj N)).obj.map f
        (tensorSection N p n) :=
  (LinearMap.map_smul _ ((u ^ f.unop.power : Rˣ) : R) (N.obj.map f n)).trans
    (congrArg (u ^ f.unop.power • ·) (map_tensorSection (N := N) f p n).symm)

variable (P N) in
/-- The map from the tensor product with a twist to the twist of the tensor product. -/
def tensorTwistMap : ((sheafTensor (etaleTopology S F) R).obj P).obj ((unitTwist S F u).obj N) ⟶
    (unitTwist S F u).obj (((sheafTensor (etaleTopology S F) R).obj P).obj N) :=
  sheafTensorDesc (fun _ ↦ tensorSection N) (map_unitTwist_tensorSection (N := N) u)

theorem tensorTwistMap_tensorSection {X : (Chart S F)ᵒᵖ} (p : P.obj X) (n : N.obj.obj X) :
    (tensorTwistMap P N u).hom.app X (tensorSection ((unitTwist S F u).obj N) p n) =
      tensorSection N p n :=
  sheafTensorDesc_tensorSection (N := (unitTwist S F u).obj N)
    (N' := (unitTwist S F u).obj (((sheafTensor (etaleTopology S F) R).obj P).obj N))
    (fun _ ↦ tensorSection N) (map_unitTwist_tensorSection (N := N) u) p n

instance : IsIso (tensorTwistMap P N u) := by
  let J := etaleTopology S F
  let i : P ⊗ unitTwistPresheaf u N.obj ≅ unitTwistPresheaf u (P ⊗ N.obj) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ ModuleCat.hom_ext (TensorProduct.ext'
      fun p n ↦ TensorProduct.tmul_smul (R := R) (M := P.obj Y) (N := N.obj.obj Y)
        ((u ^ f.unop.power : Rˣ) : R) (P.map f p) (N.obj.map f n))
  have h : toSheafify J (P ⊗ unitTwistPresheaf u N.obj) ≫ (tensorTwistMap P N u).hom =
      i.hom ≫ (presheafTwist S F u).map (toSheafify _ (P ⊗ N.obj)) :=
    (toSheafify_sheafifyLift J _ ((unitTwist S F u).obj
      (((sheafTensor J R).obj P).obj N)).property).trans
        (NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (TensorProduct.ext' fun p n ↦ rfl)))
  have hW := J.W.comp_mem i.hom _ (MorphismProperty.of_isIso _ _)
    (W_presheafTwist_map u (J.W_toSheafify (P ⊗ N.obj)))
  rw [← h] at hW
  exact (J.W_sheafToPresheaf_map_iff_isIso _).1
    (MorphismProperty.of_precomp _ _ _ (J.W_toSheafify _) hW)

variable (P) in
/-- The tensor product with a twist of a sheaf is the twist of the tensor product. -/
def tensorTwistIso : unitTwist S F u ⋙ (sheafTensor (etaleTopology S F) R).obj P ≅
    (sheafTensor (etaleTopology S F) R).obj P ⋙ unitTwist S F u :=
  NatIso.ofComponents (fun N ↦ asIso (tensorTwistMap P N u)) fun {N N'} g ↦
    sheafTensor_hom_ext fun X p n ↦ by
      have h₁ := sheafTensor_obj_map_tensorSection ((unitTwist S F u).map g) p n
      have h₂ := sheafTensor_obj_map_tensorSection g p n
      exact (congrArg ((tensorTwistMap P N' u).hom.app X) h₁).trans
        ((tensorTwistMap_tensorSection u p (g.hom.app X n)).trans (h₂.symm.trans
          (congrArg ((((sheafTensor _ R).obj P).map g).hom.app X)
            (tensorTwistMap_tensorSection (N := N) u p n).symm)))

/-- The isomorphism is natural in the presheaf. -/
theorem map_comp_tensorTwistIso (f : P ⟶ P') :
    ((sheafTensor (etaleTopology S F) R).map f).app ((unitTwist S F u).obj N) ≫
        (tensorTwistIso P' u).hom.app N =
      (tensorTwistIso P u).hom.app N ≫
        (unitTwist S F u).map (((sheafTensor (etaleTopology S F) R).map f).app N) :=
  sheafTensor_hom_ext fun X p n ↦ by
    have h₁ := sheafTensor_map_tensorSection (N := (unitTwist S F u).obj N) f p n
    have h₂ := sheafTensor_map_tensorSection (N := N) f p n
    exact (congrArg ((tensorTwistMap P' N u).hom.app X) h₁).trans
      ((tensorTwistMap_tensorSection (N := N) u (f.app X p) n).trans (h₂.symm.trans
        (congrArg ((((sheafTensor _ R).map f).app N).hom.app X)
          (tensorTwistMap_tensorSection (N := N) u p n).symm)))

end Twist

end WebsterWilliamson
