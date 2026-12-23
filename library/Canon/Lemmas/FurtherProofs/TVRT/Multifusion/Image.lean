/-
Composites of the gadget over a semisimple tensor category with free bimodule categories.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Rigidity

/-!
# Composites with the gadget over a semisimple tensor category

The gadget of `FieldTheoryResults.Spherical.Gadget` is composed there with bimodule categories over fusion
categories. Here the unit object of the monoidal category need not be simple. The products of the
representations with the objects of the bimodule category are introduced, and compared with the
products at a generator.

* `FurtherProofs.TVRT.Multifusion.image`: the product of a representation with an object.
* `FurtherProofs.TVRT.Multifusion.isEquivalence_image`: products with a generator.
* `FurtherProofs.TVRT.Multifusion.imageIso`: products with the other objects.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable FieldTheoryResults.Spherical.Gadget
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [IsSemisimple C.carrier]
  {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} {hG : Detects G}
  {Z : FinBimodCat k C C}

attribute [local instance] abelianCarrier Rep.rightAction preservesFiniteColimits_tensorLeft

variable (c : Composite (bimodule f hG) Z (bimodule f hG)) (m : Z.carrier)
  [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence]

/-- The product of a representation with an object of the bimodule category. -/
@[reducible]
def image (X : Rep G f) (z : Z.carrier) : Rep G f :=
  (c.functor.functor.obj X).obj z

/-- The product with a fixed representation commutes with the right actions. -/
@[reducible]
def imageRightLinear (X : Rep G f) : (c.functor.functor.obj X).RightLinear C.carrier :=
  c.rightLinear X

attribute [local instance] imageRightLinear

/-- The product with a fixed representation, evaluated at a vertex. -/
@[reducible]
def value (X : Rep G f) (p : Vert n) : Z.carrier ⥤ C.carrier :=
  c.functor.functor.obj X ⋙ Rep.ev p

omit [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence] in
/-- The product with a generator is an equivalence of the gadget. -/
theorem isEquivalence_image : (c.functor.functor.flip.obj m).IsEquivalence :=
  isEquivalence_flip_obj_of_free c.isRelativeDeligneProduct
    (bimodule f hG).isFiniteAbelian.abelian (bimodule f hG).rightAction_bilinear
    Z.leftAction_bilinear m

/-- The product at an object is that at the generator, tensored. -/
def imageIso (X : Rep G f) (z : Z.carrier) :
    image c X z ≅ image c X m ⊙ᵣ (MonoidalRightAction.actionLeft C.carrier m).objPreimage z :=
  (c.functor.functor.obj X).mapIso (generatorIso m z).symm ≪≫
    (Functor.RightLinear.μᵣIso (C := C.carrier) (c.functor.functor.obj X) m _).symm

omit [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] in
/-- The comparison with the product at the generator is natural in the representation. -/
theorem imageIso_naturality {X Y : Rep G f} (φ : X ⟶ Y) (z : Z.carrier) :
    (c.functor.functor.map φ).app z ≫ (imageIso c m Y z).hom =
      (imageIso c m X z).hom ≫ (c.functor.functor.map φ).app m ⊵ᵣ
        (MonoidalRightAction.actionLeft C.carrier m).objPreimage z := by
  have h := c.isBimoduleBalanced.2.1 φ m
    ((MonoidalRightAction.actionLeft C.carrier m).objPreimage z)
  change (c.functor.functor.map φ).app z ≫
      (c.functor.functor.obj Y).map (generatorIso m z).inv ≫ δᵣ (c.functor.functor.obj Y) m _ =
    ((c.functor.functor.obj X).map (generatorIso m z).inv ≫
        δᵣ (c.functor.functor.obj X) m _) ≫ (c.functor.functor.map φ).app m ⊵ᵣ _
  rw [← NatTrans.naturality_assoc, h, Category.assoc]

omit [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] in
include m in
/-- Vanishing at a vertex is detected at the generator. -/
theorem isZero_image_of_generator {X : Rep G f} {p : Vert n}
    (h : IsZero ((image c X m).obj p)) (z : Z.carrier) : IsZero ((image c X z).obj p) :=
  ((tensorRight _).map_isZero h).of_iso ((Rep.ev p).mapIso (imageIso c m X z))

end

end FurtherProofs.TVRT.Multifusion
