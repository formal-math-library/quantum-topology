import Canon.LanglandsSatake.Torus.FamilyConvolution
import Canon.Lemmas.CategoryTheory.TransportedProduct

/-!
# Coherence of the convolution of families of stalks

Convolution of families of stalks on the affine Grassmannian of a torus, with its associativity and
unit isomorphisms, is a monoidal structure: the pentagon and the triangle commute, as they do for
the tensor product of graded spaces.

## Main results

* `LanglandsSatake.Torus.convolutionAssociator_pentagon`: the pentagon.
* `LanglandsSatake.Torus.convolutionAssociator_triangle`: the triangle.
* `LanglandsSatake.Torus.convolutionAssociator_map`: a monoidal functor to the graded spaces carries
  tensor products to convolutions.
* `LanglandsSatake.Torus.summand_convolutionAssociator`: the associativity isomorphism on the stalks
  at three points.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.Torus

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The convolution of two maps, read on the tensor product of graded spaces. -/
theorem convolutionHom_eq {A A' B B' : Stalks k M} (f : A ⟶ A') (g : B ⟶ B') :
    convolutionHom f g =
      (convolutionIso A B).hom ≫ (f ⊗ₘ g) ≫ (convolutionIso A' B').inv := by
  rw [← convolutionIso_hom_natural_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The associativity isomorphism of convolution, read on the tensor product of graded spaces. -/
theorem convolutionAssociator_eq (A B C : Stalks k M) :
    (convolutionAssociator A B C).hom =
      (convolutionIso (convolution A B) C).hom ≫ (convolutionIso A B).hom ▷ C ≫
        (α_ A B C).hom ≫ A ◁ (convolutionIso B C).inv ≫
          (convolutionIso A (convolution B C)).inv := by
  rw [← reassoc_of% (convolutionAssociator_comp A B C), whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **The pentagon of convolution commutes.** -/
theorem convolutionAssociator_pentagon (A B C D : Stalks k M) :
    convolutionHom (convolutionAssociator A B C).hom (𝟙 D) ≫
        (convolutionAssociator A (convolution B C) D).hom ≫
          convolutionHom (𝟙 A) (convolutionAssociator B C D).hom =
      (convolutionAssociator (convolution A B) C D).hom ≫
        (convolutionAssociator A B (convolution C D)).hom :=
  TransportedProduct.pentagon convolution convolutionIso A B C D
    (fun A B C => (convolutionAssociator A B C).hom)
    convolutionHom convolutionHom_eq convolutionAssociator_eq

/-- **The triangle of convolution commutes.** -/
theorem convolutionAssociator_triangle (A B : Stalks k M) :
    (convolutionAssociator A (𝟙_ (Stalks k M)) B).hom ≫
        convolutionHom (𝟙 A) (convolutionLeftUnitor B).hom =
      convolutionHom (convolutionRightUnitor A).hom (𝟙 B) := by
  have h := TransportedProduct.triangle convolution convolutionIso A B
    (convolutionAssociator A (𝟙_ (Stalks k M)) B).hom (convolutionAssociator_eq _ _ _)
  have hl : convolutionHom (𝟙 A) (convolutionLeftUnitor B).hom =
      (convolutionIso A (convolution (𝟙_ (Stalks k M)) B)).hom ≫
        A ◁ (convolutionLeftUnitor B).hom ≫ (convolutionIso A B).inv := by
    rw [← convolutionIso_hom_natural_right_assoc, Iso.hom_inv_id, Category.comp_id]
  have hr : convolutionHom (convolutionRightUnitor A).hom (𝟙 B) =
      (convolutionIso (convolution A (𝟙_ (Stalks k M))) B).hom ≫
        (convolutionRightUnitor A).hom ▷ B ≫ (convolutionIso A B).inv := by
    rw [← convolutionIso_hom_natural_left_assoc, Iso.hom_inv_id, Category.comp_id]
  exact (congrArg _ hl).trans (h.trans hr.symm)

/-- A monoidal functor to the graded spaces carries the tensor product to convolution, with its
associativity isomorphism. -/
theorem convolutionAssociator_map {D : Type*} [Category* D] [MonoidalCategory D]
    (E : D ⥤ Stalks k M) [E.Monoidal] (X Y Z : D) :
    convolutionHom ((convolutionIso (E.obj X) (E.obj Y)).hom ≫ Functor.LaxMonoidal.μ E X Y)
          (𝟙 (E.obj Z)) ≫
        ((convolutionIso (E.obj (X ⊗ Y)) (E.obj Z)).hom ≫ Functor.LaxMonoidal.μ E (X ⊗ Y) Z) ≫
          E.map (α_ X Y Z).hom =
      (convolutionAssociator (E.obj X) (E.obj Y) (E.obj Z)).hom ≫
        convolutionHom (𝟙 (E.obj X))
            ((convolutionIso (E.obj Y) (E.obj Z)).hom ≫ Functor.LaxMonoidal.μ E Y Z) ≫
          (convolutionIso (E.obj X) (E.obj (Y ⊗ Z))).hom ≫ Functor.LaxMonoidal.μ E X (Y ⊗ Z) :=
  TransportedProduct.associator_map convolution convolutionIso E X Y Z _ _ _
    (convolutionAssociator_comp _ _ _) (convolutionIso_hom_natural_left _ _)
    (convolutionIso_hom_natural_right _ _)

open GradedObject.Monoidal

/-- The part `A a ⊗ B b` of the stalk of `A ⋆ B` at `y = a + b`. -/
def summand (A B : Stalks k M) (a b : TorusGrassmannianPoints k M)
    {y : TorusGrassmannianPoints k M} (h : a + b = y) : A a ⊗ B b ⟶ convolution A B y :=
  ιConvolution A B (TwistedPoints.ofPair a b) (TwistedPoints.basePoint_ofPair a b)
    (TwistedPoints.fibrePoint_ofPair a b) y ((TwistedPoints.convolutionMap_ofPair a b).trans h)

@[reassoc]
theorem summand_convolutionIso (A B : Stalks k M) (a b : TorusGrassmannianPoints k M)
    {y : TorusGrassmannianPoints k M} (h : a + b = y) :
    summand A B a b h ≫ (convolutionIso A B).hom y = ιTensorObj A B a b y h :=
  ι_convolutionIso_hom ..

set_option maxHeartbeats 800000 in
/-- The part of `(A ⋆ B) ⋆ C` at three points is that of the tensor product. -/
theorem summand_left_convolutionIso (A B C : Stalks k M)
    {a b c p y : TorusGrassmannianPoints k M} (hp : a + b = p) (h : p + c = y) :
    summand A B a b hp ▷ C c ≫ summand (convolution A B) C p c h ≫
        (convolutionIso (convolution A B) C).hom y ≫
          GradedObject.Monoidal.tensorHom (convolutionIso A B).hom (𝟙 C) y =
      ιTensorObj₃' A B C a b c y (by rw [hp, h]) := by
  rw [summand_convolutionIso_assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id,
    tensorHom_id, ← comp_whiskerRight_assoc, summand_convolutionIso]
  exact (ιTensorObj₃'_eq A B C a b c y _ p hp).symm

set_option maxHeartbeats 800000 in
/-- The part of `A ⋆ (B ⋆ C)` at three points is that of the tensor product. -/
theorem summand_right_convolutionIso (A B C : Stalks k M)
    {a b c q y : TorusGrassmannianPoints k M} (hq : b + c = q) (h : a + q = y) :
    A a ◁ summand B C b c hq ≫ summand A (convolution B C) a q h ≫
        (convolutionIso A (convolution B C)).hom y ≫
          GradedObject.Monoidal.tensorHom (𝟙 A) (convolutionIso B C).hom y =
      ιTensorObj₃ A B C a b c y (by rw [add_assoc, hq, h]) := by
  rw [summand_convolutionIso_assoc, ι_tensorHom, GradedObject.categoryOfGradedObjects_id,
    id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, summand_convolutionIso]
  exact (ιTensorObj₃_eq A B C a b c y _ q hq).symm

/-- **On the stalks at three points the associativity isomorphism moves the brackets.** -/
theorem summand_convolutionAssociator (A B C : Stalks k M)
    {a b c p q y : TorusGrassmannianPoints k M} (hp : a + b = p) (hq : b + c = q) (h : p + c = y)
    (h' : a + q = y) :
    summand A B a b hp ▷ C c ≫ summand (convolution A B) C p c h ≫
        (convolutionAssociator A B C).hom y =
      (α_ (A a) (B b) (C c)).hom ≫ A a ◁ summand B C b c hq ≫
        summand A (convolution B C) a q h' := by
  have : Mono ((convolutionIso A (convolution B C)).hom y ≫
      GradedObject.Monoidal.tensorHom (𝟙 A) (convolutionIso B C).hom y) :=
    ((GradedObject.eval y).mapIso (convolutionIso A (convolution B C) ≪≫
      (Iso.refl A ⊗ᵢ convolutionIso B C))).isIso_hom.mono_of_iso
  have key : (convolutionAssociator A B C).hom y ≫ (convolutionIso A (convolution B C)).hom y ≫
      GradedObject.Monoidal.tensorHom (𝟙 A) (convolutionIso B C).hom y =
        (convolutionIso (convolution A B) C).hom y ≫
          GradedObject.Monoidal.tensorHom (convolutionIso A B).hom (𝟙 C) y ≫
            (GradedObject.Monoidal.associator A B C).hom y :=
    congrFun (convolutionAssociator_comp A B C) y
  refine (cancel_mono ((convolutionIso A (convolution B C)).hom y ≫
    GradedObject.Monoidal.tensorHom (𝟙 A) (convolutionIso B C).hom y)).1 ?_
  have hl := (congrArg (· ≫ (GradedObject.Monoidal.associator A B C).hom y)
    (summand_left_convolutionIso A B C hp h)).trans
      (ιTensorObj₃'_associator_hom A B C a b c y (by rw [hp, h]))
  have hr := congrArg ((α_ (A a) (B b) (C c)).hom ≫ ·) (summand_right_convolutionIso A B C hq h')
  simp only [Category.assoc] at hl hr ⊢
  exact (congrArg (fun φ => summand A B a b hp ▷ C c ≫ summand (convolution A B) C p c h ≫ φ)
    key).trans (hl.trans hr.symm)

end LanglandsSatake.Torus

end
