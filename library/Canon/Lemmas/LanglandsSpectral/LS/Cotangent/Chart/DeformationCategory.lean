import Canon.Lemmas.DerivedGeometry.CotangentSpacePoint
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationMaps
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# The category of deformations of an object over algebras

For a category `B` over algebras and an object `A` of it over `K`, a deformation of `A` is an
object over a split square-zero extension `K ⊕ V` with an arrow to `A` over the augmentation.
A map of nerves `g` from `B` to the points of a prestack, over constant simplicial algebras, takes
the nerve of the deformations of `A` to the deformations of the point `g A`, over constant
simplicial modules.

## Main definitions

* `LanglandsSpectral.ObjectDeformation`, with `LanglandsSpectral.ObjectDeformation.forget`.
* `LanglandsSpectral.ObjectDeformation.classify`: the map to the deformations of the point.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry
open DerivedGeometry.Prestack (deformations)

namespace LanglandsSpectral

/-- A functor takes constant functors to constant functors. -/
theorem const_comp_whiskeringRight {J C D : Type*} [Category J] [Category C] [Category D]
    (F : C ⥤ D) :
    Functor.const J ⋙ (Functor.whiskeringRight J C D).obj F = F ⋙ Functor.const J :=
  CategoryTheory.Functor.ext
    (fun V => CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp)
    fun V V' f => by ext d; simp

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k) {B : Type (u + 1)} [Category.{u} B]
  (r : B ⥤ CommAlgCat.{u} k) (A : B)

/-- An object over a split square-zero extension of `K` with an arrow to `A` over the
augmentation. -/
structure ObjectDeformation where
  /-- The module of the extension. -/
  module : ModuleCat.{u} K
  /-- The object. -/
  obj : B
  /-- The arrow to `A`. -/
  hom : obj ⟶ A
  /-- The arrow lies over the augmentation. -/
  isHomLift : r.IsHomLift ((squareZeroFst K).app module) hom

namespace ObjectDeformation

variable {K r A}

/-- A map of deformations lies over a map of modules and commutes with the arrows to `A`. -/
@[ext]
structure Hom (x y : ObjectDeformation K r A) where
  /-- The map of modules. -/
  linear : x.module ⟶ y.module
  /-- The map of objects. -/
  map : x.obj ⟶ y.obj
  /-- It lies over the map of extensions. -/
  isHomLift : r.IsHomLift ((squareZeroOfModule K).map linear) map
  /-- It commutes with the arrows to `A`. -/
  comm : map ≫ y.hom = x.hom

instance : Category.{u} (ObjectDeformation K r A) where
  Hom := Hom
  id x :=
    { linear := 𝟙 _
      map := 𝟙 _
      isHomLift := by
        rw [CategoryTheory.Functor.map_id]
        have := x.isHomLift
        exact IsHomLift.id (IsHomLift.domain_eq r ((squareZeroFst K).app x.module) x.hom)
      comm := Category.id_comp _ }
  comp f g :=
    { linear := f.linear ≫ g.linear
      map := f.map ≫ g.map
      isHomLift := by
        have := f.isHomLift
        have := g.isHomLift
        rw [CategoryTheory.Functor.map_comp]
        infer_instance
      comm := by rw [Category.assoc, g.comm, f.comm] }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Maps of deformations are determined by their components. -/
@[ext]
theorem hom_ext {x y : ObjectDeformation K r A} {f g : x ⟶ y} (h₁ : f.linear = g.linear)
    (h₂ : f.map = g.map) : f = g :=
  Hom.ext h₁ h₂

variable (K r A)

/-- The module of a deformation. -/
@[simps]
def forget : ObjectDeformation K r A ⥤ ModuleCat.{u} K where
  obj x := x.module
  map f := f.linear

/-- The object of a deformation. -/
@[simps]
def toObject : ObjectDeformation K r A ⥤ B where
  obj x := x.obj
  map f := f.map

/-- The arrows to `A`. -/
@[simps]
def toBase : toObject K r A ⟶ (Functor.const _).obj A where
  app x := x.hom
  naturality _ _ f := f.comm.trans (Category.comp_id _).symm

/-- The algebras of deformations are the extensions by their modules. -/
theorem toObject_comp : toObject K r A ⋙ r = forget K r A ⋙ squareZeroOfModule K :=
  CategoryTheory.Functor.ext
    (fun x => @IsHomLift.domain_eq _ _ _ _ r _ _ _ _ ((squareZeroFst K).app x.module) x.hom
      x.isHomLift)
    fun x y f => by
      have := f.isHomLift
      exact IsHomLift.fac' r ((squareZeroOfModule K).map f.linear) f.map

/-- Constant objects are carried to constant objects. -/
theorem const_comp_whiskering :
    toObject K r A ⋙ r ⋙ Functor.const SimplexCategoryᵒᵖ =
      (forget K r A ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙
        (Functor.whiskeringRight _ _ _).obj (squareZeroOfModule K) := by
  rw [Functor.assoc, const_comp_whiskeringRight, ← Functor.assoc, ← Functor.assoc, toObject_comp]

/-- The constant functors at `A` and at `K`. -/
theorem const_comp_const (hA : r.obj A = K) :
    ((Functor.const (ObjectDeformation K r A)).obj A ⋙ r ⋙ Functor.const SimplexCategoryᵒᵖ) =
      (forget K r A ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙
        (Functor.const _).obj (constantSimplicialAlgebra K) :=
  CategoryTheory.Functor.ext
    (fun _ => congrArg (fun R => (Functor.const SimplexCategoryᵒᵖ).obj R) hA) fun _ _ _ => by simp

/-- Transformations between equal functors with the same components are equal. -/
theorem natTrans_heq {C D : Type*} [Category C] [Category D] {F G F' G' : C ⥤ D} {α : F ⟶ G}
    {β : F' ⟶ G'} (hF : F = F') (hG : G = G') (h : ∀ c, HEq (α.app c) (β.app c)) : HEq α β := by
  subst hF hG
  exact heq_of_eq (NatTrans.ext (funext fun c => eq_of_heq (h c)))

variable {Y : Prestack k} (g : (nerve B : SSet.{u + 1}) ⟶ Y.points)
  (hg : g ≫ Y.proj = nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k)
  {σ : Y.points _⦋0⦌} (hσ : g.app (op ⦋0⦌) (nerveEquiv.symm A) = σ)

/-- The images of the arrows to `A`, as a family of edges of points. -/
def classifyEdges :
    (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y.points :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ InfinityCat.nerveHomotopy (toBase K r A) ≫ g)

variable {g}

include hg in
/-- The edges lie over the augmentations of the constant simplicial modules. -/
theorem classifyEdges_proj (hA : r.obj A = K) :
    classifyEdges K r A g ≫ (ihom (Δ[1] : SSet.{u + 1})).map Y.proj =
      (nerveMap (forget K r A) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ)) ≫
        augmentations K := by
  rw [classifyEdges, augmentations, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  rw [Category.assoc, Category.assoc, hg]
  refine Eq.trans ?_ (BraidedCategory.braiding_naturality_right_assoc (Δ[1] : SSet.{u + 1})
    (nerveMap (forget K r A) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ)) _).symm
  refine congrArg ((β_ _ _).hom ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) ?_
  have e : nerveMap (forget K r A) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ) =
      nerveMap (forget K r A ⋙ Functor.const SimplexCategoryᵒᵖ) := rfl
  rw [e, InfinityCat.nerveMap_whiskerRight_nerveHomotopy, InfinityCat.nerveHomotopy_whiskerRight]
  refine InfinityCat.nerveHomotopy_congr (const_comp_whiskering K r A) (const_comp_const K r A hA)
    fun x => natTrans_heq
      (Functor.congr_obj (const_comp_whiskering K r A) x)
      (Functor.congr_obj (const_comp_const K r A hA) x) fun _ => ?_
  have := x.isHomLift
  refine HEq.trans ?_ (HEq.refl ((squareZeroFst K).app x.module))
  show HEq (r.map x.hom) ((squareZeroFst K).app x.module)
  rw [IsHomLift.fac' r ((squareZeroFst K).app x.module) x.hom]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The map to the edges over augmentations. -/
def classifyAugmented (hA : r.obj A = K) :
    (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⟶
      pullback ((ihom (Δ[1] : SSet.{u + 1})).map Y.proj) (augmentations K) :=
  pullback.lift (classifyEdges K r A g) _ (classifyEdges_proj K r A hg hA)

variable {r A} in
include hσ in
/-- The edges end at the point. -/
theorem classifyEdges_end :
    classifyEdges K r A g ≫ evalAt Y.points (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
      SSet.const σ := by
  rw [SSet.evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (classifyEdges K r A g)]
  rw [← comp_const (𝟙 _) (stdSimplex.obj₀Equiv.symm _), ← lift_whiskerLeft, Category.assoc,
    classifyEdges]
  erw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  have h' : lift (const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (nerve (ObjectDeformation K r A))).hom = ι₁ := by
    ext n x <;> rfl
  rw [comp_const, reassoc_of% h', InfinityCat.ι₁_nerveHomotopy_assoc,
    InfinityCat.nerveMap_const]
  exact (const_comp _ _).trans (congrArg SSet.const hσ)

include hσ in
/-- The edges are deformations of the point. -/
theorem range_classifyAugmented_le (hA : r.obj A = K) :
    Subcomplex.range (classifyAugmented K r A hg hA) ≤ deformations K Y σ := by
  rintro n _ ⟨z, rfl⟩
  refine ⟨(SimplexCategory.isTerminalZero.from _).op, ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((pullback.lift_fst_assoc _ _ (classifyEdges_proj K r A hg hA) _).trans
      (classifyEdges_end K hσ)) n) z
  exact h.symm

/-- **The deformations of `A`, among the deformations of its point**, over constant simplicial
modules. -/
def classify (hA : r.obj A = K) :
    (nerve (ObjectDeformation K r A) : SSet.{u + 1}) ⟶ (deformationsOver K Y σ).left :=
  Subcomplex.lift _ (range_classifyAugmented_le K r A hg hσ hA)

/-- The underlying edges. -/
@[reassoc]
theorem classify_fst (hA : r.obj A = K) :
    classify K r A hg hσ hA ≫ (deformations K Y σ).ι ≫ pullback.fst _ _ =
      classifyEdges K r A g :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (pullback.lift_fst _ _ _)

/-- The deformations lie over constant simplicial modules. -/
theorem classify_comp (hA : r.obj A = K) :
    classify K r A hg hσ hA ≫ (deformationsOver K Y σ).hom =
      nerveMap (forget K r A) ≫ nerveMap (Functor.const SimplexCategoryᵒᵖ) :=
  (Subcomplex.lift_ι_assoc _ _ _).trans (pullback.lift_snd _ _ _)

end ObjectDeformation

end LanglandsSpectral

end
