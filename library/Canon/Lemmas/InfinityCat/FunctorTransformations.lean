import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Transformations induced on simplicial sets of functors

A map `h : X ⊗ S ⟶ Y`, such as a homotopy (`S = Δ[1]`) or the prism of a triangle identity
(`S = Δ[2]`), induces `Fun(K, X) ⊗ S ⟶ Fun(K, Y)` by composing on the outside, and, read in the
other variable, `Fun(Y, Z) ⊗ S ⟶ Fun(X, Z)` by composing on the inside.  Both constructions are
compatible with whiskering and with restriction along maps into `S`.

## Main definitions

* `InfinityCat.funQCat`: the quasicategory of functors into a quasicategory.
* `InfinityCat.postcompTransformation`, `InfinityCat.precompTransformation`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace InfinityCat

/-- The quasicategory of functors from a simplicial set to a quasicategory. -/
def funQCat (K : SSet.{u}) (C : SSet.QCat.{u}) : SSet.QCat.{u} :=
  haveI := C.property
  ⟨(ihom K).obj C.obj, inferInstance⟩

/-- Composition on the outside with a functor of quasicategories. -/
def funQCatMap (K : SSet.{u}) {C D : SSet.QCat.{u}} (F : C ⟶ D) : funQCat K C ⟶ funQCat K D :=
  ObjectProperty.homMk ((ihom K).map F.hom)

/-- Composition on the inside with a functor of quasicategories. -/
def funQCatPre (Z : SSet.QCat.{u}) {C D : SSet.QCat.{u}} (F : C ⟶ D) :
    funQCat D.obj Z ⟶ funQCat C.obj Z :=
  ObjectProperty.homMk ((MonoidalClosed.pre F.hom).app Z.obj)

variable {K X Y Z S T : SSet.{u}}

/-- The map `Fun(K, X) ⊗ S ⟶ Fun(K, Y)` induced by `h : X ⊗ S ⟶ Y`. -/
def postcompTransformation (K : SSet.{u}) (h : X ⊗ S ⟶ Y) :
    (ihom K).obj X ⊗ S ⟶ (ihom K).obj Y :=
  MonoidalClosed.curry ((α_ K _ S).inv ≫ ((ihom.ev K).app X ▷ S) ≫ h)

/-- The map induced by `h` followed by composition with `f` is induced by `h ≫ f`. -/
theorem postcompTransformation_comp (h : X ⊗ S ⟶ Y) (f : Y ⟶ Z) :
    postcompTransformation K h ≫ (ihom K).map f = postcompTransformation K (h ≫ f) := by
  simp [postcompTransformation, ← MonoidalClosed.curry_natural_right]

/-- Restriction along a map into `S` commutes with the induced maps. -/
theorem whiskerLeft_postcompTransformation (j : T ⟶ S) (h : X ⊗ S ⟶ Y) :
    ((ihom K).obj X ◁ j) ≫ postcompTransformation K h =
      postcompTransformation K ((X ◁ j) ≫ h) := by
  rw [postcompTransformation, postcompTransformation, ← MonoidalClosed.curry_natural_left,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rfl

/-- Composition on the outside followed by the induced map is induced by the whiskered map. -/
theorem whiskerRight_postcompTransformation (f : X ⟶ Y) (h : Y ⊗ S ⟶ Z) :
    ((ihom K).map f ▷ S) ≫ postcompTransformation K h =
      postcompTransformation K ((f ▷ S) ≫ h) := by
  rw [postcompTransformation, postcompTransformation, ← MonoidalClosed.curry_natural_left,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ihom.ev_naturality,
    comp_whiskerRight_assoc]

/-- The constant transformation induces the constant transformation. -/
theorem postcompTransformation_fst_comp (f : X ⟶ Y) :
    postcompTransformation K (fst X S ≫ f) = fst _ _ ≫ (ihom K).map f := by
  rw [postcompTransformation, MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_ihom_map]
  have e : (α_ K ((ihom K).obj X) S).inv ≫ fst _ S = K ◁ fst ((ihom K).obj X) S :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  erw [whiskerRight_fst_assoc, reassoc_of% e]

/-- The end of the induced transformation at a vertex of `S` is composition with the end of the
transformation. -/
theorem lift_const_postcompTransformation (v : S _⦋0⦌) (h : X ⊗ S ⟶ Y) :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫ postcompTransformation K h =
      (ihom K).map (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const v) ≫ h) := by
  rw [postcompTransformation, ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff,
    MonoidalClosed.uncurry_ihom_map]
  have e : (K ◁ CartesianMonoidalCategory.lift (𝟙 ((ihom K).obj X)) (SSet.const v)) ≫
      (α_ K _ S).inv = CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) (by simp [SSet.comp_const])
  rw [reassoc_of% e, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [SSet.comp_const]

/-- The symmetry `(a, (φ, s)) ↦ ((a, s), φ)`. -/
def shuffle (A E S : SSet.{u}) : A ⊗ (E ⊗ S) ⟶ (A ⊗ S) ⊗ E :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

/-- The map `Fun(Y, Z) ⊗ S ⟶ Fun(X, Z)` induced by `h : X ⊗ S ⟶ Y`. -/
def precompTransformation (Z : SSet.{u}) (h : X ⊗ S ⟶ Y) :
    (ihom Y).obj Z ⊗ S ⟶ (ihom X).obj Z :=
  MonoidalClosed.curry (shuffle X _ S ≫ (h ▷ _) ≫ (ihom.ev Y).app Z)

/-- Evaluation after composition on the inside with `f` is evaluation at the image under `f`. -/
theorem whiskerLeft_pre_ev (f : X ⟶ Y) :
    (X ◁ (MonoidalClosed.pre f).app Z) ≫ (ihom.ev X).app Z =
      (f ▷ (ihom Y).obj Z) ≫ (ihom.ev Y).app Z :=
  MonoidalClosed.id_tensor_pre_app_comp_ev f Z

/-- Restriction along a map into `S` commutes with the induced maps. -/
theorem whiskerLeft_precompTransformation (j : T ⟶ S) (h : X ⊗ S ⟶ Y) :
    ((ihom Y).obj Z ◁ j) ≫ precompTransformation Z h =
      precompTransformation Z ((X ◁ j) ≫ h) := by
  rw [precompTransformation, precompTransformation, ← MonoidalClosed.curry_natural_left,
    ← Category.assoc]
  refine congrArg MonoidalClosed.curry ?_
  rw [comp_whiskerRight, Category.assoc _ (h ▷ _), ← Category.assoc (shuffle X _ T)]
  exact congrArg (· ≫ (h ▷ _) ≫ (ihom.ev Y).app Z) (by
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [shuffle])

/-- The induced map followed by composition on the inside with `g` is induced by the whiskered
map. -/
theorem precompTransformation_comp {W : SSet.{u}} (g : W ⟶ X) (h : X ⊗ S ⟶ Y) :
    precompTransformation Z h ≫ (MonoidalClosed.pre g).app Z =
      precompTransformation Z ((g ▷ S) ≫ h) := by
  rw [precompTransformation, precompTransformation, MonoidalClosed.curry_pre_app]
  refine congrArg MonoidalClosed.curry ?_
  rw [← Category.assoc (g ▷ _) (shuffle X _ S), comp_whiskerRight,
    Category.assoc _ (h ▷ _), ← Category.assoc (shuffle W _ S)]
  exact congrArg (· ≫ (h ▷ _) ≫ (ihom.ev Y).app Z) (by
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [shuffle])

/-- Composition on the inside with `g` followed by the induced map is induced by the map
followed by `g`. -/
theorem whiskerRight_precompTransformation {W : SSet.{u}} (g : Y ⟶ W) (h : X ⊗ S ⟶ Y) :
    ((MonoidalClosed.pre g).app Z ▷ S) ≫ precompTransformation Z h =
      precompTransformation Z (h ≫ g) := by
  rw [precompTransformation, precompTransformation, ← MonoidalClosed.curry_natural_left,
    comp_whiskerRight, Category.assoc, ← whiskerLeft_pre_ev g, ← whisker_exchange_assoc,
    ← Category.assoc, ← Category.assoc (shuffle X _ S)]
  exact congrArg (fun φ => MonoidalClosed.curry (φ ≫ (h ▷ _) ≫ (ihom.ev Y).app Z)) (by
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [shuffle])

/-- The constant transformation induces the constant transformation. -/
theorem precompTransformation_fst_comp (f : X ⟶ Y) :
    precompTransformation Z (fst X S ≫ f) = fst _ _ ≫ (MonoidalClosed.pre f).app Z := by
  rw [precompTransformation, MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
    ← Category.assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev Y).app Z) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [shuffle]

/-- The end of the induced transformation at a vertex of `S` is composition on the inside with
the end of the transformation. -/
theorem lift_const_precompTransformation (v : S _⦋0⦌) (h : X ⊗ S ⟶ Y) :
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v) ≫ precompTransformation Z h =
      (MonoidalClosed.pre (CartesianMonoidalCategory.lift (𝟙 X) (SSet.const v) ≫ h)).app Z := by
  rw [precompTransformation, ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff,
    MonoidalClosed.uncurry_pre, comp_whiskerRight, Category.assoc, ← Category.assoc,
    ← Category.assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev Y).app Z) (congrArg (· ≫ h ▷ _)
    (CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_)) <;>
    simp [shuffle, SSet.comp_const]

end InfinityCat
