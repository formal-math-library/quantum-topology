/-
The bicategory of augmented objects over a monad of strong transformations.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Retraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SquareCoherence
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Augmented objects over a pointwise monad

Let `t` be a strong transformation from a pseudofunctor `P` to itself with a multiplication and a
unit. Objects `X` with an algebra augmentation of `t_X` and 1-morphisms `f` with `P f` compatible
form a bicategory, all 2-morphisms being allowed.

## Main definitions and results

* `HigherFusion.Reduction.TransMonad`: the monads.
* `HigherFusion.Reduction.TransMonad.Alg`: the bicategory of augmented objects.
* `HigherFusion.Reduction.TransMonad.mem_of_retract`,
  `HigherFusion.Reduction.TransMonad.mem_rightAdjoint`,
  `HigherFusion.Reduction.TransMonad.mem_leftAdjoint`: closure properties.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory

namespace HigherFusion.Reduction

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- A strong transformation from `P` to itself with natural multiplications and units. -/
structure TransMonad (P : C ⥤ᵖ D) where
  /-- The transformation. -/
  t : Pseudofunctor.StrongTrans P P
  /-- The multiplications. -/
  mul (X : C) : t.app X ≫ t.app X ⟶ t.app X
  /-- The units. -/
  one (X : C) : 𝟙 (P.obj X) ⟶ t.app X
  /-- They commute with the naturality squares. -/
  natural {X Y : C} (f : X ⟶ Y) :
    IsMonadNatural (mul X) (one X) (mul Y) (one Y) (t.naturality f)

namespace TransMonad

variable {P : C ⥤ᵖ D} (T : TransMonad P)

/-- An image of a 2-morphism commutes with the naturality squares. -/
theorem isNatural_map₂ {X Y : C} {f g : X ⟶ Y} (η : f ⟶ g) :
    IsNatural (T.t.naturality f) (T.t.naturality g) (P.map₂ η) :=
  T.t.naturality_naturality η

/-- The comparison at an identity commutes with the squares. -/
theorem isNatural_mapId (X : C) :
    IsNatural (T.t.naturality (𝟙 X)) (idSquare (T.t.app X)) (P.mapId X).hom :=
  (T.t.naturality_id X).symm

/-- The comparison at a composite commutes with the squares. -/
theorem isNatural_mapComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsNatural (T.t.naturality (f ≫ g)) (pasteSquare (T.t.naturality f) (T.t.naturality g))
      (P.mapComp f g).hom := by
  unfold IsNatural pasteSquare
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact (T.t.naturality_comp f g).symm

/-- An object with an algebra augmentation of the monad on its image. -/
structure Alg where
  /-- The object. -/
  obj : C
  /-- The augmentation. -/
  aug : T.t.app obj ⟶ 𝟙 (P.obj obj)
  /-- It respects the multiplication and the unit. -/
  isAlgebra : IsAlgebra (T.mul obj) (T.one obj) aug

/-- A 1-morphism whose image is compatible with the augmentations. -/
def Mem (a b : T.Alg) (f : a.obj ⟶ b.obj) : Prop :=
  Compat a.aug b.aug (T.t.naturality f)

variable {T}

/-- Identities are compatible. -/
theorem mem_id (a : T.Alg) : T.Mem a a (𝟙 a.obj) :=
  compat_id.of_iso (P.mapId a.obj) (T.isNatural_mapId a.obj)

/-- Composites of compatible 1-morphisms are compatible. -/
theorem mem_comp {a b c : T.Alg} {f : a.obj ⟶ b.obj} {g : b.obj ⟶ c.obj} (hf : T.Mem a b f)
    (hg : T.Mem b c g) : T.Mem a c (f ≫ g) :=
  (hf.comp hg).of_iso (P.mapComp f g) (T.isNatural_mapComp f g)

/-- Retracts of compatible 1-morphisms are compatible. -/
theorem mem_of_retract {a b : T.Alg} {f g : a.obj ⟶ b.obj} (i : f ⟶ g) (p : g ⟶ f)
    (h : i ≫ p = 𝟙 f) (hg : T.Mem a b g) : T.Mem a b f :=
  hg.of_retract (P.map₂ i) (P.map₂ p) (by rw [← P.map₂_comp, h, P.map₂_id])
    (T.isNatural_map₂ i)

/-- 1-morphisms isomorphic to compatible ones are compatible. -/
theorem mem_of_iso {a b : T.Alg} {f g : a.obj ⟶ b.obj} (e : f ≅ g) (hg : T.Mem a b g) :
    T.Mem a b f :=
  mem_of_retract e.hom e.inv e.hom_inv_id hg

/-- A right adjoint of a compatible 1-morphism is compatible. -/
theorem mem_rightAdjoint {a b : T.Alg} {f : a.obj ⟶ b.obj} {g : b.obj ⟶ a.obj}
    (adj : Bicategory.Adjunction f g) (hf : T.Mem a b f) : T.Mem b a g := by
  refine Compat.rightAdjoint (P.mapAdjunction adj) ?_ hf
  exact (T.isNatural_mapComp g f).inv.comp
    ((T.isNatural_map₂ adj.counit).comp (T.isNatural_mapId b.obj))

/-- A left adjoint of a compatible 1-morphism is compatible. -/
theorem mem_leftAdjoint {a b : T.Alg} {f : a.obj ⟶ b.obj} {g : b.obj ⟶ a.obj}
    (adj : Bicategory.Adjunction f g) (hg : T.Mem b a g) : T.Mem a b f := by
  refine Compat.leftAdjoint (P.mapAdjunction adj) ?_ hg
  exact (T.isNatural_mapId a.obj).inv.comp
    ((T.isNatural_map₂ adj.unit).comp (T.isNatural_mapComp f g))

instance categoryStruct : CategoryStruct.{v} T.Alg where
  Hom a b := {f : a.obj ⟶ b.obj // T.Mem a b f}
  id a := ⟨𝟙 a.obj, mem_id a⟩
  comp f g := ⟨f.1 ≫ g.1, mem_comp f.2 g.2⟩

instance homCategory (a b : T.Alg) : Category.{w} (a ⟶ b) where
  Hom f g := f.1 ⟶ g.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

instance bicategory : Bicategory.{w, v} T.Alg where
  whiskerLeft f _ _ η := f.1 ◁ η
  whiskerRight η h := η ▷ h.1
  associator f g h := let e := α_ f.1 g.1 h.1; ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  leftUnitor f := let e := λ_ f.1; ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  rightUnitor f := let e := ρ_ f.1; ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  whiskerLeft_id f g := Bicategory.whiskerLeft_id f.1 g.1
  whiskerLeft_comp f _ _ _ η θ := Bicategory.whiskerLeft_comp f.1 η θ
  id_whiskerLeft η := Bicategory.id_whiskerLeft η
  comp_whiskerLeft f g _ _ η := Bicategory.comp_whiskerLeft f.1 g.1 η
  id_whiskerRight f g := Bicategory.id_whiskerRight f.1 g.1
  comp_whiskerRight η θ i := Bicategory.comp_whiskerRight η θ i.1
  whiskerRight_id η := Bicategory.whiskerRight_id η
  whiskerRight_comp η g h := Bicategory.whiskerRight_comp η g.1 h.1
  whisker_assoc f _ _ η h := Bicategory.whisker_assoc f.1 η h.1
  whisker_exchange η θ := Bicategory.whisker_exchange η θ
  pentagon f g h i := Bicategory.pentagon f.1 g.1 h.1 i.1
  triangle f g := Bicategory.triangle f.1 g.1

/-- An isomorphism of the underlying 1-morphisms. -/
def isoMk {a b : T.Alg} {f g : a ⟶ b} (e : f.1 ≅ g.1) : f ≅ g :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The underlying isomorphism. -/
def isoVal {a b : T.Alg} {f g : a ⟶ b} (e : f ≅ g) : f.1 ≅ g.1 :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The underlying 1-morphisms, as a functor. -/
@[simps]
def homVal (a b : T.Alg) : (a ⟶ b) ⥤ (a.obj ⟶ b.obj) where
  obj f := f.1
  map η := η

instance (a b : T.Alg) : (homVal a b).Full := ⟨fun η => ⟨η, rfl⟩⟩

instance (a b : T.Alg) : (homVal a b).Faithful := ⟨fun h => h⟩

/-- An adjunction of the underlying 1-morphisms. -/
def adjunctionMk {a b : T.Alg} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f.1 g.1) : Bicategory.Adjunction f g where
  unit := adj.unit
  counit := adj.counit
  left_triangle := adj.left_triangle
  right_triangle := adj.right_triangle

/-- An adjoint equivalence of the underlying objects through compatible 1-morphisms. -/
def equivalenceMk {a b : T.Alg} (e : Bicategory.Equivalence a.obj b.obj)
    (h : T.Mem a b e.hom) (h' : T.Mem b a e.inv) : Bicategory.Equivalence a b :=
  .mkOfAdjointifyCounit (f := ⟨e.hom, h⟩) (g := ⟨e.inv, h'⟩)
    (isoMk e.unit) (isoMk e.counit)

end TransMonad

end HigherFusion.Reduction
