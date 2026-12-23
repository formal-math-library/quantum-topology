/-
The isomorphisms on objects of cells of Cauchy complete linear categories are natural.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.Extension
import Canon.FurtherTheorems.CauchyTarget

/-!
# Naturality of the isomorphisms on objects

For cells on an object `A` of `2Vect_k` of the shapes of those of a braided pseudomonoid:

* the product `mulHom V m f g` of morphisms is a functor of `f` and `g`;
* `assocObj`, `leftUnitObj`, `rightUnitObj` and `braidObj` are natural.
-/

universe u

open CategoryTheory Bicategory MonoidalCategory HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k) {A : TwoVect.{u, u, u + 1} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)

/-- The components of a 2-cell are natural. -/
theorem cellApp_naturality {C D : TwoVect.{u, u, u + 1} k} {F G : C ⟶ D} (η : F ⟶ G) {x y : Ob C}
    (f : x ⟶ y) : (linFunctor F).map f ≫ cellApp η y = cellApp η x ≫ (linFunctor G).map f :=
  η.hom.toNatTrans.naturality f

/-- The product of morphisms `m (f ⊠ g)` is compatible with composition. -/
theorem mulHom_comp {x x' x'' y y' y'' : Ob A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') :
    mulHom V m (f ≫ f') (g ≫ g') = mulHom V m f g ≫ mulHom V m f' g' := by
  simp only [mulHom, ← CategoryTheory.Functor.map_comp]
  rfl

/-- The product of two identities is the identity. -/
theorem mulHom_id (x y : Ob A) : mulHom V m (𝟙 x) (𝟙 y) = 𝟙 _ := by
  exact (congrArg (linFunctor m).map ((V.box.box A A).map_id (x, y))).trans
    ((linFunctor m).map_id _)

/-- The product with an identity on the left is compatible with composition. -/
@[reassoc]
theorem mulHom_id_comp (x : Ob A) {y y' y'' : Ob A} (g : y ⟶ y') (g' : y' ⟶ y'') :
    mulHom V m (𝟙 x) (g ≫ g') = mulHom V m (𝟙 x) g ≫ mulHom V m (𝟙 x) g' := by
  rw [← mulHom_comp, Category.comp_id]

/-- The product with an identity on the right is compatible with composition. -/
@[reassoc]
theorem mulHom_comp_id {x x' x'' : Ob A} (f : x ⟶ x') (f' : x' ⟶ x'') (y : Ob A) :
    mulHom V m (f ≫ f') (𝟙 y) = mulHom V m f (𝟙 y) ≫ mulHom V m f' (𝟙 y) := by
  rw [← mulHom_comp, Category.comp_id]

/-- The product `m (f ⊠ g)` of two isomorphisms. -/
@[simps]
def mulIso {x x' y y' : Ob A} (f : x ≅ x') (g : y ≅ y') : mulObj V m x y ≅ mulObj V m x' y' where
  hom := mulHom V m f.hom g.hom
  inv := mulHom V m f.inv g.inv
  hom_inv_id := by rw [← mulHom_comp, f.hom_inv_id, g.hom_inv_id, mulHom_id]
  inv_hom_id := by rw [← mulHom_comp, f.inv_hom_id, g.inv_hom_id, mulHom_id]

/-- Two products of morphisms compose to the product of the composites, before a further
morphism. -/
theorem mulHom_comp' {x x' x'' y y' y'' : Ob A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y')
    (g' : y' ⟶ y'') {w : Ob A} (k' : mulObj V m x'' y'' ⟶ w) :
    mulHom V m f g ≫ mulHom V m f' g' ≫ k' = mulHom V m (f ≫ f') (g ≫ g') ≫ k' := by
  rw [mulHom_comp, Category.assoc]

/-- A product with a composite in the second variable splits off its first factor. -/
theorem mulHom_split_right {x x' y y' y'' : Ob A} (f : x ⟶ x') (g : y ⟶ y') (g' : y' ⟶ y'') :
    mulHom V m f (g ≫ g') = mulHom V m (𝟙 x) g ≫ mulHom V m f g' := by
  rw [← mulHom_comp, Category.id_comp]

/-- A product with a composite in the first variable splits off its first factor. -/
theorem mulHom_split_left {x x' x'' y y' : Ob A} (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') :
    mulHom V m (f ≫ f') g = mulHom V m f (𝟙 y) ≫ mulHom V m f' g := by
  rw [← mulHom_comp, Category.id_comp]

/-- A product of two morphisms is the product with the first followed by the product with the
second. -/
theorem mulHom_eq_left_right {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y') :
    mulHom V m f g = mulHom V m f (𝟙 y) ≫ mulHom V m (𝟙 x') g := by
  rw [← mulHom_comp, Category.comp_id, Category.id_comp]

/-- A product of two morphisms is the product with the second followed by the product with the
first. -/
theorem mulHom_eq_right_left {x x' y y' : Ob A} (f : x ⟶ x') (g : y ⟶ y') :
    mulHom V m f g = mulHom V m (𝟙 x) g ≫ mulHom V m f (𝟙 y') := by
  rw [← mulHom_comp, Category.comp_id, Category.id_comp]

/-- The braiding isomorphism is natural. -/
theorem braidObj_natural (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) {x x' y y' : Ob A}
    (f : x ⟶ x') (g : y ⟶ y') :
    mulHom V m f g ≫ (braidObj V m c x' y').hom =
      (braidObj V m c x y).hom ≫ mulHom V m g f := by
  have h1 := cellApp_naturality c.hom (V.box.pureHom f g)
  have h2 := congrArg (linFunctor m).map (V.braidPure_natural f g)
  simp only [CategoryTheory.Functor.map_comp] at h2
  simp only [braidObj, Iso.trans_hom, appIso, mulHom, Category.assoc]
  erw [reassoc_of% h1]
  exact congrArg (cellApp c.hom (V.box.pure x y) ≫ ·) h2

/-- The left unit isomorphism is natural. -/
theorem leftUnitObj_natural (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
    {x x' : Ob A} (f : x ⟶ x') :
    mulHom V m (𝟙 ((linFunctor e).obj V.unitObj)) f ≫ (leftUnitObj V m e l x').hom =
      (leftUnitObj V m e l x).hom ≫ f := by
  have h0 := congrArg (linFunctor m).map (mapPure_inv_natural V e (𝟙 A) (𝟙 V.unitObj) f)
  have h1 := cellApp_naturality l.hom (V.box.pureHom (𝟙 V.unitObj) f)
  have h2 := V.leftPure_natural f
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp] at h0
  simp only [leftUnitObj, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, appIso, mulHom,
    Category.assoc, Iso.symm_hom]
  erw [reassoc_of% h0, reassoc_of% h1, h2]

/-- The right unit isomorphism is natural. -/
theorem rightUnitObj_natural
    (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A) {x x' : Ob A}
    (f : x ⟶ x') :
    mulHom V m f (𝟙 ((linFunctor e).obj V.unitObj)) ≫ (rightUnitObj V m e r x').hom =
      (rightUnitObj V m e r x).hom ≫ f := by
  have h0 := congrArg (linFunctor m).map (mapPure_inv_natural V (𝟙 A) e f (𝟙 V.unitObj))
  have h1 := cellApp_naturality r.hom (V.box.pureHom f (𝟙 V.unitObj))
  have h2 := V.rightPure_natural f
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp] at h0
  simp only [rightUnitObj, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, appIso, mulHom,
    Category.assoc, Iso.symm_hom]
  erw [reassoc_of% h0, reassoc_of% h1, h2]

/-- The associativity isomorphism is natural. -/
theorem assocObj_natural
    (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
    {x x' y y' z z' : Ob A} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    mulHom V m (mulHom V m f g) h ≫ (assocObj V m α x' y' z').hom =
      (assocObj V m α x y z).hom ≫ mulHom V m f (mulHom V m g h) := by
  have h0 := congrArg (linFunctor m).map (mapPure_inv_natural V m (𝟙 A) (V.box.pureHom f g) h)
  have h1 := cellApp_naturality α.hom (V.box.pureHom (V.box.pureHom f g) h)
  have h2 : (linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map
        ((linFunctor (V.monoidal.assocApp A A A)).map (V.box.pureHom (V.box.pureHom f g) h)) ≫
      (linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map (V.assocPure x' y' z').hom ≫
        (V.box.mapPure (𝟙 A) m x' (V.box.pure y' z')).hom =
      (linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map (V.assocPure x y z).hom ≫
        (V.box.mapPure (𝟙 A) m x (V.box.pure y z)).hom ≫
          V.box.pureHom f ((linFunctor m).map (V.box.pureHom g h)) := by
    rw [← CategoryTheory.Functor.map_comp_assoc, V.assocPure_natural,
      CategoryTheory.Functor.map_comp_assoc, mapPure_natural]
    rfl
  have h2' := congrArg (linFunctor m).map h2
  simp only [CategoryTheory.Functor.map_comp] at h0 h2'
  have e : ∀ x y z : Ob A, ((linFunctor m).mapIso
      ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso (V.assocPure x y z) ≪≫
        V.box.mapPure (𝟙 A) m x (V.box.pure y z))).hom =
      (linFunctor m).map ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).map (V.assocPure x y z).hom) ≫
        (linFunctor m).map (V.box.mapPure (𝟙 A) m x (V.box.pure y z)).hom := fun x y z =>
    (linFunctor m).map_comp _ _
  simp only [assocObj, Iso.trans_hom, appIso, mulHom, Category.assoc, e]
  erw [reassoc_of% h0, reassoc_of% h1]
  exact congrArg (fun t => _ ≫ cellApp α.hom (V.box.pure (V.box.pure x y) z) ≫ t) h2'

end FurtherTheorems.CauchyTarget
