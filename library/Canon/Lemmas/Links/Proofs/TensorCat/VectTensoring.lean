import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.Links.TensorCategory.VectModule
import Canon.Published.TensorCategory.VectAction

/-!
# The tensoring of a finite tensor category by vector spaces

A finite tensor category has a functor of two variables `T (X, V)` to itself, for its objects `X`
and the finite-dimensional vector spaces `V`, that is right exact and linear in each variable, with
an isomorphism `T (X, k) ≅ X`. Such a functor, `TensorCat.FinTensorCat.vectTensoring`, is chosen
with the isomorphism `TensorCat.FinTensorCat.vectTensoringUnitIso`. It is the canonical action
`Published.TensorCategory.vectLeftAction` of the vector spaces.

## Main results

* `Published.Links.VectTensoring.existsUnique_iso`: every functor linear in the vector space, with
  an isomorphism `T (X, k) ≅ X`, is the canonical action, in exactly one way.
* `Published.Links.VectTensoring.existsUnique_vectTensoring_iso`: the case of the chosen functor.
* `Published.Links.VectTensoring.vectTensoringIso_unit`: its unit isomorphism.
-/

open CategoryTheory MonoidalCategory Limits Module

universe w

namespace Published.Links.VectTensoring

open TensorCategory MonoidalLeftAction

attribute [local instance] vectLeftAction

section General

variable {k : Type w} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  {T : C ⥤ FGModuleCat.{w} k ⥤ C} [∀ X, (T.obj X).Additive] [∀ X, (T.obj X).Linear k]
  (p : ∀ X, (T.obj X).obj (𝟙_ (FGModuleCat.{w} k)) ≅ X)

/-- The morphism `X ⟶ T (X, V)` given by a vector of `V`. -/
def insert (X : C) (V : FGModuleCat.{w} k) : V →ₗ[k] (X ⟶ (T.obj X).obj V) where
  toFun v := (p X).inv ≫ (T.obj X).map (vectorHom V v)
  map_add' v v' := by rw [vectorHom_add, Functor.map_add, Preadditive.comp_add]
  map_smul' c v := by rw [vectorHom_smul, Functor.map_smul, Linear.comp_smul, RingHom.id_apply]

/-- The morphism given by a vector. -/
theorem insert_apply (X : C) (V : FGModuleCat.{w} k) (v : V) :
    insert p X V v = (p X).inv ≫ (T.obj X).map (vectorHom V v) :=
  rfl

/-- The morphisms `X ⟶ T (X, V)` are natural in `V`. -/
@[reassoc]
theorem insert_map (X : C) {V W : FGModuleCat.{w} k} (a : V ⟶ W) (v : V) :
    insert p X V v ≫ (T.obj X).map a = insert p X W (a.hom.hom v) := by
  rw [insert_apply, Category.assoc, ← Functor.map_comp, vectorHom_comp, insert_apply]

/-- The morphisms `X ⟶ T (X, k)` are the multiples of the inverse of the unit isomorphism. -/
@[reassoc]
theorem insert_unit (X : C) (c : k) :
    insert p X (𝟙_ (FGModuleCat.{w} k)) c ≫ (p X).hom = c • 𝟙 X := by
  rw [insert_apply, vectorHom_unit, Functor.map_smul, CategoryTheory.Functor.map_id,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Iso.inv_hom_id]

/-- The object `T (X, V)` is the direct sum of copies of `X`. -/
theorem sum_insert (X : C) (V : FGModuleCat.{w} k) :
    ∑ i, (T.obj X).map (coordinateHom V i) ≫ (p X).hom ≫ insert p X V (finBasis k V i) =
      𝟙 ((T.obj X).obj V) := by
  simp only [insert_apply, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  rw [← Functor.map_sum, sum_coordinateHom_vectorHom, CategoryTheory.Functor.map_id]

variable [HasFiniteBiproducts C]

/-- The comparison `T (X, V) ≅ V ⊙ X`. -/
noncomputable def compIso (X : C) (V : FGModuleCat.{w} k) : (T.obj X).obj V ≅ copower V X where
  hom := ∑ i, (T.obj X).map (coordinateHom V i) ≫ (p X).hom ≫ copowerι V X (finBasis k V i)
  inv := copowerDesc (insert p X V)
  hom_inv_id := by
    simp only [Preadditive.sum_comp, Category.assoc, copowerι_desc, sum_insert]
  inv_hom_id := copower_hom_ext fun v => by
    rw [copowerι_desc_assoc, Preadditive.comp_sum, Category.comp_id]
    simp only [insert_map_assoc, insert_unit_assoc, Linear.smul_comp, Category.id_comp,
      ← map_smul, ← map_sum]
    exact congrArg (copowerι V X) ((finBasis k V).sum_repr v)

/-- The comparison takes the morphisms given by vectors to each other. -/
@[reassoc]
theorem copowerι_compIso_inv (X : C) (V : FGModuleCat.{w} k) (v : V) :
    copowerι V X v ≫ (compIso p X V).inv = insert p X V v :=
  copowerι_desc _ _

/-- The comparison takes the morphisms given by vectors to each other. -/
@[reassoc]
theorem insert_compIso_hom (X : C) (V : FGModuleCat.{w} k) (v : V) :
    insert p X V v ≫ (compIso p X V).hom = copowerι V X v := by
  rw [← copowerι_compIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A morphism out of `T (X, V)` is determined by its composites with the morphisms given by
vectors. -/
theorem tensoring_hom_ext {X Y : C} {V : FGModuleCat.{w} k} {f g : (T.obj X).obj V ⟶ Y}
    (h : ∀ v : V, insert p X V v ≫ f = insert p X V v ≫ g) : f = g := by
  rw [← cancel_epi (compIso p X V).inv]
  exact copower_hom_ext fun v => by
    rw [copowerι_compIso_inv_assoc, copowerι_compIso_inv_assoc, h]

variable (hp : ∀ {X Y : C} (f : X ⟶ Y),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p Y).hom = (p X).hom ≫ f)
include hp

/-- A functor `T (X, V)` of an object `X` and a finite-dimensional vector space `V` that is linear
in `V`, with a natural isomorphism `T (X, k) ≅ X`, is isomorphic to the canonical action of the
finite-dimensional vector spaces, by exactly one natural isomorphism that respects the unit
isomorphisms. -/
theorem existsUnique_iso :
    ∃! e : T ≅ (curriedAction (FGModuleCat.{w} k) C).flip,
      ∀ X, (e.hom.app X).app (𝟙_ (FGModuleCat.{w} k)) ≫ (λₗ X).hom = (p X).hom := by
  have hn {X Y : C} (f : X ⟶ Y) (V : FGModuleCat.{w} k) (v : V) :
      insert p X V v ≫ (T.map f).app V = f ≫ insert p Y V v := by
    have h : (p X).inv ≫ (T.map f).app (𝟙_ (FGModuleCat.{w} k)) = f ≫ (p Y).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hp]
    rw [insert_apply, Category.assoc, (T.map f).naturality, reassoc_of% h, insert_apply]
  refine ⟨NatIso.ofComponents (fun X => NatIso.ofComponents (fun V => compIso p X V)
    fun {V W} a => ?_) fun {X Y} f => ?_, fun X => ?_, fun e he => ?_⟩
  · refine tensoring_hom_ext p fun v => ?_
    change _ ≫ (T.obj X).map a ≫ (compIso p X W).hom = _ ≫ (compIso p X V).hom ≫ copowerMap a (𝟙 X)
    rw [insert_map_assoc, insert_compIso_hom, insert_compIso_hom_assoc, copowerι_map,
      Category.id_comp]
  · ext V
    refine tensoring_hom_ext p fun v => ?_
    change _ ≫ (T.map f).app V ≫ (compIso p Y V).hom =
      _ ≫ (compIso p X V).hom ≫ copowerMap (𝟙 V) f
    rw [reassoc_of% hn, insert_compIso_hom, insert_compIso_hom_assoc, copowerι_map]
    rfl
  · refine tensoring_hom_ext p fun c => ?_
    change _ ≫ (compIso p X _).hom ≫ (copowerUnit X).hom = _
    rw [insert_compIso_hom_assoc, insert_unit]
    exact copowerι_unit_hom X c
  · ext X V
    refine tensoring_hom_ext p fun v => ?_
    have h₁ : (e.hom.app X).app (𝟙_ (FGModuleCat.{w} k)) = (p X).hom ≫ (copowerUnit X).inv :=
      (Iso.eq_comp_inv _).2 (he X)
    have h₂ : (T.obj X).map (vectorHom V v) ≫ (e.hom.app X).app V =
        (p X).hom ≫ (copowerUnit X).inv ≫ copowerMap (vectorHom V v) (𝟙 X) :=
      ((e.hom.app X).naturality (vectorHom V v)).trans ((h₁ =≫ _).trans (Category.assoc _ _ _))
    have h₃ : (copowerUnit X).inv ≫ copowerMap (vectorHom V v) (𝟙 X) = copowerι V X v :=
      (copowerι_map (vectorHom V v) (𝟙 X) (1 : k)).trans
        ((Category.id_comp _).trans (congrArg (copowerι V X) (vectorHom_apply_one v)))
    change _ = _ ≫ (compIso p X V).hom
    rw [insert_compIso_hom, insert_apply, Category.assoc, h₂]
    exact (Iso.inv_hom_id_assoc _ _).trans h₃

end General

section FinTensorCat

variable {k : Type w} [Field k] (C : TensorCat.FinTensorCat.{w, w, w + 1} k)

/-- A finite tensor category has finite direct sums. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts C.carrier := by
  obtain ⟨a, ha⟩ := C.isFiniteAbelian.abelian
  have h : @HasFiniteBiproducts C.carrier _ a.toPreadditive.preadditiveHasZeroMorphisms :=
    Abelian.hasFiniteBiproducts
  rwa [ha] at h

attribute [local instance] hasFiniteBiproducts

/-- **The tensoring by vector spaces.** The functor `TensorCat.FinTensorCat.vectTensoring` of a
finite tensor category is isomorphic to the canonical action
`Published.TensorCategory.vectLeftAction` of the finite-dimensional vector spaces, by exactly one
natural isomorphism that respects the unit isomorphisms. -/
theorem existsUnique_vectTensoring_iso :
    ∃! e : C.vectTensoring ≅ (curriedAction (FGModuleCat.{w} k) C.carrier).flip,
      ∀ X, (e.hom.app X).app (𝟙_ (FGModuleCat.{w} k)) ≫ (λₗ X).hom =
        C.vectTensoringUnitIso.hom.app X := by
  have h := C.isRightExactBilinear_vectTensoring.1
  have := fun X => (h X).1
  have := fun X => (h X).2.1
  exact existsUnique_iso C.vectTensoringUnit C.vectTensoringUnit_naturality

/-- The isomorphism of the tensoring by vector spaces with the canonical action. -/
noncomputable def vectTensoringIso :
    C.vectTensoring ≅ (curriedAction (FGModuleCat.{w} k) C.carrier).flip :=
  (existsUnique_vectTensoring_iso C).choose

/-- **The unit isomorphism of the tensoring.** Under the isomorphism of the tensoring by vector
spaces with the canonical action `Published.TensorCategory.vectLeftAction`, the isomorphism
`TensorCat.FinTensorCat.vectTensoringUnitIso` is the unit isomorphism `k ⊙ X ≅ X` of the action. -/
theorem vectTensoringIso_unit (X : C.carrier) :
    ((vectTensoringIso C).hom.app X).app (𝟙_ (FGModuleCat.{w} k)) ≫ (λₗ X).hom =
      C.vectTensoringUnitIso.hom.app X :=
  (existsUnique_vectTensoring_iso C).choose_spec.1 X

end FinTensorCat

end Published.Links.VectTensoring
