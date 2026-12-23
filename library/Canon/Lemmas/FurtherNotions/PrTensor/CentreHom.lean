/-
Tensoring with an object of the Drinfeld centre as a morphism of bimodule categories.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.PrTensor.Bimodule

/-!
# The endomorphisms of the regular bimodule category and the Drinfeld centre

Let `C` be a tensor category in the presentable setting and `z` an object of its Drinfeld centre.
Tensoring on the right with `z` commutes with the action of `C` on itself from the left, by the
associator, and with the action from the right, by the half-braiding of `z`.  It preserves
colimits, so it is an endomorphism of the regular bimodule category of `C`, and every endomorphism
is isomorphic to one of these.

* `FurtherNotions.CentreHom.tensorRightHom C z`: the endomorphism `m ↦ m ⊗ z`.
* `FurtherNotions.CentreHom.equivalence C`: the Drinfeld centre is equivalent to the category of the
  endomorphisms of the regular bimodule category, by `z ↦ (m ↦ m ⊗ z)`.
* `FurtherNotions.CentreHom.exists_hom_iff`: tensoring with `x` underlies an endomorphism exactly when
  `x` underlies an object of the centre.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.DrinfeldCenter

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace FurtherNotions.CentreHom

section Monoidal

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (z : DrinfeldCenter V)

/-- The isomorphism `(m ⊗ d) ⊗ z ≅ (m ⊗ z) ⊗ d` by the inverse of the half-braiding of `z`. -/
def lineator (m d : V) :
    (m ⊗ d) ⊗ (forget V).obj z ≅ (m ⊗ (forget V).obj z) ⊗ d :=
  α_ _ _ _ ≪≫ whiskerLeftIso m (halfBraiding z d).symm ≪≫ (α_ _ _ _).symm

theorem lineator_hom (m d : V) :
    (lineator z m d).hom = (α_ _ _ _).hom ≫ m ◁ (halfBraiding z d).inv ≫ (α_ _ _ _).inv :=
  rfl

/-- The inverse of the half-braiding is natural in the object that `z` passes. -/
@[reassoc]
theorem halfBraiding_inv_naturality {d d' : V} (f : d ⟶ d') :
    f ▷ (forget V).obj z ≫ (halfBraiding z d').inv =
      (halfBraiding z d).inv ≫ (forget V).obj z ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, halfBraiding_naturality, Iso.inv_hom_id_assoc]

/-- The inverse of the half-braiding at a tensor product. -/
theorem halfBraiding_tensor_inv (d d' : V) :
    (halfBraiding z (d ⊗ d')).inv = (α_ _ _ _).hom ≫ d ◁ (halfBraiding z d').inv ≫
      (α_ _ _ _).inv ≫ (halfBraiding z d).inv ▷ d' ≫ (α_ _ _ _).hom := by
  rw [← cancel_epi (halfBraiding z (d ⊗ d')).hom, Iso.hom_inv_id, halfBraiding_tensor]
  simp

/-- The inverse of the half-braiding at the unit object is made of the unit constraints. -/
theorem halfBraiding_unit_inv :
    (halfBraiding z (𝟙_ V)).inv = (λ_ ((forget V).obj z)).hom ≫ (ρ_ ((forget V).obj z)).inv := by
  rw [← cancel_epi (halfBraiding z (𝟙_ V)).hom, Iso.hom_inv_id, RegularEnd.halfBraiding_at_unit,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- Tensoring on the right with an object commutes with the left regular action by the
associator. -/
@[reducible]
def leftLinear (x : V) : (tensorRight x).LeftLinear V :=
  leftLinearOfLineator (tensorRight x) (fun c m => α_ c m x)
    (fun f m => by
      change ((f ▷ m) ▷ x) ≫ (α_ _ m x).hom = (α_ _ m x).hom ≫ f ▷ (m ⊗ x)
      monoidal)
    (fun c _ _ f => by
      change ((c ◁ f) ▷ x) ≫ (α_ c _ x).hom = (α_ c _ x).hom ≫ c ◁ (f ▷ x)
      monoidal)
    (fun c c' m => by
      change (α_ (c ⊗ c') m x).hom ≫ (α_ c c' (m ⊗ x)).hom =
        ((α_ c c' m).hom ▷ x) ≫ (α_ c (c' ⊗ m) x).hom ≫ c ◁ (α_ c' m x).hom
      monoidal)
    (fun m => by
      change (α_ (𝟙_ V) m x).hom ≫ (λ_ (m ⊗ x)).hom = (λ_ m).hom ▷ x
      monoidal)

/-- Tensoring on the right with an object of the centre commutes with the right regular action by
its half-braiding. -/
@[reducible]
def rightLinear : (tensorRight ((forget V).obj z)).RightLinear V :=
  rightLinearOfLineator (tensorRight ((forget V).obj z)) (lineator z)
    (fun m _ _ f => by
      change ((m ◁ f) ▷ (forget V).obj z) ≫ (lineator z m _).hom =
        (lineator z m _).hom ≫ (m ⊗ (forget V).obj z) ◁ f
      rw [lineator_hom, lineator_hom, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, halfBraiding_inv_naturality,
        MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right]
      simp only [Category.assoc])
    (fun f d => by
      change ((f ▷ d) ▷ (forget V).obj z) ≫ (lineator z _ d).hom =
        (lineator z _ d).hom ≫ (f ▷ (forget V).obj z) ▷ d
      rw [lineator_hom, lineator_hom, associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
      simp only [Category.assoc])
    (fun m d d' => by
      change (lineator z m (d ⊗ d')).hom ≫ (α_ (m ⊗ (forget V).obj z) d d').inv =
        ((α_ m d d').inv ▷ (forget V).obj z) ≫ (lineator z (m ⊗ d) d').hom ≫
          (lineator z m d).hom ▷ d'
      rw [lineator_hom, lineator_hom, lineator_hom, halfBraiding_tensor_inv]
      monoidal)
    (fun m => by
      change (lineator z m (𝟙_ V)).hom ≫ (ρ_ (m ⊗ (forget V).obj z)).hom =
        (ρ_ m).hom ▷ (forget V).obj z
      rw [lineator_hom, halfBraiding_unit_inv]
      monoidal)

end Monoidal

section Linear

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (k : Type w) [Field k]
  [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V]
  [∀ x : V, PreservesFiniteColimits (tensorLeft x)]
  [∀ x : V, PreservesFiniteColimits (tensorRight x)]

/-- Tensoring on the right with an object of the centre, as a bimodule endofunctor of the regular
bimodule category. -/
def bimoduleFunctor (z : DrinfeldCenter V) : BimoduleFunctor k V V V V where
  toFunctor := tensorRight ((forget V).obj z)
  leftLinear := leftLinear _
  rightLinear := rightLinear z
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := by
    change ((α_ c m d).hom ▷ (forget V).obj z) ≫ (α_ c (m ⊗ d) _).hom ≫ c ◁ (lineator z m d).hom =
      (lineator z (c ⊗ m) d).hom ≫ (α_ c m _).hom ▷ d ≫ (α_ c (m ⊗ (forget V).obj z) d).hom
    rw [lineator_hom, lineator_hom]
    monoidal

/-- A morphism `f` of the centre, as a bimodule transformation with components `m ◁ f`. -/
def bimoduleMap {z z' : DrinfeldCenter V} (f : z ⟶ z') :
    bimoduleFunctor k z ⟶ bimoduleFunctor k z' :=
  ⟨(tensoringRight V).map ((forget V).map f), by
    constructor
    · intro c m
      change (α_ c m _).hom ≫ c ◁ (m ◁ (forget V).map f) =
        ((c ⊗ m) ◁ (forget V).map f) ≫ (α_ c m _).hom
      monoidal
    · intro m d
      change (lineator z m d).hom ≫ (m ◁ (forget V).map f) ▷ d =
        ((m ⊗ d) ◁ (forget V).map f) ≫ (lineator z' m d).hom
      have h : d ◁ (forget V).map f ≫ (halfBraiding z' d).inv =
          (halfBraiding z d).inv ≫ (forget V).map f ▷ d := by
        rw [Iso.comp_inv_eq, Category.assoc, halfBraiding_comm, Iso.inv_hom_id_assoc]
      rw [lineator_hom, lineator_hom, Category.assoc, Category.assoc,
        ← associator_inv_naturality_middle, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h,
        MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]⟩

/-- The functor `z ↦ (m ↦ m ⊗ z)` from the centre to the bimodule endofunctors of the regular
bimodule category. -/
def bimoduleFunctors : DrinfeldCenter V ⥤ BimoduleFunctor k V V V V where
  obj := bimoduleFunctor k
  map := bimoduleMap k
  map_id z := BimoduleFunctor.hom_ext ((tensoringRight V).map_id ((forget V).obj z))
  map_comp f g := BimoduleFunctor.hom_ext
    ((tensoringRight V).map_comp ((forget V).map f) ((forget V).map g))

/-- The half-braiding is an isomorphism between tensoring on the left and on the right with an
object of the centre. -/
def swapIso (z : DrinfeldCenter V) : RegularEnd.centerMul k z ≅ bimoduleFunctor k z where
  hom := ⟨{ app := fun m => (halfBraiding z m).hom
            naturality := fun _ _ f => halfBraiding_naturality z f }, by
    constructor
    · intro c m
      change (RegularEnd.swapIso z c m).hom ≫ c ◁ (halfBraiding z m).hom =
        (halfBraiding z (c ⊗ m)).hom ≫ (α_ c m _).hom
      rw [RegularEnd.swapIso_hom, halfBraiding_tensor]
      simp
    · intro m d
      change (α_ _ m d).inv ≫ (halfBraiding z m).hom ▷ d =
        (halfBraiding z (m ⊗ d)).hom ≫ (lineator z m d).hom
      rw [lineator_hom, halfBraiding_tensor]
      simp⟩
  inv := ⟨{ app := fun m => (halfBraiding z m).inv
            naturality := fun _ _ f => halfBraiding_inv_naturality z f }, by
    constructor
    · intro c m
      change (α_ c m _).hom ≫ c ◁ (halfBraiding z m).inv =
        (halfBraiding z (c ⊗ m)).inv ≫ (RegularEnd.swapIso z c m).hom
      rw [RegularEnd.swapIso_hom, halfBraiding_tensor_inv]
      simp
    · intro m d
      change (lineator z m d).hom ≫ (halfBraiding z m).inv ▷ d =
        (halfBraiding z (m ⊗ d)).inv ≫ (α_ _ m d).inv
      rw [lineator_hom, halfBraiding_tensor_inv]
      simp⟩
  hom_inv_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
    (halfBraiding z m).hom_inv_id))
  inv_hom_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
    (halfBraiding z m).inv_hom_id))

/-- Tensoring on the left and on the right with the objects of the centre are isomorphic. -/
def ofCenterIso : RegularEnd.ofCenter (C := V) k ≅ bimoduleFunctors k :=
  NatIso.ofComponents (swapIso k) fun f => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
    halfBraiding_comm f m))

instance : (bimoduleFunctors (V := V) k).IsEquivalence :=
  Functor.isEquivalence_of_iso (ofCenterIso k)

end Linear

section Presentable

open PrTensor

variable {k : Type u} [Field k] (C : TensCat k)

local instance : MonoidalPreadditive C.carrier :=
  C.isPrTensor.monoidalPreadditiveB

local instance : MonoidalLinear k C.carrier :=
  C.isPrTensor.monoidalLinear

local instance (x : C.carrier) : PreservesFiniteColimits (tensorLeft x) :=
  haveI := C.isPrTensor.preservesColimits_tensorLeft x
  PreservesColimitsOfSize.preservesFiniteColimits _

local instance (x : C.carrier) : PreservesFiniteColimits (tensorRight x) :=
  haveI := C.isPrTensor.preservesColimits_tensorRight x
  PreservesColimitsOfSize.preservesFiniteColimits _

/-- Tensoring on the right with an object `z` of the Drinfeld centre, as an endomorphism of the
regular bimodule category: the left lineator is the associator, the right lineator moves the acting
object past `z` by the half-braiding. -/
def tensorRightHom (z : DrinfeldCenter C.carrier) :
    BimodCatB.regular C ⟶ BimodCatB.regular C :=
  ⟨bimoduleFunctor k z, C.isPrTensor.preservesColimits_tensorRight _⟩

/-- The functor and the lineators of tensoring with an object of the centre. -/
theorem tensorRightHom_apply (z : DrinfeldCenter C.carrier) (c m d : C.carrier) :
    (tensorRightHom C z).toBimoduleFunctor.toFunctor = tensorRight ((forget C.carrier).obj z) ∧
      δₗ (C := C.carrier) (tensorRightHom C z).toBimoduleFunctor.toFunctor c m =
        (α_ c m ((forget C.carrier).obj z)).hom ∧
      δᵣ (C := C.carrier) (tensorRightHom C z).toBimoduleFunctor.toFunctor m d =
        (α_ m d ((forget C.carrier).obj z)).hom ≫ m ◁ (halfBraiding z d).inv ≫
          (α_ m ((forget C.carrier).obj z) d).inv :=
  ⟨rfl, rfl, rfl⟩

/-- The functor `z ↦ (m ↦ m ⊗ z)` from the Drinfeld centre to the endomorphisms of the regular
bimodule category. -/
def centreFunctor :
    DrinfeldCenter C.carrier ⥤ (BimodCatB.regular C ⟶ BimodCatB.regular C) where
  obj := tensorRightHom C
  map := bimoduleMap k
  map_id := (bimoduleFunctors (V := C.carrier) k).map_id
  map_comp := (bimoduleFunctors (V := C.carrier) k).map_comp

instance : (centreFunctor C).Faithful where
  map_injective h := (bimoduleFunctors (V := C.carrier) k).map_injective h

instance : (centreFunctor C).Full where
  map_surjective η := (bimoduleFunctors (V := C.carrier) k).map_surjective η

instance : (centreFunctor C).EssSurj where
  mem_essImage F := by
    obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := bimoduleFunctors k)
      F.toBimoduleFunctor
    exact ⟨z, ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩

instance : (centreFunctor C).IsEquivalence where

/-- **The Drinfeld centre is the category of the endomorphisms of the regular bimodule category.**
The equivalence takes an object `z` of the centre to tensoring on the right with `z`. -/
def equivalence : DrinfeldCenter C.carrier ≌ (BimodCatB.regular C ⟶ BimodCatB.regular C) :=
  (centreFunctor C).asEquivalence

/-- An endomorphism of the regular bimodule category whose functor is tensoring with `x` exists
exactly when `x` underlies an object of the Drinfeld centre. -/
theorem exists_hom_iff (x : C.carrier) :
    (∃ F : BimodCatB.regular C ⟶ BimodCatB.regular C,
        Nonempty (F.toBimoduleFunctor.toFunctor ≅ tensorRight x)) ↔
      ∃ z : DrinfeldCenter C.carrier, Nonempty ((forget C.carrier).obj z ≅ x) := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    obtain ⟨z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := bimoduleFunctors k) F.toBimoduleFunctor
    refine ⟨z, ⟨(λ_ _).symm ≪≫ ?_ ≪≫ e.app (𝟙_ C.carrier) ≪≫ λ_ x⟩⟩
    exact ⟨i.hom.1.app (𝟙_ C.carrier), i.inv.1.app (𝟙_ C.carrier),
      congrArg (fun η : bimoduleFunctor k z ⟶ bimoduleFunctor k z => η.1.app (𝟙_ C.carrier))
        i.hom_inv_id,
      congrArg (fun η : F.toBimoduleFunctor ⟶ F.toBimoduleFunctor => η.1.app (𝟙_ C.carrier))
        i.inv_hom_id⟩
  · rintro ⟨z, ⟨e⟩⟩
    exact ⟨tensorRightHom C z, ⟨(tensoringRight C.carrier).mapIso e⟩⟩

end Presentable

end FurtherNotions.CentreHom
