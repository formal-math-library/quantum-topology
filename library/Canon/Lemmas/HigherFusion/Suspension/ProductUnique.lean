import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Restriction
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingTransportChain
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.HigherFusion.Suspension.Extension
import Canon.Lemmas.HigherFusion.Suspension.InclusionEquivalence
import Canon.Lemmas.TensorCat.Suspension.BoxFields
import Canon.Lemmas.TensorCat.Suspension.ModLinear

/-!
# Monoidal structures for which the inclusion of the delooping is monoidal

Let every object of a monoidal bicategory `M` be a retract of the image of the point under a
monoidal homomorphism `H` out of the delooping of a braided category `B`.  A pseudofunctor out of
`M` whose composite with `H` is monoidal is itself monoidal, if the unit of the target has scalar
endomorphisms.

For a braided fusion category `B` this compares the monoidal structures on its module categories for
which the inclusion of the delooping is monoidal.  Their product is the one given by universal
balanced functors, and the identity is monoidal between any two of them.

## Main results

* `FurtherTheory.exists_monoidalHomomorphism_of_delooping`: a pseudofunctor that is monoidal on a
  delooping is monoidal.
* `FurtherTheory.nonempty_equivalence_tensor_of_inclusion`: the product of a structure for which the
  inclusion is monoidal.
* `FurtherTheory.exists_monoidalHomomorphism_of_tensor`: the product fixes the structure.
* `FurtherTheory.exists_monoidalHomomorphism_of_inclusion`: the identity is monoidal from a
  structure with this product to every structure for which the inclusion is monoidal.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ v' u'

open CategoryTheory Bicategory MonoidalCategory HigherFusion HigherFusion.Reduction
open CategoryTheory.Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

/-- The monoidal bicategory of the chosen products is linear. -/
theorem Suspension.isLinear_monoidalBicategory {k : Type w} [Field k] {A : Type u}
    [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A]
    [MonoidalLinear k A] [BraidedCategory A] [TensorCat.IsFiniteAbelian k A]
    [TensorCat.IsSemisimple A] (P : TensorCat.Suspension.Products.{w, v, u} k A) :
    P.monoidalBicategory.IsLinear k where
  toLocallyLinear := SemisimpleModuleCat.locallyLinear
  map₂_add_smul_right η θ θ' c := P.tensorHom₂_add_smul_right η θ θ' c
  map₂_add_smul_left η η' θ c := P.tensorHom₂_add_smul_left η η' θ c

section Inclusion

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable (k : Type w) [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [TensorCat.IsFusion k B]

/-- The inclusion of the delooping is linear on morphisms. -/
theorem inclusion_map₂_smul {a b : MonoidalSingleObj B} {x y : a ⟶ b} (c : k)
    (f : (x : B) ⟶ y) :
    (Suspension.inclusion k B).map₂ (show x ⟶ y from c • f) =
      c • (Suspension.inclusion k B).map₂ f := by
  refine TensorCat.Suspension.regularHom_ext ?_
  exact MonoidalLinear.smul_whiskerRight c (Quiver.Hom.mop f) _

/-- The endomorphisms of the identity of the regular module category are the scalars. -/
theorem exists_eq_smul_id_inclusion_obj (a : MonoidalSingleObj B)
    (z : 𝟙 ((Suspension.inclusion k B).obj a) ⟶ 𝟙 ((Suspension.inclusion k B).obj a)) :
    ∃ c : k, z = c • 𝟙 (𝟙 ((Suspension.inclusion k B).obj a)) := by
  let F := Suspension.inclusion k B
  have := Suspension.inclusion_mapFunctor_isEquivalence k B a a
  obtain ⟨d, hd⟩ := (F.mapFunctor a a).map_surjective
    ((F.mapId a).hom ≫ z ≫ (F.mapId a).inv)
  obtain ⟨c, hc⟩ := (TensorCat.IsFusion.unit_end (k := k) (C := B)).2 d
  refine ⟨c, ?_⟩
  have h : F.map₂ d = c • 𝟙 (F.map (𝟙 a)) := by
    have h' : d = (show (𝟙 a : a ⟶ a) ⟶ 𝟙 a from c • (𝟙 (𝟙_ B))) := hc.symm
    rw [h', inclusion_map₂_smul]
    exact congrArg (c • ·) (F.map₂_id _)
  rw [← cancel_epi (F.mapId a).hom, ← cancel_mono (F.mapId a).inv]
  calc _ = F.map₂ d := (Category.assoc _ _ _).trans hd.symm
    _ = _ := by
      rw [h]
      simp only [Linear.comp_smul, Linear.smul_comp]
      exact congrArg (c • ·) ((congrArg (· ≫ _) (Category.comp_id _)).trans
        (Iso.hom_inv_id _)).symm

end Inclusion

end HigherFusion

namespace FurtherTheory

section Linear

variable {k : Type w} [Field k] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {M M' : MonoidalBicategory D}

/-- A monoidal structure whose product is equivalent to that of a linear one is linear. -/
theorem isLinear_of_equivalence (h : M'.IsLinear k) (e : Bicategory.Equivalence M'.tensor M.tensor) :
    M.IsLinear k := by
  have hl := h.toLocallyLinear
  have key {a b a' b' : D} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (θ : f' ⟶ g') :
      M.tensorHom₂ η θ ▷ e.inv.app (b, b') = (e.inv.naturality (f ×ₘ f')).hom ≫
        e.inv.app (a, a') ◁ M'.tensorHom₂ η θ ≫ (e.inv.naturality (g ×ₘ g')).inv := by
    have := e.inv.naturality_naturality (a := (a, a')) (b := (b, b')) (f := f ×ₘ f') (g := g ×ₘ g')
      (η ×ₘ θ)
    rw [← reassoc_of% this, Iso.hom_inv_id, Category.comp_id]
  have inj {a b a' b' : D} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
      {s t : M.tensorHom f f' ⟶ M.tensorHom g g'}
      (hst : s ▷ e.inv.app (b, b') = t ▷ e.inv.app (b, b')) : s = t := by
    obtain ⟨p, ⟨u⟩, -⟩ := (TensorComparison.isEquivalence_app e (b, b')).2
    exact eq_of_whiskerRight u.symm hst
  exact
    { toLocallyLinear := hl
      map₂_add_smul_right := fun η θ θ' c => inj (by
        rw [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight, key, key, key,
          h.map₂_add_smul_right, LocallyLinear.whiskerLeft_add (k := k),
          LocallyLinear.whiskerLeft_smul]
        simp [Preadditive.comp_add, Preadditive.add_comp])
      map₂_add_smul_left := fun η η' θ c => inj (by
        rw [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.smul_whiskerRight, key, key, key,
          h.map₂_add_smul_left, LocallyLinear.whiskerLeft_add (k := k),
          LocallyLinear.whiskerLeft_smul]
        simp [Preadditive.comp_add, Preadditive.add_comp]) }

end Linear

section Delooping

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₁} [Bicategory.{w₁, v₁} M] {MM : MonoidalBicategory M}
  {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  (H : MonoidalHomomorphism (interchangeDelooping B) MM)
  (K : MonoidalHomomorphism (interchangeDelooping B) MD) (G : M ⥤ᵖ D)
  (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G)
  (hτ : ∀ x, Bicategory.IsEquivalence (τ.app x))

include τ hτ in
/-- The tensor products of the images of a delooping compare through `G`. -/
theorem exists_tensorComparison_of_delooping :
    ∃ t : (H.toPseudofunctor.prod H.toPseudofunctor).comp ((G.prod G).comp MD.tensor) ⟶
        (H.toPseudofunctor.prod H.toPseudofunctor).comp (MM.tensor.comp G),
      ∀ X, Bicategory.IsEquivalence (t.app X) := by
  let s : (K.toPseudofunctor.prod K.toPseudofunctor).comp MD.tensor ⟶
      (H.toPseudofunctor.prod H.toPseudofunctor).comp ((G.prod G).comp MD.tensor) :=
    assocTarget (P := H.toPseudofunctor.prod H.toPseudofunctor) (Q := G.prod G) (T := MD.tensor)
      (postWhisker (prodTransformation τ τ) MD.tensor)
  have hs : ∀ X, Bicategory.IsEquivalence (s.app X) := fun X =>
    isEquivalence_map MD.tensor
      (isEquivalence_prod (hτ X.1) (hτ X.2))
  obtain ⟨s', hs'⟩ := exists_inverse_transformation s hs
  let χ : (deloopTensor B).comp H.toPseudofunctor ⟶
      (H.toPseudofunctor.prod H.toPseudofunctor).comp MM.tensor := H.χ.inv
  let χ' : (K.toPseudofunctor.prod K.toPseudofunctor).comp MD.tensor ⟶
      (deloopTensor B).comp K.toPseudofunctor := K.χ.hom
  refine ⟨s' ≫ χ' ≫
    (assocTarget' (preWhisker (deloopTensor B) τ) ≫ assocTarget (postWhisker χ G)), fun X => ?_⟩
  exact (hs' X).comp (Bicategory.IsEquivalence.comp (TensorComparison.isEquivalence_app K.χ X).1
    ((hτ _).comp (isEquivalence_map G
      (TensorComparison.isEquivalence_app H.χ X).2)))

variable {k : Type w} [Field k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [LocallyLinear k D]

include τ hτ in
/-- **A pseudofunctor that is monoidal on a delooping is monoidal**, if the source is generated by
the image of the point and the unit of the target has scalar endomorphisms. -/
theorem exists_monoidalHomomorphism_of_delooping
    [(H.toPseudofunctor.mapFunctor (MonoidalSingleObj.star B)
      (MonoidalSingleObj.star B)).IsEquivalence]
    (r : ∀ X, Nonempty (PointRetraction (H.obj (MonoidalSingleObj.star B)) X))
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (hMD : MD.IsLinear k)
    (hI : ∀ z : 𝟙 MD.tensorUnit.unit ⟶ 𝟙 MD.tensorUnit.unit,
      ∃ c : k, z = c • 𝟙 (𝟙 MD.tensorUnit.unit)) :
    ∃ L : MonoidalHomomorphism MM MD, L.toPseudofunctor = G := by
  obtain ⟨t, ht⟩ := exists_tensorComparison_of_delooping H K G τ hτ
  let F := H.toPseudofunctor
  let o := MonoidalSingleObj.star B
  have : ((F.prod F).mapFunctor (o, o) (o, o)).IsEquivalence :=
    { faithful := ⟨fun h => Prod.ext
        ((F.mapFunctor _ _).map_injective (congrArg Prod.fst h))
        ((F.mapFunctor _ _).map_injective (congrArg Prod.snd h))⟩
      full := ⟨fun η => ⟨((F.mapFunctor _ _).preimage η.1, (F.mapFunctor _ _).preimage η.2),
        Prod.ext ((F.mapFunctor _ _).map_preimage η.1) ((F.mapFunctor _ _).map_preimage η.2)⟩⟩
      essSurj := ⟨fun Y =>
        ⟨((F.mapFunctor _ _).objPreimage Y.1, (F.mapFunctor _ _).objPreimage Y.2),
        ⟨Iso.prod ((F.mapFunctor _ _).objObjPreimageIso Y.1)
          ((F.mapFunctor _ _).objObjPreimageIso Y.2)⟩⟩⟩ }
  obtain ⟨χ, hχ⟩ := PointTrans.exists_trans_of_comp (F.prod F) (o, o) t
    (fun X => (r X.1).some.prod (r X.2).some) hD (ht _)
  let ι : MD.tensorUnit.unit ⟶ G.obj MM.tensorUnit.unit :=
    K.ι.hom ≫ τ.app o ≫ G.map H.ι.inv
  have hι : Bicategory.IsEquivalence ι :=
    Bicategory.IsEquivalence.comp ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩
      ((hτ o).comp (isEquivalence_map G ⟨H.ι.hom, ⟨H.ι.counit.symm⟩, ⟨H.ι.unit.symm⟩⟩))
  let e : PointRetraction MM.tensorUnit.unit (F.obj o) :=
    ⟨H.ι.hom, H.ι.inv, H.ι.counit.inv, H.ι.counit.hom, H.ι.counit.inv_hom_id⟩
  exact exists_monoidalHomomorphism
    (fun X => (nonempty_pointRetraction_trans e (r X).some).some) hI hι hMD χ hχ

end Delooping

/-- A transformation into `H`, into `H` followed by the identity. -/
def intoCompId {A : Type*} [Bicategory A] {D : Type*} [Bicategory D] {F H : A ⥤ᵖ D} (η : F ⟶ H) :
    F ⟶ H.comp (Pseudofunctor.id D) where
  app a := η.app a
  naturality f := η.naturality f
  naturality_naturality θ := η.naturality_naturality θ
  naturality_id a := Eq.trans (congrArg (fun z => (η.naturality (𝟙 a)).hom ≫ η.app a ◁ z)
    (Category.comp_id (H.mapId a).hom)) (η.naturality_id a)
  naturality_comp f g := Eq.trans (congrArg (fun z => (η.naturality (f ≫ g)).hom ≫ η.app _ ◁ z)
    (Category.comp_id (H.mapComp f g).hom)) (η.naturality_comp f g)

section Modules

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable (k : Type w) [Field k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [TensorCat.IsFusion k B]
  {M M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
  (P : TensorCat.Suspension.Products.{w, v, max u v} k Bᴹᵒᵖ)

/-- The unit of a structure whose product is that of chosen products is the regular module
category. -/
theorem exists_isEquivalence_regular_unit (e : Bicategory.Equivalence P.tensor M.tensor) :
    ∃ ι : TensorCat.Suspension.regular k Bᴹᵒᵖ ⟶ M.tensorUnit.unit, Bicategory.IsEquivalence ι :=
  ⟨M.tensorUnit.rInvApp _ ≫ e.inv.app (TensorCat.Suspension.regular k Bᴹᵒᵖ, M.tensorUnit.unit) ≫
      P.monoidalBicategory.tensorUnit.lApp M.tensorUnit.unit,
    (TensorComparison.isEquivalence_app M.tensorUnit.rightUnitor _).2.comp
      ((TensorComparison.isEquivalence_app e _).2.comp
        (TensorComparison.isEquivalence_app P.monoidalBicategory.tensorUnit.leftUnitor _).1)⟩

variable [IsAlgClosed k] [CharZero k]

/-- **A monoidal structure of module categories is fixed by its product**: the identity is monoidal
between two structures whose products are that of chosen products. -/
theorem exists_monoidalHomomorphism_of_tensor (e : Bicategory.Equivalence P.tensor M.tensor)
    (e' : Bicategory.Equivalence P.tensor M'.tensor) :
    ∃ L : MonoidalHomomorphism M M', L.toPseudofunctor = Pseudofunctor.id _ := by
  have hl := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  obtain ⟨ι, q, ⟨a⟩, ⟨b⟩⟩ := exists_isEquivalence_regular_unit k P e
  obtain ⟨ι', q', ⟨a'⟩, ⟨b'⟩⟩ := exists_isEquivalence_regular_unit k P e'
  let r : PointRetraction M.tensorUnit.unit (TensorCat.Suspension.regular k Bᴹᵒᵖ) :=
    ⟨q, ι, a.hom, a.inv, a.hom_inv_id⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ((Pseudofunctor.id _).prod (Pseudofunctor.id _)).comp M'.tensor ⟶
      M.tensor.comp (Pseudofunctor.id _), ∀ X, Bicategory.IsEquivalence (χ.app X) := by
    rw [Pseudofunctor.comp_id, show ((Pseudofunctor.id _).prod (Pseudofunctor.id _)).comp M'.tensor =
      M'.tensor from Pseudofunctor.id_comp M'.tensor]
    exact ⟨e'.inv ≫ e.hom, fun X => (TensorComparison.isEquivalence_app e' X).2.comp
      (TensorComparison.isEquivalence_app e X).1⟩
  exact exists_monoidalHomomorphism
    (fun X => (nonempty_pointRetraction_trans r
      (exists_pointRetraction_regular.{w, v, u} k Bᴹᵒᵖ X).choose).some)
    (fun z => exists_eq_smul (exists_eq_smul_id_inclusion_obj k (MonoidalSingleObj.star B))
      ⟨q', ⟨a'⟩, ⟨b'⟩⟩ (isEquivalence_id _) (Iso.refl _) z)
    (Bicategory.IsEquivalence.comp ⟨ι', ⟨b'.symm⟩, ⟨a'.symm⟩⟩ ⟨q, ⟨a⟩, ⟨b⟩⟩)
    (isLinear_of_equivalence (Suspension.isLinear_monoidalBicategory P) e') χ hχ

section Inclusion

variable (F : MonoidalHomomorphism (interchangeDelooping B) M')
  (i : Bicategory.Equivalence F.toPseudofunctor (Suspension.inclusion k B))

include i

/-- The identity of the module categories is monoidal, from a structure for which the inclusion of
the delooping is monoidal to that of any chosen products. -/
theorem exists_monoidalHomomorphism_to_products :
    ∃ L : MonoidalHomomorphism M' P.monoidalBicategory,
      L.toPseudofunctor = Pseudofunctor.id _ := by
  have hl := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  let o := MonoidalSingleObj.star B
  have := Suspension.inclusion_mapFunctor_isEquivalence k B o o
  have := isEquivalence_mapFunctor_of_equivalence i o o
  have hD : ∀ X Y : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ, IsIdempotentComplete (X ⟶ Y) :=
    fun X Y => by
      have := ((SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} (k := k)
        (A := Bᴹᵒᵖ)).isFiniteSemisimple X Y).1
      infer_instance
  obtain ⟨p, ⟨a⟩, ⟨b⟩⟩ := (TensorComparison.isEquivalence_app i o).1
  let e : PointRetraction (F.obj o) (TensorCat.Suspension.regular k Bᴹᵒᵖ) :=
    ⟨i.hom.app o, p, b.inv, b.hom, b.inv_hom_id⟩
  exact exists_monoidalHomomorphism_of_delooping F (Suspension.extension k B P)
    (Pseudofunctor.id _) (intoCompId i.inv)
    (fun x => (TensorComparison.isEquivalence_app i x).2)
    (fun X => nonempty_pointRetraction_trans e
      (exists_pointRetraction_regular.{w, v, u} k Bᴹᵒᵖ X).choose) hD
    (Suspension.isLinear_monoidalBicategory P)
    (exists_eq_smul_id_inclusion_obj k o)

/-- The product of a structure for which the inclusion of the delooping is monoidal is that of any
chosen products. -/
theorem nonempty_equivalence_tensor_of_inclusion :
    Nonempty (Bicategory.Equivalence P.tensor M'.tensor) := by
  obtain ⟨L, hL⟩ := exists_monoidalHomomorphism_to_products.{w, v, u} k P F i
  have e := L.χ
  rw [hL, Pseudofunctor.comp_id] at e
  exact ⟨Pseudofunctor.id_comp P.tensor ▸ e⟩

/-- **The structure of the module categories is fixed by the delooping**: the identity is monoidal
from a structure whose product is that of chosen products to every structure for which the inclusion
of the delooping is monoidal. -/
theorem exists_monoidalHomomorphism_of_inclusion
    (e : Bicategory.Equivalence P.tensor M.tensor) :
    ∃ L : MonoidalHomomorphism M M', L.toPseudofunctor = Pseudofunctor.id _ :=
  have ⟨e'⟩ := nonempty_equivalence_tensor_of_inclusion.{w, v, u} k P F i
  exists_monoidalHomomorphism_of_tensor.{w, v, u} k P e e'

end Inclusion

end Modules

end FurtherTheory

end
