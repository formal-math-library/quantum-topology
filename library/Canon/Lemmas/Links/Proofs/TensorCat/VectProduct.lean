/-
The two presentations of a finite tensor category as its Deligne tensor product with vector spaces.
-/
import Canon.Lemmas.Links.TensorCategory.VectModule
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Published.TensorCategory.VectProduct

/-!
# A finite tensor category as its Deligne tensor product with vector spaces

The published functor `Published.TensorCategory.vectProduct k C`, which exhibits a tensor category `C`
as `Vect ⊠ C`, sends the pair of a vector space `V` and an object `X` to `V ⊙ X`, a direct sum of copies
of `X`, one for each vector of a basis of `V`. The presentation `TensorCat.FinTensorCat.leftUnitProduct C`
of the proofs sends it to `T (X, V)`, where `T` is a tensoring of `C` by vector spaces, chosen among the
functors that are linear and right exact in each variable and isomorphic to the identity at the
one-dimensional space. The two monoidal functors are isomorphic, so that the published one has the
universal property of the Deligne tensor product as well.

## Main results

* `Published.Links.VectProduct.presentation`: the published functor presents `C` as `Vect ⊠ C`.
* `Published.Links.VectProduct.exists_iso`: it is isomorphic, as a monoidal functor, to the functor of the
  presentation of the proofs.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Module TensorCat TensorProduct

open Published.TensorCategory

universe w

namespace Published.Links.VectProduct

section Tensoring

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] (F : FGModuleCat.{w} k ⥤ C) [F.Additive] [F.Linear k] {X : C}
  (p : F.obj (𝟙_ (FGModuleCat.{w} k)) ≅ X) (V : FGModuleCat.{w} k)

/-- A linear functor `F` on vector spaces, with an isomorphism of `F k` with `X`, is isomorphic to
`V ↦ V ⊙ X`: the isomorphism takes `v ⊙ X` to the composite of `X ≅ F k` and the value of `F` at the
map from `k` to `V` given by `v`. -/
def comparison : copower V X ≅ F.obj V where
  hom := copowerDesc
    { toFun v := p.inv ≫ F.map (vectorHom V v)
      map_add' v v' := by rw [vectorHom_add, F.map_add, Preadditive.comp_add]
      map_smul' c v := by rw [vectorHom_smul, F.map_smul, Linear.comp_smul, RingHom.id_apply] }
  inv := ∑ i, F.map (coordinateHom V i) ≫ p.hom ≫ copowerι V X (finBasis k V i)
  hom_inv_id := copower_hom_ext fun v => by
    have h (i) : F.map (vectorHom V v) ≫ F.map (coordinateHom V i) =
        (finBasis k V).coord i v • 𝟙 (F.obj (𝟙_ (FGModuleCat.{w} k))) := by
      rw [← F.map_comp, vectorHom_comp, ← F.map_id, ← F.map_smul, ← vectorHom_unit]
      rfl
    simp only [copowerι_desc_assoc, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.comp_sum,
      Category.assoc, reassoc_of% h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Iso.inv_hom_id_assoc, Category.comp_id, ← map_smul, ← map_sum]
    exact congrArg _ ((finBasis k V).sum_repr v)
  inv_hom_id := by
    simp only [Preadditive.sum_comp, Category.assoc, copowerι_desc, LinearMap.coe_mk, AddHom.coe_mk,
      Iso.hom_inv_id_assoc, ← F.map_comp, ← F.map_sum, sum_coordinateHom_vectorHom, F.map_id]

/-- The value of the isomorphism at `v ⊙ X`. -/
@[reassoc]
theorem ι_comparison (v : V) :
    copowerι V X v ≫ (comparison F p V).hom = p.inv ≫ F.map (vectorHom V v) :=
  copowerι_desc _ v

end Tensoring

section FinTensorCat

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- A finite tensor category has finite direct sums. -/
theorem hasFiniteBiproducts : HasFiniteBiproducts C.carrier :=
  IsLocallyFinite.hasFiniteBiproducts k C.carrier

attribute [local instance] hasFiniteBiproducts

/-- The tensoring by vector spaces is additive in the vector space. -/
instance (X : C.carrier) : (C.vectTensoring.obj X).Additive :=
  (C.isRightExactBilinear_vectTensoring.1 X).1

/-- The tensoring by vector spaces is linear in the vector space. -/
instance (X : C.carrier) : (C.vectTensoring.obj X).Linear k :=
  (C.isRightExactBilinear_vectTensoring.1 X).2.1

/-- The isomorphism between the two functors. It takes `v ⊙ X` to the composite of `X ≅ T (X, k)` and
the value of `T (X, -)` at the map from `k` to `V` given by `v`. -/
def iso : (vectProduct k C.carrier).toFunctor ≅ C.leftUnitProduct.functor :=
  NatIso.ofComponents
    (fun x => comparison (C.vectTensoring.obj x.2) (C.vectTensoringUnit x.2) x.1)
    fun {x y} f => copower_hom_ext fun v => by
      change copowerι x.1 x.2 v ≫ copowerMap f.1 f.2 ≫ _ = copowerι x.1 x.2 v ≫ _ ≫
        (C.vectTensoring.obj x.2).map f.1 ≫ (C.vectTensoring.map f.2).app y.1
      rw [copowerι_map_assoc, ι_comparison, ι_comparison_assoc, ← Functor.map_comp_assoc,
        vectorHom_comp, NatTrans.naturality, unitIso_inv_naturality_assoc C.vectTensoringUnit
          C.vectTensoringUnit_naturality f.2]

/-- The isomorphism is compatible with the units. -/
theorem unit_comparison :
    (copowerUnit (k := k) (𝟙_ C.carrier)).inv ≫
        (comparison (C.vectTensoring.obj (𝟙_ C.carrier)) (C.vectTensoringUnit (𝟙_ C.carrier))
          (𝟙_ (FGModuleCat.{w} k))).hom =
      (C.vectTensoringUnit (𝟙_ C.carrier)).inv := by
  refine (ι_comparison _ _ _ _).trans ?_
  rw [vectorHom_unit, one_smul, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The isomorphism is compatible with the tensor products. -/
theorem tensor_comparison (V W : FGModuleCat.{w} k) (X Y : C.carrier) :
    (copowerTensor V W X Y).inv ≫
        (comparison (C.vectTensoring.obj (X ⊗ Y)) (C.vectTensoringUnit (X ⊗ Y)) (V ⊗ W)).hom =
      ((comparison (C.vectTensoring.obj X) (C.vectTensoringUnit X) V).hom ⊗ₘ
        (comparison (C.vectTensoring.obj Y) (C.vectTensoringUnit Y) W).hom) ≫
          vectTensorator C.isRightExactBilinear_vectTensoring C.tensor_bilinear
            C.vectTensoringUnit X Y V W := by
  rw [Iso.inv_comp_eq]
  refine copower_hom_ext₂ fun v w => ?_
  rw [copowerι_tensor_hom_assoc, ι_comparison, tensorHom_comp_tensorHom_assoc, ι_comparison,
    ι_comparison, ← tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_def' ((C.vectTensoring.obj X).map _), Category.assoc,
    vectTensorator_naturality_left, vectTensorator_naturality_right_assoc, vectTensorator_unit]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
    Category.id_comp]
  rw [← Functor.map_comp, ← Functor.map_comp, ← leftUnitor_inv_naturality_assoc, vectorHom_tmul_left]

/-- A functor isomorphic to a linear right exact one is linear and right exact. -/
private theorem rightExact_of_iso {A B : Type*} [Category A] [Category B] [Preadditive A]
    [Preadditive B] [Linear k A] [Linear k B] {F G : A ⥤ B} (e : F ≅ G)
    (h : F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F) :
    G.Additive ∧ G.Linear k ∧ PreservesFiniteColimits G := by
  obtain ⟨_, _, _⟩ := h
  refine ⟨Functor.additive_of_iso e, ⟨fun f r => ?_⟩,
    ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e⟩⟩
  rw [← NatIso.naturality_1 e (r • f), F.map_smul, Linear.smul_comp, Linear.comp_smul,
    NatIso.naturality_1]

/-- The presentation of a finite tensor category `C` as `Vect ⊠ C` by the published functor
`Published.TensorCategory.vectProduct`. It has the universal property of the Deligne tensor product
because it is isomorphic to the functor of the presentation of the proofs. -/
def presentation : FinTensorCat.Product (FinTensorCat.vect k) C C where
  functor := (vectProduct k C.carrier).toFunctor
  monoidal := (vectProduct k C.carrier).core.toMonoidal
  isDeligneTensorProduct := by
    have e := Functor.curry.mapIso (iso C).symm
    obtain ⟨hT, hex, huniq⟩ := C.leftUnitProduct.isDeligneTensorProduct
    refine ⟨⟨fun X => rightExact_of_iso (e.app X) (hT.1 X), fun Y => rightExact_of_iso
      (F := (Functor.curry.obj C.leftUnitProduct.functor).flip.obj Y)
      (NatIso.ofComponents (fun X => (e.app X).app Y)
        fun f => NatTrans.congr_app (e.hom.naturality f) Y) (hT.2 Y)⟩, hex, ?_⟩
    intro A _ _ _
    refine @Functor.isEquivalence_of_iso _ _ _ _ _ _ ?_ (huniq A)
    exact NatIso.ofComponents
      (fun G => Functor.FullyFaithful.preimageIso (ObjectProperty.fullyFaithfulι _)
        (Functor.isoWhiskerRight e ((Functor.whiskeringRight _ _ A).obj G.obj) :))
      fun β => Functor.FullyFaithful.map_injective (ObjectProperty.fullyFaithfulι _)
        (NatTrans.ext (funext fun X => NatTrans.ext (funext fun Y =>
          (β.hom.naturality ((e.hom.app X).app Y)).symm)))

/-- The monoidal functor `Published.TensorCategory.vectProduct`, which presents a finite tensor category
`C` as `Vect ⊠ C`, agrees with the one of `TensorCat.FinTensorCat.leftUnitProduct`: there is an
isomorphism between them that is compatible with their monoidal structures. -/
theorem exists_iso :
    ∃ e : (presentation C).functor ≅ C.leftUnitProduct.functor, NatTrans.IsMonoidal e.hom :=
  ⟨iso C, unit_comparison C, fun x y => tensor_comparison C x.1 y.1 x.2 y.2⟩

end FinTensorCat

end Published.Links.VectProduct
