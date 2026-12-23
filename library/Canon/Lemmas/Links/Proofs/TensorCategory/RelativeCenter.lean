import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.CenterOverLinear
import Canon.Published.TensorCategory.RelativeCenter

/-!
# Fusion categories over a symmetric category and their relative centres

A fusion category over a symmetric fusion category `E` is a fusion category with a braided full
embedding of `E` in its Drinfeld centre. The library has two presentations: the structure
`Published.TensorCategory.FusionCategoryOver` on a fusion category, whose embedding is additive and
linear, and the bundled `CategoryTheory.FusionCatOver`, whose embedding need not be linear. Each has
its relative centre, the centralizer of `E` in the Drinfeld centre, a braided category over `E`.

This file shows that the fusion categories over `E` of the first kind are exactly those of the
second kind whose embedding is additive and linear, and that the relative centres of the two are
equal, with all their structure. A field automorphism gives an example whose embedding is not
linear.

## Main definitions

* `Published.Links.RelativeCenter.toFusionCategoryOver`: a `CategoryTheory.FusionCatOver` with a
  linear embedding as a `Published.TensorCategory.FusionCategoryOver`.
* `Published.Links.RelativeCenter.fusionCategoryOverEquiv`: the bijection of the two kinds.

## Main results

* `Published.Links.RelativeCenter.fusionCategoryOverEquiv_apply`: the bijection is
  `CategoryTheory.FusionCatOver.ofOverSymmetric`.
* `Published.Links.RelativeCenter.centerOver_eq`: the relative centres are equal as braided monoidal
  categories.
* `Published.Links.RelativeCenter.centerOverη_eq`: so are the embeddings of `E`, with their braided
  structures.
* `Published.Links.RelativeCenter.centerOverBraidedOver_eq`: so are the relative centres as linear
  braided categories over `E`.
* `Published.Links.RelativeCenter.exists_not_linear`: embeddings that are not linear.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

noncomputable section

universe w v u v₁ u₁

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Published.Links.RelativeCenter

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]

section Package

variable [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The full subcategory of the Drinfeld centre on a class `P` of objects which contains the values
of a braided functor from `E`, with all its structure of a braided category over `E`. -/
def package (I : Preadditive (DrinfeldCenter C)) (L : Linear k (DrinfeldCenter C))
    (P : ObjectProperty (DrinfeldCenter C)) (_ : P.IsMonoidal) (T : E ⥤ DrinfeldCenter C)
    (_ : T.Braided) (_ : T.Additive) (_ : T.Linear k) (hP : ∀ X, P (T.obj X))
    (hc : ∀ X, BraidedCategory.mugerCenter P.FullSubcategory ((P.lift T hP).obj X)) :
    (Z : Type max u v) × (_ : Category.{v} Z) × (_ : Preadditive Z) × (_ : Linear k Z) ×
      (_ : MonoidalCategory Z) × (_ : BraidedCategory Z) × BraidedCategoryOver k E Z :=
  ⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    { toFunctor := P.lift T hP
      braided :=
        { toMonoidal := SubcategoryLift.monoidal P T hP
          braided := fun X Y =>
            ObjectProperty.hom_ext _ (Functor.Braided.braided (F := T) X Y) }
      additive := SubcategoryLift.additive _ T _
      linear := SubcategoryLift.linear _ T _
      obj_mem_mugerCenter := hc }⟩

/-- The braided category over `E` on a class of objects depends only on the class and on the linear
structure of the Drinfeld centre. -/
theorem package_congr {I I' : Preadditive (DrinfeldCenter C)}
    {L : @Linear k _ (DrinfeldCenter C) _ I} {L' : @Linear k _ (DrinfeldCenter C) _ I'}
    {P P' : ObjectProperty (DrinfeldCenter C)} {hM hM'} {T : E ⥤ DrinfeldCenter C} {hT : T.Braided}
    {hA hA' hL hL' hP hP' hc hc'}
    (h : (⟨I, L⟩ : (_ : Preadditive (DrinfeldCenter C)) × Linear k (DrinfeldCenter C)) = ⟨I', L'⟩)
    (h' : P = P') :
    package I L P hM T hT hA hL hP hc = package I' L' P' hM' T hT hA' hL' hP' hc' := by
  cases h
  cases h'
  rfl

/-- The linear structure of the centre `CategoryTheory.Center` is that of
`TensorCat.DrinfeldCenter`. -/
theorem center_linear_eq [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] :
    (⟨Center.instPreadditive, Center.instLinear k⟩ :
      (_ : Preadditive (Center C)) × Linear k (Center C)) =
      ⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k⟩ := by
  have key (P : Preadditive (DrinfeldCenter C)) (L : Linear k (DrinfeldCenter C))
      (h : DrinfeldCenter.IsInherited k C) :
      (⟨P, L⟩ : (_ : Preadditive (DrinfeldCenter C)) × Linear k (DrinfeldCenter C)) =
        ⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k⟩ := by
    obtain rfl := h.preadditive_eq
    rw [h.linear_eq]
  exact key Center.instPreadditive (Center.instLinear k) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end Package

variable [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E]

section Over

variable [SymmetricCategory E]

/-- A fusion category over `E` in the sense of `CategoryTheory.FusionCatOver`, whose embedding of
`E` is additive and linear, as one in the sense of `Published.TensorCategory.FusionCategoryOver`:
the same fusion category with the same braided functor. -/
def toFusionCategoryOver (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive]
    [(A.T.toFunctor ⋙ Center.forget A.carrier).Linear k] :
    TensorCategory.FusionCategoryOver k E A.carrier where
  toFusionCategoryOverSymmetric := A.toOverSymmetric
  full := A.full
  faithful := A.faithful

variable (k E) in
/-- The fusion categories with a `Published.TensorCategory.FusionCategoryOver` correspond to the
fusion categories over `E` in the sense of `CategoryTheory.FusionCatOver` whose embedding is
additive and linear. -/
def fusionCategoryOverEquiv :
    (Σ C : FusionCat.{w, v, u} k, TensorCategory.FusionCategoryOver k E C.carrier) ≃
      {A : FusionCatOver.{w, v, u, v₁, u₁} k E //
        (A.T.toFunctor ⋙ Center.forget A.carrier).Additive ∧
          (A.T.toFunctor ⋙ Center.forget A.carrier).Linear k} where
  toFun S :=
    haveI := S.2.full
    haveI := S.2.faithful
    ⟨FusionCatOver.ofOverSymmetric S.1 S.2.toFusionCategoryOverSymmetric, S.2.additive, S.2.linear⟩
  invFun A :=
    haveI := A.2.1
    haveI := A.2.2
    ⟨A.1.toFusionCat, toFusionCategoryOver A.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **`CategoryTheory.FusionCatOver.ofOverSymmetric` agrees with
`Published.TensorCategory.FusionCategoryOver`.** The fusion category over `E` that
`CategoryTheory.FusionCatOver.ofOverSymmetric` makes of a fusion category `C` with a fully faithful
central functor from `E` is `C` with the corresponding structure
`Published.TensorCategory.FusionCategoryOver`: this is the bijection `fusionCategoryOverEquiv`. -/
theorem fusionCategoryOverEquiv_apply (C : FusionCat.{w, v, u} k)
    (F : FusionCategoryOverSymmetric k E C.carrier) [h : F.toFunctor.Full]
    [h' : F.toFunctor.Faithful] :
    (fusionCategoryOverEquiv k E ⟨C, { F with full := h, faithful := h' }⟩ :
      FusionCatOver.{w, v, u, v₁, u₁} k E) = FusionCatOver.ofOverSymmetric C F :=
  rfl

variable (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
  [(A.T.toFunctor ⋙ Center.forget A.carrier).Additive]
  [(A.T.toFunctor ⋙ Center.forget A.carrier).Linear k]

/-- The classes of objects of the two relative centres are equal. -/
theorem centerOver_eq_relativeCenter :
    A.centerOver = (toFusionCategoryOver A).relativeCenter := by
  ext Z
  rw [A.centerOver_iff_essImage]
  exact ⟨fun h Y hY => Centralize.symm (h hY), fun h Y hY => Centralize.symm (h Y hY)⟩

/-- **The relative centres are equal.** Let `A` be a fusion category over `E` with an additive and
linear embedding. Its relative centre `CategoryTheory.FusionCatOver.CenterOver` is the relative
centre `Published.TensorCategory.FusionCategoryOver.relativeCenter`, with the same morphisms, the
same tensor product and the same braiding. -/
theorem centerOver_eq :
    (⟨A.CenterOver, inferInstance, inferInstance, inferInstance⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × BraidedCategory Z) =
      ⟨(toFusionCategoryOver A).relativeCenter.FullSubcategory, inferInstance, inferInstance,
        inferInstance⟩ := by
  have key (P P' : ObjectProperty (DrinfeldCenter A.carrier)) (_ : P.IsMonoidal)
      (_ : P'.IsMonoidal) (h : P = P') :
      (⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance⟩ :
        (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × BraidedCategory Z) =
        ⟨P'.FullSubcategory, inferInstance, inferInstance, inferInstance⟩ := by
    cases h
    rfl
  exact key _ _ A.centerOver_isMonoidal inferInstance (centerOver_eq_relativeCenter A)

variable [IsAlgClosed k] [CharZero k]

/-- **The relative centres are equal as braided categories over `E`.** Let `A` be a fusion category
over `E` with an additive and linear embedding, over an algebraically closed field of characteristic
zero. Its relative centre with the structure `CategoryTheory.FusionCatOver.centerOverBraidedOver`
and that with the structure `Published.TensorCategory.FusionCategoryOver.relativeCenterOver` are the
same: the categories, their linear structures, tensor products and braidings, and the embeddings of
`E` with their braided structures. -/
theorem centerOverBraidedOver_eq :
    (⟨A.CenterOver, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      A.centerOverBraidedOver⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : Preadditive Z) × (_ : Linear k Z) ×
        (_ : MonoidalCategory Z) × (_ : BraidedCategory Z) × BraidedCategoryOver k E Z) =
      ⟨(toFusionCategoryOver A).relativeCenter.FullSubcategory, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance,
        (toFusionCategoryOver A).relativeCenterOver.toBraidedCategoryOver⟩ :=
  package_congr (hM := A.centerOver_isMonoidal) (hM' := inferInstance)
    (T := (toFusionCategoryOver A).toCenter) (hT := inferInstance) (hA := A.T_additive)
    (hA' := inferInstance) (hL := A.T_linear) (hL' := inferInstance) (hP := A.T_obj_mem_centerOver)
    (hP' := (toFusionCategoryOver A).relativeCenter_toCenter_obj)
    (hc := A.isTransparent_centerOverη_obj)
    (hc' := (toFusionCategoryOver A).relativeCenterOver.obj_mem_mugerCenter)
    center_linear_eq (centerOver_eq_relativeCenter A)

/-- **The embeddings of `E` in the relative centres are equal.** The functor
`CategoryTheory.FusionCatOver.centerOverη` with the braided structure
`CategoryTheory.FusionCatOver.centerOverηBraided` is the functor of
`Published.TensorCategory.FusionCategoryOver.relativeCenterOver` with its braided structure, on
equal braided monoidal categories. -/
theorem centerOverη_eq :
    (⟨A.CenterOver, inferInstance, inferInstance, inferInstance, A.centerOverη,
      A.centerOverηBraided⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) ×
        (_ : BraidedCategory Z) × (F : E ⥤ Z) × F.Braided) =
      ⟨(toFusionCategoryOver A).relativeCenter.FullSubcategory, inferInstance, inferInstance,
        inferInstance, (toFusionCategoryOver A).relativeCenterOver.toFunctor,
        (toFusionCategoryOver A).relativeCenterOver.braided⟩ :=
  congrArg (fun p : (Z : Type max u v) × (_ : Category.{v} Z) × (_ : Preadditive Z) ×
      (_ : Linear k Z) × (_ : MonoidalCategory Z) × (_ : BraidedCategory Z) ×
        BraidedCategoryOver k E Z =>
    match p with
    | ⟨Z, _, _, _, _, _, B⟩ => (⟨Z, inferInstance, inferInstance, inferInstance, B.toFunctor,
        B.braided⟩ : (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) ×
          (_ : BraidedCategory Z) × (F : E ⥤ Z) × F.Braided)) (centerOverBraidedOver_eq A)

/-- **The monoidal structures of the embeddings of `E` in the relative centres are equal**: that of
`CategoryTheory.FusionCatOver.centerOverηCoreMonoidal` and that of the functor of
`Published.TensorCategory.FusionCategoryOver.relativeCenterOver`. -/
theorem centerOverηCoreMonoidal_eq :
    (⟨A.CenterOver, inferInstance, inferInstance, A.centerOverη,
      A.centerOverηCoreMonoidal.toMonoidal⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × (F : E ⥤ Z) ×
        F.Monoidal) =
      ⟨(toFusionCategoryOver A).relativeCenter.FullSubcategory, inferInstance, inferInstance,
        (toFusionCategoryOver A).relativeCenterOver.toFunctor,
        (toFusionCategoryOver A).relativeCenterOver.braided.toMonoidal⟩ :=
  congrArg (fun p : (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) ×
      (_ : BraidedCategory Z) × (F : E ⥤ Z) × F.Braided =>
    (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.toMonoidal⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × (F : E ⥤ Z) ×
        F.Monoidal)) (centerOverη_eq A)

end Over

section Twisted

variable (σ : k ≃+* k) (E)

/-- The linear structure of a category in which the scalars act through a field automorphism. -/
@[instance_reducible]
def twistedLinear (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E] : Linear k E where
  homModule _ _ := Module.compHom _ σ.toRingHom
  smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (σ r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (σ r) g

omit [RigidCategory E] [IsFusionCategory k E] in
/-- The tensor product stays linear when the scalars act through a field automorphism. -/
theorem monoidalLinear_twistedLinear :
    @MonoidalLinear k _ E _ _ (twistedLinear σ E) _ _ :=
  @MonoidalLinear.mk k _ E _ _ (twistedLinear σ E) _ _
    (fun X _ _ r f => MonoidalLinear.whiskerLeft_smul X (σ r) f)
    fun r _ _ f X => MonoidalLinear.smul_whiskerRight (σ r) f X

/-- A fusion category stays one when the scalars act through a field automorphism. -/
theorem isFusionCategory_twistedLinear :
    @IsFusionCategory k _ E _ _ (twistedLinear σ E) _ _ (monoidalLinear_twistedLinear E σ) _ := by
  have h : IsFusionCategory k E := inferInstance
  have hr (X Y : E) : @Module.rank k (X ⟶ Y) _ _ (Module.compHom _ σ.toRingHom) =
      Module.rank k (X ⟶ Y) :=
    (@rank_eq_of_equiv_equiv k k (X ⟶ Y) (X ⟶ Y) _ _ _ _ _ (Module.compHom _ σ.toRingHom)
      σ.symm (AddEquiv.refl _) σ.symm.bijective fun r m =>
        congrArg (· • m) (σ.apply_symm_apply r).symm).symm
  refine @IsFusionCategory.mk k _ E _ _ (twistedLinear σ E) _ _ (monoidalLinear_twistedLinear E σ) _
    (@IsMultifusionCategory.mk k _ E _ _ (twistedLinear σ E) _ _ (monoidalLinear_twistedLinear E σ)
      _ (fun X Y => ?_) h.exists_iso_biproduct_simple h.exists_simple_representatives)
    ((congrArg Cardinal.toNat (hr _ _)).trans h.finrank_end_tensorUnit)
  have := h.finiteDimensional_hom X Y
  have hlt := (hr X Y).trans_lt (Module.rank_lt_aleph0 k _)
  let _ : Module k (X ⟶ Y) := Module.compHom _ σ.toRingHom
  exact Module.rank_lt_aleph0_iff.1 hlt

/-- The two notions of a fusion category over `E` differ: if `k` has an automorphism other than the
identity, for instance the complex conjugation, then there is a `CategoryTheory.FusionCatOver` whose
embedding of `E` is not linear, and which is therefore no
`Published.TensorCategory.FusionCategoryOver`. It is `E` itself, with the scalars acting through the
automorphism. -/
theorem exists_not_linear [SymmetricCategory E] (hσ : σ ≠ RingEquiv.refl k) :
    ∃ A : FusionCatOver.{w, v₁, u₁, v₁, u₁} k E,
      (A.T.toFunctor ⋙ Center.forget A.carrier).Additive ∧
        ¬ (A.T.toFunctor ⋙ Center.forget A.carrier).Linear k := by
  refine ⟨{
    carrier := E
    linear := twistedLinear σ E
    monoidalLinear := monoidalLinear_twistedLinear E σ
    isFusion := isFusionCategory_twistedLinear E σ
    T := (FusionCatOver.self k E).T
    full := (FusionCatOver.self k E).full
    faithful := (FusionCatOver.self k E).faithful }, ⟨rfl⟩, fun h => hσ ?_⟩
  have h1 : 𝟙 (𝟙_ E) ≠ 0 := fun h0 => by
    have : Subsingleton (𝟙_ E ⟶ 𝟙_ E) := subsingleton_of_forall_eq 0 fun f => by
      rw [← Category.id_comp f, h0, zero_comp]
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans
      (IsFusionCategory.finrank_end_tensorUnit (k := k) (C := E)))
  exact RingEquiv.ext fun r => (smul_left_injective k h1 (h.map_smul (𝟙 (𝟙_ E)) r)).symm

end Twisted

end Published.Links.RelativeCenter
