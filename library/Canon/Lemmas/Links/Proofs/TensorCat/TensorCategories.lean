import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.Lemmas.SharedLemmasB.Proofs.FusionCategory
import Canon.Lemmas.LatticeConjectures.PointedCategory
import Canon.Lemmas.TensorCat.PairVec

/-!
# Tensor categories: two sets of definitions

The classes `Canon.IsLocallyFinite`, `Canon.IsMultitensorCategory`, `Canon.IsTensorCategory`,
`Canon.IsFiniteTensorCategory`, `Canon.IsMultifusionCategory` and `Canon.IsFusionCategory` take the
abelian, linear, rigid and monoidal structures of a category as given. We compare them, and the
predicate `Canon.IsPointed`, with the definitions of the same names elsewhere in the library.

## Main results

* `Published.Links.TensorCategories.isLocallyFinite`
* `Published.Links.TensorCategories.isMultitensorCategory`
* `Published.Links.TensorCategories.isTensorCategory`
* `Published.Links.TensorCategories.isFiniteTensorCategory`: the two classes differ by the condition
  that the endomorphisms of the unit object are the scalars;
  `Published.Links.TensorCategories.isFiniteTensorCategory_pair` is an example.
* `Published.Links.TensorCategories.isMultifusionCategory`
* `Published.Links.TensorCategories.isFusionCategory`
* `Published.Links.TensorCategories.isPointed`: pointed monoidal categories.
* `Published.Links.TensorCategories.isPointed_obj`,
  `Published.Links.TensorCategories.isPointed_iff_of_isEquivalence`: pointed fusion theories.
-/

universe w v u v₁ u₁

open CategoryTheory Limits MonoidalCategory

namespace Published.Links.TensorCategories

section Linear

/-- For a linear abelian category, `Canon.IsLocallyFinite` and `TensorCat.IsLocallyFinite` say the
same: an object is Artinian and Noetherian exactly when it has a Jordan–Hölder series. -/
theorem isLocallyFinite {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] : Canon.IsLocallyFinite k C ↔ TensorCat.IsLocallyFinite k C where
  mp h :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := h.finiteDimensional_hom
      hasFiniteLength := fun X =>
        (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
          (h.hasFiniteLength X) }
  mpr h :=
    { finiteDimensional_hom := h.finite_hom
      hasFiniteLength := fun X =>
        (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
          (h.hasFiniteLength X) }

/-- `TensorCat.IsLocallyFinite` is defined for every linear category. It holds exactly when the
category is abelian, with the given addition of morphisms, and `Canon.IsLocallyFinite`. -/
theorem isLocallyFinite_iff_exists_abelian {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [P : Preadditive C] [L : Linear k C] :
    TensorCat.IsLocallyFinite k C ↔ ∃ (A : Abelian C) (h : P = A.toPreadditive),
      letI : @Linear k _ C _ A.toPreadditive := h ▸ L
      Canon.IsLocallyFinite k C := by
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := h.abelian
    exact ⟨A, rfl, isLocallyFinite.2 h⟩
  · rintro ⟨A, rfl, h⟩
    exact isLocallyFinite.1 h

end Linear

section Tensor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- `CategoryTheory.IsMultitensorCategory` asks that every object have a left and a right dual,
`Canon.IsMultitensorCategory` takes a choice of duals as given. A category is a multitensor category
in the first sense exactly when duals can be chosen that make it one in the second. -/
theorem isMultitensorCategory_iff_exists_rigidCategory :
    CategoryTheory.IsMultitensorCategory k C ↔
      ∃ _ : RigidCategory C, Canon.IsMultitensorCategory k C where
  mp h :=
    let _ : RigidCategory C :=
      { rightDual := fun X => (h.nonempty_hasRightDual X).some
        leftDual := fun X => (h.nonempty_hasLeftDual X).some }
    ⟨inferInstance,
      { finiteDimensional_hom := h.finiteDimensional_hom
        hasFiniteLength := fun X =>
          ⟨(h.isFiniteLengthObject X).isArtinianObject,
            (h.isFiniteLengthObject X).isNoetherianObject⟩ }⟩
  mpr := fun ⟨_, h⟩ =>
    { finiteDimensional_hom := h.finiteDimensional_hom
      isFiniteLengthObject := fun X => ⟨(h.hasFiniteLength X).1, (h.hasFiniteLength X).2⟩
      nonempty_hasLeftDual := fun _ => ⟨inferInstance⟩
      nonempty_hasRightDual := fun _ => ⟨inferInstance⟩ }

/-- For a rigid category, `Canon.IsMultitensorCategory` and `CategoryTheory.IsMultitensorCategory`
say the same. -/
theorem isMultitensorCategory [RigidCategory C] :
    Canon.IsMultitensorCategory k C ↔ CategoryTheory.IsMultitensorCategory k C where
  mp h := isMultitensorCategory_iff_exists_rigidCategory.2 ⟨inferInstance, h⟩
  mpr h :=
    { finiteDimensional_hom := h.finiteDimensional_hom
      hasFiniteLength := fun X =>
        ⟨(h.isFiniteLengthObject X).isArtinianObject,
          (h.isFiniteLengthObject X).isNoetherianObject⟩ }

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphisms of the unit object have dimension one exactly when they are the scalars. -/
theorem finrank_end_unit_iff : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 ↔
    Function.Bijective fun c : k => c • 𝟙 (𝟙_ C) := by
  constructor
  · intro h
    have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h0 => by
      have : Subsingleton (𝟙_ C ⟶ 𝟙_ C) :=
        ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h0, zero_comp, zero_comp]⟩
      exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h)
    exact ⟨smul_left_injective k h1, (finrank_eq_one_iff_of_nonzero' _ h1).1 h⟩
  · intro h
    exact (LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (𝟙 (𝟙_ C)))
      h).finrank_eq.symm.trans (Module.finrank_self k)

/-- For a rigid category, `Canon.IsTensorCategory` and `CategoryTheory.IsTensorCategory` say the
same: the endomorphisms of the unit object have dimension one exactly when they are the scalars. -/
theorem isTensorCategory [RigidCategory C] :
    Canon.IsTensorCategory k C ↔ CategoryTheory.IsTensorCategory k C where
  mp h :=
    { isMultitensorCategory.1 h.toIsMultitensorCategory with
      bijective_smul_id_tensorUnit := finrank_end_unit_iff.1 h.finrank_end_unit }
  mpr h :=
    { isMultitensorCategory.2 h.toIsMultitensorCategory with
      finrank_end_unit := finrank_end_unit_iff.2 h.bijective_smul_id_tensorUnit }

/-- A category is a tensor category in the sense of `CategoryTheory.IsTensorCategory` exactly when
duals can be chosen that make it one in the sense of `Canon.IsTensorCategory`. -/
theorem isTensorCategory_iff_exists_rigidCategory :
    CategoryTheory.IsTensorCategory k C ↔ ∃ _ : RigidCategory C, Canon.IsTensorCategory k C := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => isTensorCategory.1 h⟩
  obtain ⟨_, -⟩ := isMultitensorCategory_iff_exists_rigidCategory.1 h.toIsMultitensorCategory
  exact ⟨inferInstance, isTensorCategory.2 h⟩

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A linear abelian category is finite in the sense of `Canon.IsFiniteCategory` exactly when it is
finite in the sense of `CategoryTheory.IsFiniteAbelian`. -/
theorem isFiniteCategory : Canon.IsFiniteCategory k C ↔ IsFiniteAbelian k C where
  mp h :=
    { finiteDimensional_hom := h.finiteDimensional_hom
      isFiniteLengthObject := fun X => ⟨(h.hasFiniteLength X).1, (h.hasFiniteLength X).2⟩
      enoughProjectives := h.enoughProjectives
      exists_finset_simple := by
        classical
        have := h.finite_simpleClass
        have := Fintype.ofFinite (Canon.SimpleClass C)
        refine ⟨Finset.univ.image Canon.SimpleClass.rep, fun X hX =>
          ⟨(Canon.SimpleClass.mk X).rep, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
        exact (Canon.SimpleClass.rep_mk X).map Iso.symm }
  mpr h :=
    { finiteDimensional_hom := h.finiteDimensional_hom
      hasFiniteLength := fun X =>
        ⟨(h.isFiniteLengthObject X).isArtinianObject,
          (h.isFiniteLengthObject X).isNoetherianObject⟩
      enoughProjectives := h.enoughProjectives
      finite_simpleClass := by
        obtain ⟨S, hS⟩ := h.exists_finset_simple
        choose f hf hfe using fun s : Canon.SimpleClass C => hS s.rep inferInstance
        refine Finite.of_injective (fun s => (⟨f s, hf s⟩ : S)) fun s t hst => ?_
        obtain ⟨a⟩ := hfe s
        obtain ⟨b⟩ := hfe t
        exact Canon.SimpleClass.eq_of_iso (a ≪≫ eqToIso (congrArg Subtype.val hst) ≪≫ b.symm) }

/-- `Canon.IsFiniteTensorCategory` asks that the endomorphisms of the unit object be the scalars,
and `CategoryTheory.IsFiniteTensorCategory` does not. This is the only difference: a rigid category
satisfies the first exactly when it satisfies the second and the endomorphisms of its unit object
have dimension one. -/
theorem isFiniteTensorCategory [RigidCategory C] :
    Canon.IsFiniteTensorCategory k C ↔ CategoryTheory.IsFiniteTensorCategory k C ∧
      Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 where
  mp h :=
    ⟨{ isFiniteCategory.1 h.toIsFiniteCategory with
        nonempty_hasLeftDual := fun _ => ⟨inferInstance⟩
        nonempty_hasRightDual := fun _ => ⟨inferInstance⟩ }, h.finrank_end_unit⟩
  mpr h :=
    { isFiniteCategory.2 h.1.toIsFiniteAbelian with
      finrank_end_unit := h.2 }

/-- For a rigid category, `Canon.IsMultifusionCategory` and `CategoryTheory.IsMultifusionCategory`
say the same. -/
theorem isMultifusionCategory [RigidCategory C] :
    Canon.IsMultifusionCategory k C ↔ CategoryTheory.IsMultifusionCategory k C :=
  SharedLemmasB.isMultifusionCategory_iff

/-- For a rigid category, `Canon.IsFusionCategory` and `CategoryTheory.IsFusionCategory` say the
same. -/
theorem isFusionCategory [RigidCategory C] :
    Canon.IsFusionCategory k C ↔ CategoryTheory.IsFusionCategory k C :=
  SharedLemmasB.isFusionCategory_iff

end Tensor

section Pairs

attribute [local instance] TensorCat.functorCategory_monoidalPreadditive
  TensorCat.functorCategory_monoidalLinear

/-- The pairs of finite-dimensional vector spaces, with the componentwise tensor product, separate
the two notions of a finite tensor category: `CategoryTheory.IsFiniteTensorCategory` holds, and
`Canon.IsFiniteTensorCategory` fails for every choice of duals, since the endomorphisms of the unit
object are the pairs of scalars. -/
theorem isFiniteTensorCategory_pair (k : Type u) [Field k] :
    CategoryTheory.IsFiniteTensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      ∀ _ : RigidCategory (Discrete WalkingPair ⥤ FGModuleCat.{u} k),
        ¬ Canon.IsFiniteTensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) := by
  have hl (X : Discrete WalkingPair ⥤ FGModuleCat.{u} k) : TensorCat.HasFiniteLength X :=
    TensorCat.pairFGModuleCat_induction_simple_extension TensorCat.HasFiniteLength.zero
      TensorCat.HasFiniteLength.step X
  obtain ⟨_⟩ := TensorCat.pairFGModuleCat_nonempty_rigidCategory (k := k)
  refine ⟨?_, fun _ h => TensorCat.pairFGModuleCat_unit_end_not_surjective (k := k) fun f => ?_⟩
  · obtain ⟨n, S, -, hS⟩ := TensorCat.pairFGModuleCat_finite_simples (k := k)
    classical
    exact
      { finiteDimensional_hom := TensorCat.pairFGModuleCat_finite_hom
        isFiniteLengthObject := fun X =>
          ⟨((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 (hl X)).1,
            ((TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 (hl X)).2⟩
        enoughProjectives := TensorCat.pairFGModuleCat_enoughProjectives
        exists_finset_simple := ⟨Finset.univ.image S, fun X hX =>
          let ⟨i, hi⟩ := hS X hX
          ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩
        nonempty_hasLeftDual := fun _ => ⟨inferInstance⟩
        nonempty_hasRightDual := fun _ => ⟨inferInstance⟩ }
  · obtain ⟨c, hc⟩ := (finrank_end_unit_iff.1 h.finrank_end_unit).2 f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

end Pairs

section Pointed

/-- `Canon.IsPointed` and `TensorCat.IsPointed` say the same of a monoidal category: an object with
an inverse for the tensor product has a dual for which evaluation and coevaluation are
isomorphisms. -/
theorem isPointed {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C] :
    Canon.IsPointed C ↔ TensorCat.IsPointed C :=
  forall₂_congr fun X _ => (exists_exactPairing_isIso_iff X).symm

/-- The fusion theory `T` is pointed in the sense of `LatticeConjectures.IsPointed` exactly when its
category is pointed in the sense of `Canon.IsPointed`. -/
theorem isPointed_obj {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) :
    Canon.IsPointed T.Obj ↔ LatticeConjectures.IsPointed T :=
  isPointed.trans (LatticeConjectures.isPointed_iff_isPointed_obj T).symm

/-- A category that is monoidally equivalent to a pointed category is pointed. -/
theorem isPointed_of_isEquivalence {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [MonoidalCategory C] {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (h : Canon.IsPointed C) : Canon.IsPointed D := by
  intro Y hY
  have : Simple (F.objPreimage Y) := by
    have : Simple (F.obj (F.objPreimage Y)) := Simple.of_iso (F.objObjPreimageIso Y)
    exact (simple_obj_iff F _).1 this
  obtain ⟨Z, ⟨a⟩, ⟨b⟩⟩ := h _ this
  exact ⟨F.obj Z,
    ⟨whiskerRightIso (F.objObjPreimageIso Y).symm _ ≪≫ Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso a ≪≫
      (Functor.Monoidal.εIso F).symm⟩,
    ⟨whiskerLeftIso _ (F.objObjPreimageIso Y).symm ≪≫ Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso b ≪≫
      (Functor.Monoidal.εIso F).symm⟩⟩

/-- A fusion theory `T` is a fusion category written in coordinates. A monoidal category that has
the coordinates `T`, so that it is monoidally equivalent to `T.Obj`, is pointed in the sense of
`Canon.IsPointed` exactly when `T` is in the sense of `LatticeConjectures.IsPointed`. -/
theorem isPointed_iff_of_isEquivalence {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)
    {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C] (F : T.Obj ⥤ C)
    [F.Monoidal] [F.IsEquivalence] : Canon.IsPointed C ↔ LatticeConjectures.IsPointed T := by
  rw [← isPointed_obj]
  have : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  have : F.inv.Monoidal := F.asEquivalence.inverseMonoidal
  exact ⟨isPointed_of_isEquivalence F.inv, isPointed_of_isEquivalence F⟩

end Pointed

end Published.Links.TensorCategories
