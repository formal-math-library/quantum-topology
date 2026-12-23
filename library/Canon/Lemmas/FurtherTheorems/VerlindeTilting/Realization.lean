/-
The functor from the tilting modules of quantum `sl₂` given by matrices to the tilting modules of
the restricted quantum group.
-/
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.Morphisms
import Canon.Lemmas.QuantumSl2.TiltingFiltration
import Canon.Lemmas.QuantumSl2.TiltingFunctor
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.Tilting.Ribbon.HighestWeightTensor

/-!
# The representations of the tilting modules given by matrices

Let `k` be a field of characteristic zero and `q` a unit of `k`.  An object `X` of
`QuantumSl2.TiltingCat q` is a family of matrices; they are the matrices of the divided powers on a
tilting module of the restricted quantum group of type `A₁`, the coordinate space of `X`.

* `FurtherTheorems.VerlindeTilting.realization q`: the functor that sends `X` to this module, with
  values in the tilting modules of the category of the quantum group.  It is linear, full, faithful
  and monoidal.
* `FurtherTheorems.VerlindeTilting.trace_realization`: it preserves the quantum trace.
* `FurtherTheorems.VerlindeTilting.exists_realization_iso`: every tilting module is isomorphic to a
  value.
-/

namespace FurtherTheorems.VerlindeTilting

open QuantumGroup QuantumSl2 LusztigModule CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] {q : kˣ}

/-- The representation of the restricted quantum group of type `A₁` on the coordinate space of a
tilting module given by matrices, in which the divided powers act by these matrices. -/
noncomputable abbrev coordRep (X : TiltingCat q) : Hopf.FDRep k (LusztigForm q) where
  V := X.obj.obj.ι → k
  ρ := (isTilting_iff_exists_rep.1 X.property).choose

/-- The representation has the given matrices in the coordinates. -/
theorem isRealization (X : TiltingCat q) :
    IsRealization X.obj (coordRep X) (Pi.basisFun k X.obj.obj.ι) :=
  (isTilting_iff_exists_rep.1 X.property).choose_spec.1

/-- The representation is a tilting module: it has a Weyl filtration and a dual Weyl filtration. -/
theorem isTilting_coordRep (X : TiltingCat q) :
    Tilting.isTilting (CartanDatum.typeA 1) q (coordRep X) :=
  (isRealization X).isTilting_iff.1 X.property

variable (q) in
/-- The functor that sends a tilting module given by matrices to the representation on its
coordinate space, and a matrix that commutes with the divided powers to its linear map. -/
noncomputable def realization :
    TiltingCat q ⥤
      (Tilting.quantumGroupCategory.tilting (CartanDatum.typeA 1) q).FullSubcategory where
  obj X := ⟨coordRep X, fun _ _ hP => hP _ (isTilting_coordRep X)⟩
  map {X Y} f := ObjectProperty.homMk ((isRealization X).hom (isRealization Y) f.hom)
  map_id X := ObjectProperty.hom_ext _ (isRealization X).hom_id
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _
    (IsRealization.hom_comp (isRealization X) (isRealization Y) (isRealization Z) f.hom g.hom)

/-- The functor is additive. -/
instance realization_additive : (realization (k := k) q).Additive where
  map_add := ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (map_add (Matrix.toLin _ _) _ _))

/-- The functor is linear. -/
instance realization_linear : (realization (k := k) q).Linear k where
  map_smul f c := ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext
    (map_smul (Matrix.toLin (Pi.basisFun k _) (Pi.basisFun k _)) c f.hom.1.1))

/-- The functor is faithful: a linear map determines its matrix. -/
instance realization_faithful : (realization (k := k) q).Faithful where
  map_injective {X Y f g} h := by
    have h1 : Matrix.toLin (Pi.basisFun k _) (Pi.basisFun k _) f.hom.1.1 =
        Matrix.toLin (Pi.basisFun k _) (Pi.basisFun k _) g.hom.1.1 :=
      congrArg (fun f => f.hom.1) h
    exact ObjectProperty.hom_ext _ (LusztigModule.hom_ext
      (WeightModuleB.hom_ext ((Matrix.toLin _ _).injective h1)))

/-- The functor is full: the matrix of a homomorphism is a morphism. -/
instance realization_full : (realization (k := k) q).Full where
  map_surjective {X Y} g :=
    ⟨ObjectProperty.homMk ((isRealization X).ofHom (isRealization Y) g.hom),
      ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (Matrix.toLin_toMatrix _ _ _))⟩

/-- The tensor product of the representations of `X` and `Y` is the representation of `X ⊗ Y`: both
have the same matrices. -/
noncomputable def tensorIso (X Y : TiltingCat q) : coordRep X ⊗ coordRep Y ≅ coordRep (X ⊗ Y) :=
  isoOfIso ((isRealization X).tensor (isRealization Y)) (isRealization (X ⊗ Y)) (Iso.refl _)

variable (q) in
/-- The trivial representation is the representation of the unit. -/
noncomputable def unitIso : 𝟙_ (Hopf.FDRep k (LusztigForm q)) ≅ coordRep (𝟙_ (TiltingCat q)) :=
  isoOfIso IsRealization.unit (isRealization (𝟙_ (TiltingCat q))) (Iso.refl _)

/-- The isomorphisms for tensor products are natural in the first factor. -/
theorem tensorIso_natural_left {X Y : TiltingCat q} (f : X ⟶ Y) (Z : TiltingCat q) :
    (isRealization X).hom (isRealization Y) f.hom ▷ coordRep Z ≫ (tensorIso Y Z).hom =
      (tensorIso X Z).hom ≫
        (isRealization (X ⊗ Z)).hom (isRealization (Y ⊗ Z)) (f.hom ▷ Z.obj) := by
  rw [tensorIso, tensorIso, isoOfIso, isoOfIso,
    ← hom_whiskerRight (isRealization X) (isRealization Y) (isRealization Z),
    ← IsRealization.hom_comp, ← IsRealization.hom_comp]
  exact congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphisms for tensor products are natural in the second factor. -/
theorem tensorIso_natural_right {X Y : TiltingCat q} (Z : TiltingCat q) (f : X ⟶ Y) :
    coordRep Z ◁ (isRealization X).hom (isRealization Y) f.hom ≫ (tensorIso Z Y).hom =
      (tensorIso Z X).hom ≫
        (isRealization (Z ⊗ X)).hom (isRealization (Z ⊗ Y)) (Z.obj ◁ f.hom) := by
  rw [tensorIso, tensorIso, isoOfIso, isoOfIso,
    ← hom_whiskerLeft (isRealization X) (isRealization Y) (isRealization Z),
    ← IsRealization.hom_comp, ← IsRealization.hom_comp]
  exact congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphisms for tensor products are compatible with the associativity isomorphisms. -/
theorem tensorIso_associativity (X Y Z : TiltingCat q) :
    (tensorIso X Y).hom ▷ coordRep Z ≫ (tensorIso (X ⊗ Y) Z).hom ≫
        (isRealization ((X ⊗ Y) ⊗ Z)).hom (isRealization (X ⊗ Y ⊗ Z))
          (α_ X.obj Y.obj Z.obj).hom =
      (α_ (coordRep X) (coordRep Y) (coordRep Z)).hom ≫ coordRep X ◁ (tensorIso Y Z).hom ≫
        (tensorIso X (Y ⊗ Z)).hom := by
  rw [tensorIso, tensorIso, tensorIso, tensorIso, isoOfIso, isoOfIso, isoOfIso, isoOfIso,
    ← hom_whiskerRight _ _ (isRealization Z), ← hom_whiskerLeft _ _ (isRealization X),
    ← hom_associator (isRealization X) (isRealization Y) (isRealization Z),
    ← IsRealization.hom_comp, ← IsRealization.hom_comp, ← IsRealization.hom_comp,
    ← IsRealization.hom_comp]
  refine congrArg _ ?_
  change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫ (α_ X.obj Y.obj Z.obj).hom =
    (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 (X.obj ⊗ Y.obj ⊗ Z.obj)
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
    Category.comp_id]

/-- The isomorphisms for tensor products are compatible with the left unit isomorphisms. -/
theorem tensorIso_left_unitality (X : TiltingCat q) :
    (λ_ (coordRep X)).hom =
      (unitIso q).hom ▷ coordRep X ≫ (tensorIso (𝟙_ (TiltingCat q)) X).hom ≫
        (isRealization (𝟙_ (TiltingCat q) ⊗ X)).hom (isRealization X) (λ_ X.obj).hom := by
  rw [tensorIso, unitIso, isoOfIso, isoOfIso, ← hom_whiskerRight _ _ (isRealization X),
    ← hom_leftUnitor (isRealization X), ← IsRealization.hom_comp, ← IsRealization.hom_comp]
  refine congrArg _ ?_
  change (λ_ X.obj).hom = 𝟙 (𝟙_ (LusztigModule q)) ▷ X.obj ≫ 𝟙 (𝟙_ (LusztigModule q) ⊗ X.obj) ≫
    (λ_ X.obj).hom
  rw [id_whiskerRight, Category.id_comp, Category.id_comp]

/-- The isomorphisms for tensor products are compatible with the right unit isomorphisms. -/
theorem tensorIso_right_unitality (X : TiltingCat q) :
    (ρ_ (coordRep X)).hom =
      coordRep X ◁ (unitIso q).hom ≫ (tensorIso X (𝟙_ (TiltingCat q))).hom ≫
        (isRealization (X ⊗ 𝟙_ (TiltingCat q))).hom (isRealization X) (ρ_ X.obj).hom := by
  rw [tensorIso, unitIso, isoOfIso, isoOfIso, ← hom_whiskerLeft _ _ (isRealization X),
    ← hom_rightUnitor (isRealization X), ← IsRealization.hom_comp, ← IsRealization.hom_comp]
  refine congrArg _ ?_
  change (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ (LusztigModule q)) ≫ 𝟙 (X.obj ⊗ 𝟙_ (LusztigModule q)) ≫
    (ρ_ X.obj).hom
  rw [whiskerLeft_id, Category.id_comp, Category.id_comp]

/-- The functor is monoidal. -/
noncomputable instance realization_monoidal : (realization (k := k) q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ (unitIso q)
      μIso := fun X Y => ObjectProperty.isoMk _ (tensorIso X Y)
      μIso_hom_natural_left := fun f Z => ObjectProperty.hom_ext _ (tensorIso_natural_left f Z)
      μIso_hom_natural_right := fun Z f => ObjectProperty.hom_ext _ (tensorIso_natural_right Z f)
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (tensorIso_associativity X Y Z)
      left_unitality := fun X => ObjectProperty.hom_ext _ (tensorIso_left_unitality X)
      right_unitality := fun X => ObjectProperty.hom_ext _ (tensorIso_right_unitality X) }

/-- The functor preserves the quantum trace. -/
theorem trace_realization (X : TiltingCat q) (f : X ⟶ X) :
    Tilting.quantumGroupCategory.trace (CartanDatum.typeA 1) q _ ((realization q).map f) =
      TiltingCat.qTrace X f := by
  change LinearMap.trace k (coordRep X).V ((coordRep X).ρ (RestrictedUq.K
    (RootDatum.rootLattice (CartanDatum.typeA 1)) k q (CartanDatum.typeA 1).twoRho) ∘ₗ
      Matrix.toLin (Pi.basisFun k _) (Pi.basisFun k _) f.hom.1.1) =
    Matrix.trace (f.hom.1.1 * X.obj.obj.K)
  rw [CartanDatum.twoRho_typeA_one, Matrix.trace_mul_comm, ← (isRealization X).toMatrix_K,
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k X.obj.obj.ι),
    LinearMap.toMatrix_comp _ (Pi.basisFun k X.obj.obj.ι), LinearMap.toMatrix_toLin]

/-- Every tilting module of the restricted quantum group of type `A₁` is isomorphic to a value of
the functor: its matrices in a basis of weight vectors are those of a tilting module. -/
theorem exists_realization_iso
    (N : (Tilting.quantumGroupCategory.tilting (CartanDatum.typeA 1) q).FullSubcategory) :
    ∃ X : TiltingCat q, Nonempty ((realization q).obj X ≅ N) := by
  have hN : Tilting.isTilting (CartanDatum.typeA 1) q N.obj :=
    (congrFun (Tilting.quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType
      (CartanDatum.typeA 1) q Tilting.isFiniteType_typeA_one) N.obj).mp N.property
  obtain ⟨n, b, y, hy⟩ := hN.1.exists_basis_mem_weightSpace
  have hb : ∀ i, b i ∈ RestrictedUq.weightSpace N.obj.ρ fun _ => y i 0 := fun i => by
    rw [show (fun _ : Fin 1 => y i 0) = y i from
      funext fun j => congrArg (y i) (Subsingleton.elim 0 j)]
    exact hy i
  have h := isRealization_ofBasis N.obj b (fun i => y i 0) hb
  let X : TiltingCat q := ⟨ofBasis N.obj b (fun i => y i 0) hb, h.isTilting_iff.2 hN⟩
  exact ⟨X, ⟨ObjectProperty.isoMk _ (isoOfIso (isRealization X) h (Iso.refl _))⟩⟩

end FurtherTheorems.VerlindeTilting
