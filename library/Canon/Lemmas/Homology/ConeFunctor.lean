import Canon.Lemmas.Homology.EvaluationCone
import Canon.Lemmas.Homology.MappingConeCancellation
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Cones of natural transformations to and from the identity

For an additive functor `F` and a natural transformation between `F` and the identity, the cone
gives a functor on complexes. This file compares such functors applied to mapping cones with the
cones of the functors applied termwise, and descends pointwise quasi-isomorphisms to the derived
category.

## Main definitions

* `CochainComplex.fromId`: a natural transformation from the identity, extended to complexes.
* `CochainComplex.coneFunctor`: the cone of a natural transformation as a functor.
* `DerivedCategory.liftIso`: isomorphic functors on complexes give isomorphic functors on the
  derived category.
-/

open CategoryTheory Limits CochainComplex.HomComplex

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

namespace CochainComplex

variable (F G : C ⥤ C) [F.Additive] [G.Additive]

/-- The functor on cochain complexes given termwise by an additive functor. -/
abbrev extUp : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The extension to complexes of a natural transformation from the identity. -/
def fromId (η : 𝟭 C ⟶ F) :
    𝟭 (CochainComplex C ℤ) ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) :=
  (Functor.mapHomologicalComplexIdIso C _).inv ≫ NatTrans.mapHomologicalComplex η _

variable {F G}

omit [HasBinaryBiproducts C] in
@[simp]
theorem fromId_app_f (η : 𝟭 C ⟶ F) (K : CochainComplex C ℤ) (n : ℤ) :
    ((fromId F η).app K).f n = η.app (K.X n) := by
  simp [fromId]
  exact Category.id_comp _

variable {D : Type*} [Category* D]

/-- The cone of a natural transformation between functors to complexes, as a functor. -/
@[simps]
noncomputable def coneFunctor {S T : D ⥤ CochainComplex C ℤ} (τ : S ⟶ T) :
    D ⥤ CochainComplex C ℤ where
  obj K := mappingCone (τ.app K)
  map {K L} f := mappingCone.map _ _ (S.map f) (T.map f) (τ.naturality f).symm
  map_id K := by
    simp only [CategoryTheory.Functor.map_id]
    exact mappingCone.map_id _
  map_comp {K L N} f g := by
    simp only [Functor.map_comp]
    exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

section

variable {S T S' T' : D ⥤ CochainComplex C ℤ} {τ : S ⟶ T} {τ' : S' ⟶ T'}

/-- A natural square induces a natural map between cones. -/
@[simps]
noncomputable def coneFunctorMap (a : S ⟶ S') (b : T ⟶ T') (comm : τ ≫ b = a ≫ τ') :
    coneFunctor τ ⟶ coneFunctor τ' where
  app K := mappingCone.map _ _ (a.app K) (b.app K)
    (by simpa using NatTrans.congr_app comm K)
  naturality K L f := by
    ext n
    have ha : ∀ p, (S.map f).f p ≫ (a.app L).f p = (a.app K).f p ≫ (S'.map f).f p := fun p => by
      simp only [← HomologicalComplex.comp_f, a.naturality]
    have hb : ∀ p, (T.map f).f p ≫ (b.app L).f p = (b.app K).f p ≫ (T'.map f).f p := fun p => by
      simp only [← HomologicalComplex.comp_f, b.naturality]
    simp [coneFunctor, mappingCone.map, mappingCone.ext_from_iff _ (n + 1) n rfl,
      reassoc_of% ha, reassoc_of% hb]

/-- Isomorphic natural transformations have isomorphic cones. -/
@[simps]
noncomputable def coneFunctorMapIso (a : S ≅ S') (b : T ≅ T') (comm : τ ≫ b.hom = a.hom ≫ τ') :
    coneFunctor τ ≅ coneFunctor τ' where
  hom := coneFunctorMap a.hom b.hom comm
  inv := coneFunctorMap a.inv b.inv (by rw [Iso.comp_inv_eq, Category.assoc, comm, a.inv_hom_id_assoc])
  hom_inv_id := by
    ext K n
    simp [coneFunctorMap, coneFunctor, mappingCone.map,
      mappingCone.ext_from_iff _ (n + 1) n rfl]
    simp only [← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id_app,
      HomologicalComplex.id_f, Category.id_comp, and_self]
  inv_hom_id := by
    ext K n
    simp [coneFunctorMap, coneFunctor, mappingCone.map,
      mappingCone.ext_from_iff _ (n + 1) n rfl]
    simp only [← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id_app,
      HomologicalComplex.id_f, Category.id_comp, and_self]

end

variable {A B A' B' : CochainComplex C ℤ} (φ : A ⟶ B) (φ' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
  (comm : φ ≫ b = a ≫ φ')

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Additive functors commute with the maps between mapping cones. -/
@[reassoc]
theorem mappingCone.mapHomologicalComplexIso_naturality :
    (F.mapHomologicalComplex _).map (mappingCone.map φ φ' a b comm) ≫
        (mappingCone.mapHomologicalComplexIso φ' F).hom =
      (mappingCone.mapHomologicalComplexIso φ F).hom ≫
        mappingCone.map _ _ ((F.mapHomologicalComplex _).map a)
          ((F.mapHomologicalComplex _).map b) (by simp only [← Functor.map_comp, comm]) := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    mappingCone.mapHomologicalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
  simp only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f,
    Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← F.map_comp_assoc,
    mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, mappingCone.inl_v_snd_v,
    mappingCone.inr_f_snd_v, mappingCone.inl_v_fst_v_assoc, mappingCone.inr_f_fst_v_assoc,
    mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero,
    add_zero, zero_add, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The extension of `ε : F ⟶ 𝟭 C` at a cone is the map of cones of its values. -/
theorem evaluationHom_app_mappingCone (ε : F ⟶ 𝟭 C) :
    (evaluationHom F ε).app (mappingCone φ) = (mappingCone.mapHomologicalComplexIso φ F).hom ≫
      mappingCone.map _ φ ((evaluationHom F ε).app A) ((evaluationHom F ε).app B) ((evaluationHom F ε).naturality φ) := by
  ext n
  simp [mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl]
  rw [← Preadditive.comp_add, mappingCone.id_X]
  exact (Category.comp_id _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The extension of `η : 𝟭 C ⟶ F` at a cone is the map of cones of its values. -/
theorem fromId_app_mappingCone (η : 𝟭 C ⟶ F) :
    (fromId F η).app (mappingCone φ) ≫ (mappingCone.mapHomologicalComplexIso φ F).hom =
      mappingCone.map φ _ ((fromId F η).app A) ((fromId F η).app B)
        ((fromId F η).naturality φ) := by
  ext n
  simp [mappingCone.mapHomologicalComplexIso,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map, ← η.naturality_assoc]

end CochainComplex

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {G₁ G₂ : CochainComplex C ℤ ⥤ CochainComplex C ℤ}
  {H₁ H₂ : DerivedCategory C ⥤ DerivedCategory C}

omit [HasDerivedCategory.{w} C] in
/-- A map of cones whose two components are quasi-isomorphisms is one. -/
theorem quasiIso_mappingCone_map {A B A' B' : CochainComplex C ℤ} (φ : A ⟶ B) (φ' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (comm : φ ≫ b = a ≫ φ') [QuasiIso a] [QuasiIso b] :
    QuasiIso (CochainComplex.mappingCone.map φ φ' a b comm) := by
  have : HasDerivedCategory C := HasDerivedCategory.standard C
  rw [← isIso_Q_map_iff_quasiIso (C := C)]
  exact Pretriangulated.isIso₃_of_isIso₁₂
    (Q.mapTriangle.map (CochainComplex.mappingCone.triangleMap φ φ' a b comm))
    (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _)
    ((isIso_Q_map_iff_quasiIso (C := C) a).2 inferInstance)
    ((isIso_Q_map_iff_quasiIso (C := C) b).2 inferInstance)

/-- A pointwise quasi-isomorphism becomes an isomorphism in the derived category. -/
noncomputable def whiskerQIso (τ : G₁ ⟶ G₂) (hτ : ∀ K, QuasiIso (τ.app K)) : G₁ ⋙ Q ≅ G₂ ⋙ Q :=
  @asIso _ _ _ _ (Functor.whiskerRight τ Q)
    (haveI : ∀ K, IsIso ((Functor.whiskerRight τ Q).app K) :=
      fun K => (isIso_Q_map_iff_quasiIso (C := C) _).2 (hτ K)
    NatIso.isIso_of_isIso_app _)

/-- Functors on the derived category given by isomorphic functors on complexes are isomorphic. -/
noncomputable def liftIso (e₁ : Q ⋙ H₁ ≅ G₁ ⋙ Q) (e₂ : Q ⋙ H₂ ≅ G₂ ⋙ Q)
    (e : G₁ ⋙ Q ≅ G₂ ⋙ Q) : H₁ ≅ H₂ :=
  haveI : Localization.Lifting Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (G₁ ⋙ Q) H₁ := ⟨e₁⟩
  haveI : Localization.Lifting Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (G₂ ⋙ Q) H₂ := ⟨e₂⟩
  Localization.liftNatIso Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _ _ H₁ H₂ e

/-- The factorisation of a composite through the composite on complexes. -/
noncomputable def factorsComp (e₁ : Q ⋙ H₁ ≅ G₁ ⋙ Q) (e₂ : Q ⋙ H₂ ≅ G₂ ⋙ Q) :
    Q ⋙ H₁ ⋙ H₂ ≅ (G₁ ⋙ G₂) ⋙ Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ H₂ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G₁ e₂ ≪≫ (Functor.associator _ _ _).symm

end DerivedCategory
