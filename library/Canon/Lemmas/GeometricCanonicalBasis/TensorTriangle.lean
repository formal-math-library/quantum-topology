import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.Homology.MapBifunctorCone
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Bifunctors on complexes and triangles

For a bifunctor on abelian categories that is additive in both variables, the functor on complexes
with a fixed second complex takes the triangle of a map to the triangle of its image. So it induces
a triangulated functor between derived categories as soon as it preserves quasi-isomorphisms.
-/

open CategoryTheory HomologicalComplex Pretriangulated CochainComplex

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁]
  [Preadditive C₂] [Abelian D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ), CochainComplex.HasMapBifunctor K L F]
  (L : CochainComplex C₂ ℤ) {K K' : CochainComplex C₁ ℤ} (φ : K ⟶ K')

/-- The map from the cone of a morphism to the shift of its source. -/
abbrev coneConnecting : mappingCone φ ⟶ K⟦(1 : ℤ)⟧ :=
  (mappingCone.triangle φ).mor₃

/-- The map from the cone to the shift of the source, on the part that comes from the source. -/
theorem inl_coneConnecting (p q : ℤ) (h : p + -1 = q) :
    (mappingCone.inl φ).v p q h ≫ (coneConnecting φ).f q =
      -(K.shiftFunctorObjXIso 1 q p (by omega)).inv :=
  mappingCone.inl_v_triangle_mor₃_f φ p q h

/-- The map from the cone to the shift of the source vanishes on the target. -/
theorem inr_coneConnecting (p : ℤ) : (mappingCone.inr φ).f p ≫ (coneConnecting φ).f p = 0 :=
  mappingCone.inr_f_triangle_mor₃_f φ p

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of cones is compatible with the maps to the shifted complexes. -/
theorem mapBifunctorConeIso_hom_comp :
    (mapBifunctorConeIso F L φ).hom ≫ leftMap F L (coneConnecting φ) ≫
        (mapBifunctorShift₁Iso K L F 1).hom = coneConnecting (leftMap F L φ) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  · refine mapBifunctor.hom_ext fun p q h ↦ ?_
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    change p' + 1 + q = n + 1 at h
    simp only [mapBifunctorConeIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.comp_f, coneComparison, mappingCone.inl_v_desc_f_assoc]
    rw [reassoc_of% ι_coneShiftPart F L φ (p' + 1) p' q (n + 1) n (by omega) h rfl,
      ι_mapBifunctorMap_assoc, ← NatTrans.comp_app_assoc, ← F.map_comp, inl_coneConnecting,
      inl_coneConnecting, ι_mapBifunctorShift₁Iso_hom_f K L F 1 p' q n (by omega)
      (p' + 1) (n + 1) rfl rfl]
    simp only [shiftFunctor_obj_X', shiftFunctorObjXIso, XIsoOfEq_rfl, Iso.refl_inv,
      Functor.map_neg, CategoryTheory.Functor.map_id, NatTrans.app_neg, NatTrans.id_app, id_f,
      Iso.refl_hom, Category.comp_id, Category.id_comp, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_inj]
    exact (congrArg (fun t ↦ NatTrans.app t _ ≫ _) (F.map_id _)).trans (Category.id_comp _)
  · refine mapBifunctor.hom_ext fun p q h ↦ ?_
    simp only [mapBifunctorConeIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
      HomologicalComplex.comp_f, coneComparison, mappingCone.inr_f_desc_f_assoc]
    rw [ι_mapBifunctorMap_assoc, ι_mapBifunctorMap_assoc]
    simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← NatTrans.comp_app_assoc, ← F.map_comp, inr_coneConnecting, inr_coneConnecting]
    simp

/-- The comparison of cones is compatible with the maps from the target. -/
theorem inr_mapBifunctorConeIso_hom :
    mappingCone.inr (leftMap F L φ) ≫ (mapBifunctorConeIso F L φ).hom =
      leftMap F L (mappingCone.inr φ) :=
  mappingCone.inr_desc _ _ _ (δ_coneShiftPart F L φ)

/-- A bifunctor with a fixed second complex takes triangles of maps to triangles of the images. -/
instance : MapsConeTriangles (F.map₂CochainComplex.flip.obj L) :=
  ⟨fun φ ↦ ⟨Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (mapBifunctorConeIso F L φ).symm
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (((Iso.comp_inv_eq _).2 (inr_mapBifunctorConeIso_hom F L φ).symm).trans
      (Category.id_comp _).symm)
    (((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).trans
      ((Iso.inv_comp_eq _).2 (mapBifunctorConeIso_hom_comp F L φ).symm).symm)⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
