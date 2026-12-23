import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleFunctor
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Transfer
import Canon.Lemmas.GeometricCanonicalBasis.Stout

/-!
# Stout complexes in the category of constructible complexes

A constructible complex is stout if and only if it is stout, for the support condition, as an object
of the category of constructible complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : ObjectProperty C}
  [P.IsTriangulated]

/-- Distinguished triangles of a triangulated subcategory. -/
theorem mk_mem_distTriang_fullSubcategory {X Y Z : P.FullSubcategory} {f : X.obj ⟶ Y.obj}
    {g : Y.obj ⟶ Z.obj} {h : Z.obj ⟶ X.obj⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    ∃ h', Triangle.mk (P.homMk f) (P.homMk g) h' ∈ distTriang P.FullSubcategory :=
  ⟨P.homMk (h ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X), isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) <| by
        change ((h ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app X) ≫ (P.ι.commShiftIso (1 : ℤ)).hom.app X) ≫
          (𝟙 X.obj)⟦(1 : ℤ)⟧' = 𝟙 Z.obj ≫ h
        simp)⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

variable (ℓ X) in
/-- The support condition for constructible complexes. -/
def supportLE : ObjectProperty (ConstructibleComplex ℓ X) := fun K ↦ K.obj.SupportLE 0

instance : (supportLE ℓ X).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ supportLE_of_iso ((ObjectProperty.ι _).mapIso e) h⟩

variable [NoetherianSpace X]

/-- The support condition for a shift. -/
theorem supportLE_shift_iff' {K : ConstructibleComplex ℓ X} {n : ℤ} :
    supportLE ℓ X (K⟦n⟧) ↔ K.obj.SupportLE n := by
  have h := supportLE_shift_iff (K := K.obj) (m := 0) (n := n)
  rw [zero_add] at h
  rw [← h]
  have e : (K⟦n⟧).obj ≅ K.obj⟦n⟧ := ((ObjectProperty.ι _).commShiftIso n).app K
  exact ⟨supportLE_of_iso e, supportLE_of_iso e.symm⟩

/-- Stout complexes as objects of the category of constructible complexes. -/
theorem isStoutIn_top_iff {K : ConstructibleComplex ℓ X} :
    IsStoutIn ⊤ (supportLE ℓ X) K ↔ K.obj.IsStout := by
  refine ⟨fun h ↦ ⟨⟨K.property, h.right, fun L f hL hL' ↦ ?_⟩, fun h' ↦ ?_,
    fun {L C} f g k hT hL hL' hf ↦ ?_⟩, fun h ↦ ⟨trivial, h.isPerverse.supportLE, fun h' ↦ ?_,
      fun {L} f _ hL ↦ ?_, fun {L C} f g k hT _ hL hf ↦ ?_⟩⟩
  · exact congrArg (·.hom) (h.eq_zero (L := ⟨L, hL⟩) (ObjectProperty.homMk f) trivial
      (supportLE_shift_iff'.2 hL'))
  · exact h.not_isZero ((IsZero.iff_id_eq_zero K).2 (ObjectProperty.hom_ext _
      ((IsZero.iff_id_eq_zero _).1 h')))
  · have hC : C.IsConstructible := ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hL K.property
    obtain ⟨k', hk'⟩ := mk_mem_distTriang_fullSubcategory (X := ⟨L, hL⟩) (Y := K) (Z := ⟨C, hC⟩) hT
    exact (supportLE_shift_iff' (K := ⟨C, hC⟩)).1 (h.prop_cone _ _ _ hk' trivial hL' fun h' ↦
      hf (congrArg (·.hom) h'))
  · exact h.not_isZero ((ObjectProperty.ι _).map_isZero h')
  · exact ObjectProperty.hom_ext _
      (h.isPerverse.eq_zero L.obj f.hom L.property (supportLE_shift_iff'.1 hL))
  · exact supportLE_shift_iff'.2 (h.supportLE _ _ _ ((ObjectProperty.ι _).map_distinguished _ hT)
      L.property hL fun h' ↦ hf (ObjectProperty.hom_ext _ h'))

end ComparisonTheorems.GeometricCanonicalBasis
