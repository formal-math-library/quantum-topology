import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Objects that vanish on a closed subspace

In a recollement an object that vanishes on the closed subspace is determined by its restriction to
the open subspace. So it belongs to a triangulated subcategory that contains an object with the same
restriction to the open subspace and the part of that object on the closed subspace.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D D₁ D₂ : Type*} [Category* D] [Category* D₁] [Category* D₂]
  [Preadditive D] [Preadditive D₁] [Preadditive D₂] [HasShift D ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D₁ n).Additive]
  [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [HasZeroObject D] [HasZeroObject D₁] [HasZeroObject D₂]
  [Pretriangulated D] [Pretriangulated D₁] [Pretriangulated D₂]
  {L : D ⥤ D₁} {I : D₁ ⥤ D} {R : D ⥤ D₂} {J : D₂ ⥤ D} {adj : L ⊣ I} {adj' : R ⊣ J}
  [L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated] [I.CommShift ℤ]

/-- An object that vanishes on the closed subspace belongs to a triangulated subcategory if the
subcategory contains an object with the same restriction to the open subspace and the direct image
of the restriction of that object to the closed subspace. -/
theorem IsRecollement.prop_of_iso (h : IsRecollement adj adj') {Q : ObjectProperty D}
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms] {K M : D} (hK : IsZero (L.obj K))
    (e : R.obj K ≅ R.obj M) (hM : Q M) (hM' : Q (I.obj (L.obj M))) : Q K := by
  have := h.full
  have := h.faithful
  obtain ⟨N, f, g, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app M)
  have hN : IsZero (L.obj N) := isZero_fibre adj hT
  have hf : IsIso (R.map f) := (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).1
    (h.isZero_obj _)
  obtain ⟨k, hk⟩ := (h.bijective_map hK N).2 (e.hom ≫ inv (R.map f))
  have : IsIso (R.map k) := by
    rw [hk]
    infer_instance
  have : IsIso (L.map k) := ⟨0, hK.eq_of_src _ _, hN.eq_of_src _ _⟩
  have := h.isIso_of_isIso_map k
  exact Q.prop_of_iso (asIso k).symm (Q.ext_of_isTriangulatedClosed₁ _ hT hM hM')

end ComparisonTheorems.GeometricCanonicalBasis
