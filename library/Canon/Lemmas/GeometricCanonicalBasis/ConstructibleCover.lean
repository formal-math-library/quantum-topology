import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex
import Canon.Lemmas.GeometricCanonicalBasis.Support

/-!
# Constructibility on the members of a cover

A sheaf or a complex is constructible if its inverse images on the members of a finite family of
immersions that covers the scheme are constructible.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {ι : Type*} [Finite ι] {Z : ι → Scheme.{u}}
  (i : ∀ j, Z j ⟶ X) [∀ j, IsImmersion (i j)] (hi : ∀ x, ∃ j, x ∈ Set.range (i j))
include hi

/-- A sheaf is constructible if its restrictions to the members of the cover are constructible. -/
theorem isConstructible_of_isImmersion {F : AdicSheaf ℓ X}
    (h : ∀ j, ((AdicSheaf.pullback ℓ (i j)).obj F).IsConstructible) : F.IsConstructible := by
  choose n W w hw hc hF using h
  refine isConstructible_of_finite (fun p : Σ j, Fin (n j) ↦ w p.1 p.2 ≫ i p.1) (fun x ↦ ?_)
    fun p ↦ isLisse_of_iso ((AdicSheaf.pullbackComp ℓ _ _).app F) (hF p.1 p.2)
  obtain ⟨j, z, rfl⟩ := hi x
  obtain ⟨k, y, rfl⟩ := hc j z
  exact ⟨⟨j, k⟩, y, rfl⟩

/-- A complex is constructible if its restrictions to the members of the cover are constructible. -/
theorem isConstructible_complex_of_isImmersion [∀ j, QuasiCompact (i j)] {K : AdicComplex ℓ X}
    (h : ∀ j, ((AdicComplex.pullback ℓ (i j)).obj K).IsConstructible) : K.IsConstructible := by
  have e (j : ι) (m : ℤ) := (AdicComplex.pullbackHomologyIso ℓ (i j) m).app K
  refine ⟨?_, fun m ↦ isConstructible_of_isImmersion i hi
    fun j ↦ isConstructible_of_iso (e j m) ((h j).2 m)⟩
  choose n hn using fun j ↦ (h j).1
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, (plus_isLE_iff K N).2 fun m hm ↦ isZero_of_finite i hi fun j ↦
    ((plus_isLE_iff _ (n j)).1 (hn j) m ?_).of_iso (e j m).symm⟩
  exact (hN ⟨j, rfl⟩).trans_lt hm

end ComparisonTheorems.GeometricCanonicalBasis
