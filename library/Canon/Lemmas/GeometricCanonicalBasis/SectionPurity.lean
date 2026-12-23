import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.LinearAdjunction
import Canon.Lemmas.GeometricCanonicalBasis.ZeroSectionComplement

/-!
# Purity for sections of affine spaces

Purity for the zero sections of lines gives purity for all sections of affine spaces, because a
section is the zero section up to a translation.

## Main results

* `hasPurity_of_section`: purity for sections.
* `HasPurity.nonempty_hom_equiv`: what purity says about morphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z S : Scheme.{u}}

section Translation

variable {J : Type u} (a b : J → Γ(S, ⊤))

/-- The translation of an affine space by a vector. -/
noncomputable def translation : 𝔸(J; S) ⟶ 𝔸(J; S) :=
  AffineSpace.homOfVector (𝔸(J; S) ↘ S) fun j =>
    AffineSpace.coord S j + (𝔸(J; S) ↘ S).appTop (a j)

/-- Translations are morphisms over the base. -/
theorem translation_over : translation a ≫ 𝔸(J; S) ↘ S = 𝔸(J; S) ↘ S :=
  AffineSpace.homOfVector_over _ _

/-- The composition of two translations is the translation by the sum. -/
theorem translation_comp : translation a ≫ translation b = translation (a + b) := by
  refine AffineSpace.hom_ext ?_ fun j => ?_
  · rw [Category.assoc, translation_over, translation_over, translation_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translation, translation, translation,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord, map_add,
      AffineSpace.homOfVector_appTop_coord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      AffineSpace.homOfVector_over, Pi.add_apply, map_add, add_assoc]

/-- The translation by zero is the identity. -/
theorem translation_zero : translation (0 : J → Γ(S, ⊤)) = 𝟙 _ :=
  AffineSpace.hom_ext (by rw [translation_over, Category.id_comp]) fun j => by
    rw [translation, AffineSpace.homOfVector_appTop_coord]
    simp

instance : IsIso (translation a) :=
  ⟨translation (-a), by rw [translation_comp, add_neg_cancel, translation_zero],
    by rw [translation_comp, neg_add_cancel, translation_zero]⟩

end Translation

/-- Purity for sections of affine spaces. -/
theorem hasPurity_of_section {L : AdicComplex ℓ S} (hL : HasLinePurity L) (J : Type u) [Finite J]
    (i : S ⟶ 𝔸(J; S)) (hi : i ≫ 𝔸(J; S) ↘ S = 𝟙 S) :
    HasPurity i (𝔸(J; S) ↘ S) L (-(2 * Nat.card J)) := by
  let σ : PEmpty.{u + 1} → J := PEmpty.elim
  let a (j : J) : Γ(S, ⊤) := i.appTop (AffineSpace.coord S j)
  have h₁ := hasPurity_coordinateInclusion hL (Nat.card J) PEmpty σ (fun x => x.elim) (by simp)
  have h₂ : inv (𝔸(PEmpty.{u + 1}; S) ↘ S) ≫ coordinateInclusion S σ ≫ translation a = i := by
    refine AffineSpace.hom_ext ?_ fun j => ?_
    · simp [translation_over, hi]
    · rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translation,
        AffineSpace.homOfVector_appTop_coord, map_add, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, Category.assoc, coordinateInclusion_over, IsIso.inv_hom_id,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        coordinateInclusion_appTop_coord_of_notMem S (by simp), map_zero, zero_add]
      simp [a]
  have h := (hasPurity_of_isIso (translation a) (𝔸(J; S) ↘ S) L).comp
    ((translation_over a).symm ▸ h₁)
  have h := h.comp (hasPurity_of_isIso (inv (𝔸(PEmpty.{u + 1}; S) ↘ S)) _ L)
  rw [h₂] at h
  simpa using h

/-- By purity the morphisms from a direct image are morphisms on the source. -/
theorem HasPurity.nonempty_hom_equiv {i : Z ⟶ X} {p : X ⟶ S} {L : AdicComplex ℓ S} {n : ℤ}
    (h : HasPurity i p L n) (M : AdicComplex ℓ Z) (m : ℤ) :
    Nonempty (((AdicComplex.pushforward ℓ i).obj M ⟶ ((AdicComplex.pullback ℓ p).obj L)⟦m⟧)
      ≃ₗ[PadicAlgCl ℓ] (M ⟶ ((AdicComplex.pullback ℓ (i ≫ p)).obj L)⟦n + m⟧)) := by
  obtain ⟨G, adj, ⟨e⟩⟩ := h
  let := adj.rightAdjointCommShift ℤ
  exact ⟨(homLinearEquiv _ adj _ _).trans (Linear.homCongr _ (Iso.refl _)
    ((G.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e ≪≫
      ((shiftFunctorAdd _ n m).app _).symm))⟩

end ComparisonTheorems.GeometricCanonicalBasis
