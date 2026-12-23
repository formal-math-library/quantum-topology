/-
From marked summands of a tensor square to the labels by weights.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Transfer

/-!
# Determination by the eigenvalues on marked summands

* `TubaWenzl.BraidedCategorification.determines_of_vectorLabelling`: if categorifications with
  matching labels by weights are determined by the eigenvalues on two labelled objects, then so are
  those with marked simple summands of the tensor square.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace TubaWenzl.BraidedCategorification

variable {A : Type w} [Ring A] {B : Set A} (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B)

/-- **Marked summands, for labels by weights.** -/
theorem determines_of_vectorLabelling {n : ℕ} {S loop : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → 𝒞.C}
    {X : 𝒞.C} [Simple X] (hL : IsVectorLabelling S loop L X) {L' : (Fin n → ℤ) → 𝒞'.C} {X' : 𝒞'.C}
    [Simple X'] (hval : ∀ x ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (L x))) =
      GrothendieckRing.mk (L' x))
    {y₀ z₀ : Fin n → ℤ}
    (hsq : ∀ x ∈ S, Nontrivial (L x ⟶ X ⊗ X) → x = 0 ∨ x = y₀ ∨ x = z₀)
    (hF : ∀ (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C), Nonempty (Y ≅ L y₀) → Nonempty (Z ≅ L z₀) →
      Nonempty (Y' ≅ L' y₀) → Nonempty (Z' ≅ L' z₀) → ∀ a b c : ℂ, HasEigenvalues X Y Z a b c →
      HasEigenvalues X' Y' Z' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X'))
    (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C) (a b c : ℂ)
    (hs : Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ 𝒞.C) ∧
      IsEmpty (Z ≅ 𝟙_ 𝒞.C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)))
    (hs' : Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ 𝒞'.C) ∧
      IsEmpty (Z' ≅ 𝟙_ 𝒞'.C) ∧ Nonempty (X' ⊗ X' ≅ 𝟙_ 𝒞'.C ⊞ (Y' ⊞ Z')))
    (hY : 𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y'))
    (hZ : 𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z'))
    (ha : rSymbol ℂ X X (𝟙_ 𝒞.C) = a • LinearMap.id) (hb : rSymbol ℂ X X Y = b • LinearMap.id)
    (hc : rSymbol ℂ X X Z = c • LinearMap.id)
    (ha' : rSymbol ℂ X' X' (𝟙_ 𝒞'.C) = a • LinearMap.id)
    (hb' : rSymbol ℂ X' X' Y' = b • LinearMap.id)
    (hc' : rSymbol ℂ X' X' Z' = c • LinearMap.id) :
    (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ ∀ (ι : 𝟙_ 𝒞.C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ 𝒞.C),
      (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
        ι ≫ π = d • 𝟙 (𝟙_ 𝒞.C)) ∧
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  have := 𝒞.isTensor.toIsMultitensor
  have := 𝒞'.isTensor.toIsMultitensor
  obtain ⟨sY, sZ, dYZ, dY, dZ, ⟨d⟩⟩ := hs
  obtain ⟨sY', sZ', dYZ', dY', dZ', ⟨d'⟩⟩ := hs'
  have eig : ∀ {𝒟 : BraidedCategorification.{0, w, v, u} ℂ B} {U V W : 𝒟.C} {x y z : ℂ},
      HasThreeSummandSquare U V W → rSymbol ℂ U U (𝟙_ 𝒟.C) = x • LinearMap.id →
      rSymbol ℂ U U V = y • LinearMap.id → rSymbol ℂ U U W = z • LinearMap.id →
      HasEigenvalues U V W y z x := fun {𝒟 U V W x y z} h hx hy hz => by
    have := 𝒟.isTensor.toIsMultitensor
    obtain ⟨n0, n1, n2⟩ := h.finrank_hom_summands ℂ
    exact ⟨⟨Module.nontrivial_of_finrank_eq_succ n1, hy⟩,
      ⟨Module.nontrivial_of_finrank_eq_succ n2, hz⟩, Module.nontrivial_of_finrank_eq_succ n0, hx⟩
  have h := HasThreeSummandSquare.of_decomposition sY sZ dYZ dY dZ d
  have he := eig h ha hb hc
  have he' := eig (HasThreeSummandSquare.of_decomposition sY' sZ' dYZ' dY' dZ' d') ha' hb' hc'
  refine ⟨h.exists_loop_of_zigzag ℂ he, ?_⟩
  -- a marked summand and its partner have one label
  have label {U : 𝒞.C} {U' : 𝒞'.C} (sU : Simple U) (hU : Nontrivial (U ⟶ X ⊗ X))
      (hU1 : IsEmpty (U ≅ 𝟙_ 𝒞.C))
      (hUU' : 𝒞.iso.1.symm (GrothendieckRing.mk U) = 𝒞'.iso.1.symm (GrothendieckRing.mk U')) :
      ∃ x, (x = y₀ ∨ x = z₀) ∧ Nonempty (U ≅ L x) ∧ Nonempty (U' ≅ L' x) := by
    obtain ⟨x, ⟨hx, ⟨i⟩⟩, -⟩ := hL.existsUnique U sU
    refine ⟨x, (hsq x hx (i.homCongr (Iso.refl _)).symm.nontrivial).resolve_left ?_, ⟨i⟩,
      GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_⟩
    · rintro rfl
      exact hU1.false (i ≪≫ hL.unit.some.symm)
    · rw [← hval x hx, ← GrothendieckRing.mk_eq_of_iso i, hUU', RingEquiv.apply_symm_apply]
  obtain ⟨y, hy, ⟨i⟩, ⟨i'⟩⟩ := label sY he.1.1 dY hY
  obtain ⟨z, hz, ⟨j⟩, ⟨j'⟩⟩ := label sZ he.2.1.1 dZ hZ
  have hyz : y ≠ z := fun e => dYZ.false (i ≪≫ eqToIso (congrArg L e) ≪≫ j.symm)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd rfl hyz
  · exact hF Y Z Y' Z' ⟨i⟩ ⟨j⟩ ⟨i'⟩ ⟨j'⟩ b c a he he'
  · exact hF Z Y Z' Y' ⟨j⟩ ⟨i⟩ ⟨j'⟩ ⟨i'⟩ c b a ⟨he.2.1, he.1, he.2.2⟩ ⟨he'.2.1, he'.1, he'.2.2⟩
  · exact absurd rfl hyz

end TubaWenzl.BraidedCategorification
