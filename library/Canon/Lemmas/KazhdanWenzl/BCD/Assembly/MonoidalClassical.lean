/-
The monoidal clause of the classification for the orthogonal and the symplectic groups.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.MonoidalClause
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Permissible
import Canon.Lemmas.KazhdanWenzl.BCD.RingAutomorphism.Orthogonal
import Canon.Lemmas.KazhdanWenzl.BCD.RingAutomorphism.Symplectic
import Canon.Lemmas.PolynomialRep.Constituents

/-!
# The monoidal clause for the two classical groups

* `TubaWenzl.orthogonal_monoidal`, `TubaWenzl.symplectic_monoidal`: from a labelling and the first
  and the third clause of the classification, tensor equivalence for the representation rings of
  `O(N, ℂ)` and `Sp(2N, ℂ)` is the orbit of the eigenvalues under sign and inversion.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

/-- **The monoidal clause for `O(N, ℂ)`.** -/
theorem orthogonal_monoidal (N : ℕ) (hN : 3 ≤ N) :
    let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
    let x := (GrothendieckRing.mk V,
      GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1,
      GrothendieckRing.mk E)
    (∃ (𝒞₀ : BraidedCategorification.{0, 1, v, u} ℂ B) (X₀ : YoungDiagram → 𝒞₀.C),
      IsBoxRuleLabelling (permissibleOrthogonal N) X₀ ∧
        (𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
        𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
        𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))) →
    (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = 1 * q ^ (N - 1) ∨ Even (N - 1) ∧ r = -(1 * q ^ (N - 1)))) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) →
    (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')) →
    ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C)
      (a b c a' b' c' : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a' b' c' →
      a ≠ b → a ≠ c → b ≠ c →
      (IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔
        (a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
          a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹)) := by
  intro ι V E B x hlab hclause huniq 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c a' b' c' hm hm' he he'
    _ hac hbc
  have h2 := two_mem_permissibleOrthogonal (N := N) (by omega)
  obtain ⟨i, l, hl, hi⟩ := FDRep.IsPolynomial.exists_power_eq_add (orthogonalDet N)
  refine isTensorEquivalent_iff_orbit (one_pow 2) (by omega) (fun _ => rfl)
    mem_permissibleOrthogonal_of_le h2.1 h2.2 hlab hclause huniq
    (D := GrothendieckRing.mk (orthogonalDet N)) ⟨orthogonalDet N, inferInstance, rfl⟩
    (mk_orthogonalDet_mul_self N)
    ⟨i, l.sum, list_sum_mem fun b hb => AddSubmonoid.subset_closure (hl b hb), hi⟩
    (fun hs hE σ hσ => ?_) 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c a' b' c' hm hm' he he' hac hbc
  obtain ⟨h1, hE', hs'⟩ := map_marks_orthogonal hN σ hσ hE hs
  exact ⟨hs', hE', h1⟩

/-- **The monoidal clause for `Sp(2N, ℂ)`.** -/
theorem symplectic_monoidal (N : ℕ) (hN : 2 ≤ N) :
    let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
    let x := (GrothendieckRing.mk V,
      GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
      GrothendieckRing.mk E - 1)
    (∃ (𝒞₀ : BraidedCategorification.{0, 1, v, u} ℂ B) (X₀ : YoungDiagram → 𝒞₀.C),
      IsBoxRuleLabelling (permissibleSymplectic N) X₀ ∧
        (𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
        𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
        𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))) →
    (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = -1 * q ^ (2 * N + 1) ∨ Even (2 * N + 1) ∧ r = -(-1 * q ^ (2 * N + 1)))) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) →
    (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')) →
    ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C)
      (a b c a' b' c' : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a' b' c' →
      a ≠ b → a ≠ c → b ≠ c →
      (IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔
        (a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
          a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹)) := by
  intro ι V E B x hlab hclause huniq 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c a' b' c' hm hm' he he'
    _ hac hbc
  have h2 := two_mem_permissibleSymplectic hN
  have h1 : (1 : GrothendieckRing _) ∈ B := by
    obtain ⟨𝒞₀, -⟩ := hlab
    obtain ⟨y, hy, e⟩ := 𝒞₀.iso.2.ge ⟨𝟙_ 𝒞₀.C, TensorCat.simple_unit ℂ, rfl⟩
    rwa [𝒞₀.iso.1.injective (e.trans (GrothendieckRing.mk_unit.trans (map_one 𝒞₀.iso.1).symm))]
      at hy
  refine isTensorEquivalent_iff_orbit neg_one_sq (by omega) (fun h => absurd h (by omega))
    mem_permissibleSymplectic_of_le h2.1 h2.2 hlab hclause huniq (D := 1) h1 (mul_one 1)
    ⟨0, 0, zero_mem _, by rw [pow_zero, add_zero]⟩
    (fun hs hE σ hσ => ?_) 𝒞 X X₂ X₁₁ 𝒞' X' X₂' X₁₁' a b c a' b' c' hm hm' he he' hac hbc
  obtain ⟨hV, hs', hE'⟩ := map_marks_symplectic hN σ hσ hE hs
  exact ⟨hE', hs', Or.inl hV⟩

end TubaWenzl
