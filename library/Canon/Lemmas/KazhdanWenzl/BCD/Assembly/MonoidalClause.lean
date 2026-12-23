/-
The monoidal clause of the classification for a classical ring.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Monoidal
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.OrbitEquivalence
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity

/-!
# Tensor equivalence and eigenvalues for a classical ring

* `TubaWenzl.isTensorEquivalent_iff_orbit`: for a classical ring with the eigenvalues and the
  uniqueness of the classification, categorifications with pairwise different eigenvalues are
  tensor equivalent exactly when their eigenvalues are in one orbit of the common sign and the
  common inversion.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe w v u

variable {A : Type w} [Ring A] {B : Set A} {x : A × A × A} {ε : ℂ} {n : ℕ} {S : Set YoungDiagram}

/-- **Tensor equivalence is having eigenvalues in one orbit.** For a classical ring, from the
first and the third clause of the classification, one labelling and the automorphisms of the
ring. -/
theorem isTensorEquivalent_iff_orbit (hε : ε ^ 2 = 1) (hn : 2 ≤ n) (h3 : n = 3 → ε = 1)
    (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (hexist : ∃ (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) (X₀ : YoungDiagram → 𝒞₀.C),
      IsBoxRuleLabelling S X₀ ∧ 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))
    (hclause : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = ε * q ^ n ∨ Even n ∧ r = -(ε * q ^ n))) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (hequiv : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X'))
    {D : A} (hD : D ∈ B) (hDD : D * D = 1)
    (hDN : ∃ N, ∃ ρ ∈ AddSubmonoid.closure B, x.1 ^ N = D + ρ)
    (hσ : x.2.1 ∈ B → x.2.2 ∈ B → ∀ σ : A ≃+* A, σ '' B = B →
      σ x.2.1 = x.2.1 ∧ σ x.2.2 = x.2.2 ∧ (σ x.1 = x.1 ∨ σ x.1 = x.1 * D))
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X Y Z : 𝒞.C)
    (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' Y' Z' : 𝒞'.C) (a b c a' b' c' : ℂ)
    (hm : 𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z)
    (hm' : 𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk Y' ∧
      𝒞'.iso.1 x.2.2 = GrothendieckRing.mk Z')
    (he : HasEigenvalues X Y Z a b c) (he' : HasEigenvalues X' Y' Z' a' b' c') (hac : a ≠ c)
    (hbc : b ≠ c) :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔
      (a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
        a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹) := by
  obtain ⟨𝒞₀, X₀, h₀, hx₀⟩ := hexist
  obtain ⟨N, hN⟩ := hDN
  have mem : ∀ {y : A} {μ : YoungDiagram}, μ ∈ S →
      𝒞₀.iso.1 y = GrothendieckRing.mk (X₀ μ) → y ∈ B := fun {y μ} hμ e => by
    have := h₀.2.2.2.1 μ hμ
    obtain ⟨z, hz, ez⟩ := 𝒞₀.iso.2.ge ⟨X₀ μ, ‹_›, e⟩
    rwa [← 𝒞₀.iso.1.injective ez]
  refine ⟨orbit_of_isTensorEquivalent hε hn h3 hclause 𝒞₀ h₀ h₂ h₁₁ hx₀ hD hDD hN
    (hσ (mem h₂ hx₀.2.1) (mem h₁₁ hx₀.2.2)) hm hm' he he' hac hbc,
    isTensorEquivalent_of_orbit (fun 𝒟 U V W 𝒟' U' V' W' a b c h h' e e' => ?_) (fun 𝒟 U hU => ?_)
      hm hm' he he'⟩
  · obtain ⟨F, hF, hE, -⟩ := hequiv 𝒟 U V W 𝒟' U' V' W' a b c h h' e e'
    exact ⟨F, hF, hE⟩
  · obtain ⟨W, hW, hval⟩ := 𝒞₀.exists_labelling 𝒟 h₀
    obtain ⟨i⟩ : Nonempty (W oneBox ≅ U) := 𝒟.nonempty_iso_of_iso_eq_mk
      (by rw [← hval _ h₀.2.1, ← hx₀.1, RingEquiv.symm_apply_apply]) hU
    obtain ⟨γ, hγ⟩ := 𝒟.exists_grading hW (.of_le hS)
    exact ⟨γ, γ.of_iso i hγ⟩

end TubaWenzl
