/-
Labelled categories with a reference category as models with two bounds.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.BoundModel
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Orthogonal
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.ParityTwist

/-!
# Labelled categories with a reference

Let a braided category be labelled by diagrams, with the eigenvalues `γ q`, `-γ q⁻¹`, `γ r⁻¹` of
parameters that have a reference category and two bounds. For `γ ^ 2 = 1` it is a quotient of the
Kauffman category, and for `γ ^ 2 = -1` its twist along the parity is one.

* `TubaWenzl.isKauffmanQuotient_of_reference`: the first case.
* `TubaWenzl.hasBoundModel_of_reference`: the model in both cases.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe w w' v u

variable {A : Type w} [Ring A] {B : Set A} {S : Set YoungDiagram}

/-- A labelled category with the eigenvalues of a reference, `γ ^ 2 = 1`, is a quotient. -/
theorem isKauffmanQuotient_of_reference (hS : IsConnectedBelow S) (h₂ : twoRow ∈ S)
    (h₁₁ : twoCol ∈ S) {P : Param ℂ} (hη : P.eta ≠ 0) (hq : (P.q : ℂ) ^ 2 ≠ -1)
    (href : HasReference.{w', v, u} S P)
    (hloop : ∀ (𝒟 : BraidedCategorification.{0, w, v, u} ℂ B) (Z : YoungDiagram → 𝒟.C),
      IsBoxRuleLabelling S Z → ∃ (P' : Param ℂ) (γ' : ℂ), γ' ^ 4 = 1 ∧
        HasEigenvalues (Z oneBox) (Z twoRow) (Z twoCol) (γ' * P'.q) (-γ' * (P'.q : ℂ)⁻¹)
          (γ' * (P'.r : ℂ)⁻¹) ∧
        IsSelfDualityScalar ℂ (Z oneBox) (γ' ^ 2 * P'.d))
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling S X) {γ : ℂ} (hγ : γ ^ 2 = 1)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
      (γ * (P.r : ℂ)⁻¹)) :
    IsKauffmanQuotient ℂ (X oneBox) (γ * P.eta) (γ * P.r) P.d := by
  obtain ⟨A₀, _, B₀, 𝒵, Z, T₀, hZ, h₀, hgen₀⟩ := href
  obtain ⟨P', γ', -, he', hd⟩ := hloop 𝒞 X hX
  obtain ⟨ea, eb, ec⟩ := he.unique he'
  have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
  rw [Param.loop_eq_of_eigenvalues hγ0 hη ea eb ec] at hd
  have := 𝒞.isSemisimple
  have := 𝒞.isTensor
  have := 𝒞.isTensor.toIsMultitensor
  have : ∀ Y W : 𝒵.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒵.isTensor.finite_hom
  have := 𝒵.isTensor.toIsMultitensor
  have := IsLocallyFinite.hasKernels ℂ 𝒞.C
  have : ∀ Y W : 𝒞.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒞.isTensor.finite_hom
  have : MonoidalPreadditive 𝒵.C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨p, T, hT, hbot, -⟩ := exists_powerTower_of_eigenvalues
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁) P
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hγ, one_pow]) hq he hd
  have : ∀ n, Module.Finite ℂ (End (lpow (X oneBox) n)) := fun n =>
    𝒞.isTensor.finite_hom (lpow (X oneBox) n) (lpow (X oneBox) n)
  exact hT.isKauffmanQuotient hX hS rfl hγ (T.genHom_surjective_of_finrank_le T₀ hbot.injective
    h₀ hgen₀ fun n =>
      ((finrank_end_lpow ℂ hX n).trans (finrank_end_lpow ℂ hZ n).symm).le)

/-- **The model.** A labelled category with the eigenvalues of a reference whose parameters have
two bounds is, up to the twist along the parity, a quotient with these bounds. -/
theorem hasBoundModel_of_reference (hS : IsConnectedBelow S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    {P : Param ℂ} {o o' : Bool} {l N M : ℕ} (hl : IsPrimitiveRoot ((P.q : ℂ) ^ 2) l)
    (hl2 : 2 < l) (hb : Bound o l N P.q P.r) (hb' : Bound o' l M P.q (-(P.r : ℂ)⁻¹))
    (href : HasReference.{w', v, u} S P)
    (hloop : ∀ (𝒟 : BraidedCategorification.{0, w, v, u} ℂ B) (Z : YoungDiagram → 𝒟.C),
      IsBoxRuleLabelling S Z → ∃ (P' : Param ℂ) (γ' : ℂ), γ' ^ 4 = 1 ∧
        HasEigenvalues (Z oneBox) (Z twoRow) (Z twoCol) (γ' * P'.q) (-γ' * (P'.q : ℂ)⁻¹)
          (γ' * (P'.r : ℂ)⁻¹) ∧
        IsSelfDualityScalar ℂ (Z oneBox) (γ' ^ 2 * P'.d))
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling S X) {γ : ℂ} (hγ : γ ^ 4 = 1)
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * P.q) (-γ * (P.q : ℂ)⁻¹)
      (γ * (P.r : ℂ)⁻¹)) :
    HasBoundModel 𝒞.C o o' N M := by
  have hq : (P.q : ℂ) ^ 2 ≠ -1 := fun e => by
    have := Nat.le_of_dvd two_pos (hl.dvd_of_pow_eq_one 2 (by rw [e]; norm_num))
    omega
  have hη : P.eta ≠ 0 := Param.eta_ne_zero (by omega) hl
  -- a sign of `q` and `r` keeps the bounds and the loop value
  have core : ∀ {s : ℂ}, s ^ 2 = 1 →
      IsPrimitiveRoot ((s * P.q) ^ 2) l ∧ Bound o l N (s * P.q) (s * P.r) ∧
        Bound o' l M (s * P.q) (-(s * (P.r : ℂ))⁻¹) ∧
        s * P.q - (s * P.q)⁻¹ = s * P.eta ∧
        1 + (s * P.r - (s * (P.r : ℂ))⁻¹) / (s * P.q - (s * (P.q : ℂ))⁻¹) = P.d := by
    intro s hs
    have hd : 1 + ((P.r : ℂ) - (P.r : ℂ)⁻¹) / P.eta = P.d := by
      rw [P.skein, Param.eta] at *
      rw [mul_div_cancel_left₀ _ hη, add_sub_cancel]
    have hsq : (s * (P.q : ℂ)) ^ 2 = (P.q : ℂ) ^ 2 := by rw [mul_pow, hs, one_mul]
    rw [hsq]
    rcases sq_eq_one_iff.1 hs with rfl | rfl
    · simp only [one_mul]
      exact ⟨hl, hb, hb', rfl, hd⟩
    · simp only [neg_one_mul, inv_neg, sub_neg_eq_add]
      refine ⟨hl, hb.neg, ?_, by rw [Param.eta]; ring, ?_⟩
      · simpa using hb'.neg
      · rw [← hd, Param.eta, show -(P.r : ℂ) + (P.r : ℂ)⁻¹ = -((P.r : ℂ) - (P.r : ℂ)⁻¹) by ring,
          show -(P.q : ℂ) + (P.q : ℂ)⁻¹ = -((P.q : ℂ) - (P.q : ℂ)⁻¹) by ring, neg_div_neg_eq]
  have := 𝒞.isSemisimple
  have := 𝒞.isTensor
  rcases sq_eq_one_iff.1 (show (γ ^ 2) ^ 2 = 1 by rw [← pow_mul]; exact hγ) with hγ2 | hγ2
  · have hK := isKauffmanQuotient_of_reference hS h₂ h₁₁ hη hq href hloop 𝒞 hX hγ2 he
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := core hγ2
    exact HasBoundModel.of_quotient c₁ c₂ c₃ (by rw [c₅]; exact P.d_ne) (by rwa [c₅, c₄])
  · obtain ⟨-, g, hg1, hgpar⟩ := exists_parityGrading_tensorPow 𝒞 hX hS
    have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ2
    let ξ : ℂˣ := (Units.mk0 γ hγ0)⁻¹
    have hξγ : (ξ : ℂ) * γ = 1 := by simp [ξ, hγ0]
    have hξ : ξ ^ 4 = 1 := by
      have h4 : Units.mk0 γ hγ0 ^ 4 = 1 := Units.ext (by simpa using hγ)
      simp only [ξ, inv_pow, h4, inv_one]
    have hξ2 : (ξ : ℂ) ^ 2 = -1 := by
      simp [ξ, hγ2]
    let 𝒟 := 𝒞.parityTwist g ξ hξ
    let Z : YoungDiagram → 𝒟.C := fun μ => X μ
    have hZ : IsBoxRuleLabelling S Z := hX
    have hmove : ∀ (W : 𝒞.C) (a : ℂ),
        rSymbol ℂ (X oneBox) (X oneBox) W = (γ * a) • LinearMap.id →
        rSymbol ℂ (Z oneBox) (Z oneBox) (@id 𝒟.C W) = (1 * a) • LinearMap.id := fun W a ha => by
      have h := (𝒞.rSymbol_parityTwist_iff g ξ hξ (Z oneBox) W hg1 (γ * a)).2 ha
      rwa [← mul_assoc, hξγ] at h
    have he' : HasEigenvalues (Z oneBox) (Z twoRow) (Z twoCol) (1 * (P.q : ℂ))
        (-1 * (P.q : ℂ)⁻¹) (1 * (P.r : ℂ)⁻¹) := by
      refine ⟨⟨he.1.1, hmove _ _ he.1.2⟩, ⟨he.2.1.1, ?_⟩, he.2.2.1, hmove _ _ he.2.2.2⟩
      have h := hmove (X twoCol) (-(P.q : ℂ)⁻¹) (by rw [mul_neg, ← neg_mul]; exact he.2.1.2)
      rw [neg_one_mul, ← one_mul (-(P.q : ℂ)⁻¹)]
      exact h
    have hK := isKauffmanQuotient_of_reference hS h₂ h₁₁ hη hq href hloop 𝒟 hZ (one_pow 2) he'
    obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := core (one_pow 2)
    refine HasBoundModel.of_twist (V := X oneBox) g hgpar ξ hξ hξ2 c₁ c₂ c₃
      (by rw [c₅]; exact P.d_ne) ?_
    rw [c₅, c₄]
    exact hK

end TubaWenzl
