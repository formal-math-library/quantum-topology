/-
The classification of the labelled categories of a fusion label set, assembled.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedModel

/-!
# The classification on a label set of a fusion category

Let `P` be a fusion label set with all diagrams of three boxes and `L` a set of diagrams that is
connected below and contains `P`.

* `TubaWenzl.fusion_classified`: if every category labelled by `L` has the eigenvalues of a fusion
  triple of `P` and the family of the column bound of `P` has reference categories labelled by `L`,
  the three clauses of the classification hold.
* `TubaWenzl.completed_classified`: the case of the completed orthogonal label set.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe w' w v u

variable {A : Type w} [Ring A] {B : Set A} {L : Set YoungDiagram} {o o' : Bool} {N M : ℕ}

/-- **The three clauses of the classification on a label set.** -/
theorem fusion_classified (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M)
    (hL : IsConnectedBelow L) (hsub : labelSet o o' N M ⊆ L)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling L X →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (href : ∀ q : ℂ, IsFusionParameter (labelSet o o' N M) q (familyValue o N q) →
      ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
        HasReference.{w', v, u} L P)
    (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B) {X₀ : YoungDiagram → 𝒞₀.C} {x : A × A × A}
    (hX₀ : IsBoxRuleLabelling L X₀)
    (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol)) :
    (∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    (∀ q r γ : ℂ, IsFusionTriple (labelSet o o' N M) q r γ →
      ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
        (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
          𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c → a ≠ b →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') :=
  fusion_classification h3 hL hsub hparam (fun 𝒞 𝒞' _ _ hX hX' _ _ _ h _ he he' =>
    fusion_equivalence h3 hL hsub href 𝒞 𝒞' hX hX' h he he') 𝒞₀ hX₀ hx₀

/-- **The three clauses of the classification on the completed orthogonal label set.** -/
theorem completed_classified (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M)
    (hparam : ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling (completedLabels N M) X →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet true true N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (hrule : HasCompletedRules N M) (𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B)
    {X₀ : YoungDiagram → 𝒞₀.C} {x : A × A × A}
    (hX₀ : IsBoxRuleLabelling (completedLabels N M) X₀)
    (hx₀ : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol)) :
    (∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      ∃ q r γ : ℂ, IsFusionTriple (labelSet true true N M) q r γ ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    (∀ q r γ : ℂ, IsFusionTriple (labelSet true true N M) q r γ →
      ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C),
        (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
          𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) ∧
        HasEigenvalues X X₂ X₁₁ (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    ∀ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X X₂ X₁₁ : 𝒞.C)
      (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' X₂' X₁₁' : 𝒞'.C) (a b c : ℂ),
      (𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk X₂ ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk X₁₁) →
      (𝒞'.iso.1 x.1 = GrothendieckRing.mk X' ∧ 𝒞'.iso.1 x.2.1 = GrothendieckRing.mk X₂' ∧
        𝒞'.iso.1 x.2.2 = GrothendieckRing.mk X₁₁') →
      HasEigenvalues X X₂ X₁₁ a b c → HasEigenvalues X' X₂' X₁₁' a b c → a ≠ b →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  exact fusion_classified.{w} h3 (isConnectedBelow_completedLabels hN hM)
    (labelSet_true_true N M ▸ orthogonalLabels_subset_completedLabels N M) hparam
    (exists_reference_completed.{w} hrule h3) 𝒞₀ hX₀ hx₀

end TubaWenzl
