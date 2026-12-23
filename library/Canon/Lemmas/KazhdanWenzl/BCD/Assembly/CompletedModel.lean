/-
Models of the completed orthogonal fusion label sets, from their walk rules.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies

/-!
# Models of the completed orthogonal label sets

A marked walk rule on the completed label set at each parameter pair `(q, q ^ (N - 1))` of the
orthogonal label set gives models, with the categories of matrices of the orthogonal group.

* `TubaWenzl.exists_hasModel_completed`: the models.
* `TubaWenzl.exists_reference_completed`: they are reference categories.
* `TubaWenzl.exists_completed_model`: one categorification with a fusion triple of eigenvalues.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TensorCat

namespace TubaWenzl

universe w v u

/-- The completed label set has a marked walk rule at every parameter pair of the orthogonal
label set in the family of `O(N)`. -/
def HasCompletedRules (N M : ℕ) : Prop :=
  ∀ P : Param ℂ, IsFusionParameter (orthogonalLabels N M) (P.q : ℂ) P.r →
    (P.r : ℂ) = (P.q : ℂ) ^ (N - 1) →
    ∃ (Γ : WalkRule P) (f : Γ.V → YoungDiagram), Γ.IsMarkedBoxRule (completedLabels N M) f

variable {N M : ℕ}

/-- The models of the completed label set at its parameters. -/
theorem exists_hasModel_completed (hrule : HasCompletedRules N M)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M) (q : ℂ)
    (h : IsFusionParameter (labelSet true true N M) q (familyValue true N q)) :
    ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue true N q ∧
      HasModel.{v, u} (completedLabels N M) P := by
  obtain ⟨hN, -⟩ := three_le_of_forall_card_three h3
  obtain ⟨qu, rfl, -, hd, -⟩ := exists_loop_of_isFusionParameter h3 h
  have hr : ((Param.orth N qu (hd rfl)).r : ℂ) = familyValue true N qu := by
    simp [Param.orth, familyValue]
  obtain ⟨Γ, f, hΓ⟩ := hrule (Param.orth N qu (hd rfl))
    (by rw [hr]; exact labelSet_true_true N M ▸ h) hr
  obtain ⟨C, _, _, _, _, _, X, p, T, hC, hs, hT, hnd, hgen, hret, hpar⟩ :=
    (BraidDatum.orth (by omega) qu (hd rfl)).exists_model
  exact ⟨_, rfl, hr, hasModel_of_tower hΓ hT hnd hgen hret hpar⟩

/-- The reference categories of the completed label set. -/
theorem exists_reference_completed (hrule : HasCompletedRules N M)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M) (q : ℂ)
    (h : IsFusionParameter (labelSet true true N M) q (familyValue true N q)) :
    ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue true N q ∧
      HasReference.{w, v, u} (completedLabels N M) P := by
  obtain ⟨P, h₁, h₂, hP⟩ := exists_hasModel_completed hrule h3 q h
  exact ⟨P, h₁, h₂, hP.hasReference⟩

/-- The completed label set has a labelled categorification with the eigenvalues of a fusion
triple of the orthogonal label set. -/
theorem exists_completed_model (hrule : HasCompletedRules N M)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M) :
    ∃ (A : Type w) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
      (X : YoungDiagram → 𝒞.C) (q r γ : ℂ), IsBoxRuleLabelling (completedLabels N M) X ∧
        IsFusionTriple (labelSet true true N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨q, hq, hp⟩ := exists_isFusionTriple_orthogonalLabels hN hM
  obtain ⟨P, hPq, hPr, hP⟩ := exists_hasModel_completed hrule h3 q (labelSet_true_true N M ▸ hp)
  obtain ⟨A, _, B, 𝒞, X, hX, hev⟩ := hP.exists_categorification.{w}
  refine ⟨A, inferInstance, B, 𝒞, X, q, _, 1, hX, labelSet_true_true N M ▸ hq, ?_⟩
  rw [hPq, hPr, familyValue] at hev
  rw [one_mul, one_mul, neg_one_mul]
  exact hev

/-- Every fusion triple of the orthogonal label set is realised on the completed label set. -/
theorem completed_realised (hrule : HasCompletedRules N M)
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M) {q r γ : ℂ}
    (hok : IsFusionTriple (labelSet true true N M) q r γ) :
    ∃ (A : Type w) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
      (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling (completedLabels N M) X ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨A, _, B, 𝒞, X, q₀, r₀, γ₀, hX, hok₀, he₀⟩ := exists_completed_model.{w, v, u} hrule h3
  exact fusion_realised h3 (isConnectedBelow_completedLabels hN hM) 𝒞 hX hok₀ he₀ hok

end TubaWenzl
