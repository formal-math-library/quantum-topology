/-
The models of the parameter families of the classical groups and of the fusion categories.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.EvenEmpty
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FamilyParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelRegular
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Permissible
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Instances.Vector
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.ModelTower
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleEven
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.PermissibleSymplectic

/-!
# Models of the families

* `TubaWenzl.exists_hasModel_orthogonal`, `TubaWenzl.exists_hasModel_symplectic`: the diagrams of
  the orthogonal and of the symplectic group, at every classical value.
* `TubaWenzl.exists_hasModel_fusion`: the symplectic and the ortho-symplectic label sets, at
  every fusion parameter in the family of the column bound.
* `TubaWenzl.exists_reference_orthogonal`, `TubaWenzl.exists_reference_symplectic`,
  `TubaWenzl.exists_reference_fusion`: the models as reference categories.
* `TubaWenzl.exists_fusion_model`: such a set with a parameter has a labelled categorification
  with a fusion triple of eigenvalues.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl TensorCat

namespace TubaWenzl

universe w v u

/-- The models of the orthogonal groups. -/
theorem exists_hasModel_orthogonal {N : ℕ} (hN : 3 ≤ N) (q : ℂˣ) (hq : IsClassicalValue (q : ℂ)) :
    ∃ P : Param ℂ, P.q = q ∧ (P.r : ℂ) = 1 * (q : ℂ) ^ (N - 1) ∧
      P.d = 1 + 1 * qInt q (N - 1) ∧ HasModel.{v, u} (permissibleOrthogonal N) P := by
  have hd := one_add_qInt_ne_zero hN (classicalValue_iff.1 hq)
  have h2 := two_mem_permissibleOrthogonal (N := N) (by omega)
  refine ⟨Param.orth N q hd, rfl, ?_, ?_, ?_⟩
  · simp [Param.orth]
  · simp [Param.orth]
  · exact hasModel_of_isRegular (isRegular_permissibleOrthogonal (by omega) hd
      (classicalValue_iff.1 hq)) h2.1 h2.2 (BraidDatum.orth (by omega) q hd).exists_model

/-- The models of the symplectic groups. -/
theorem exists_hasModel_symplectic
    {N : ℕ} (hN : 2 ≤ N) (q : ℂˣ) (hq : IsClassicalValue (q : ℂ)) :
    ∃ P : Param ℂ, P.q = q ∧ (P.r : ℂ) = -1 * (q : ℂ) ^ (2 * N + 1) ∧
      P.d = 1 + -1 * qInt q (2 * N + 1) ∧ HasModel.{v, u} (permissibleSymplectic N) P := by
  have hd := one_sub_qInt_ne_zero (by omega : 1 ≤ N) (classicalValue_iff.1 hq)
  have h2 := two_mem_permissibleSymplectic hN
  refine ⟨Param.symp N q hd, rfl, ?_, ?_, ?_⟩
  · simp [Param.symp]
  · simp [Param.symp, sub_eq_add_neg]
  · exact hasModel_of_isRegular (isRegular_permissibleSymplectic hd (classicalValue_iff.1 hq))
      h2.1 h2.2 (BraidDatum.symp N q hd).exists_model

/-- The models of the symplectic and ortho-symplectic fusion label sets at their parameters. -/
theorem exists_hasModel_fusion {o : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o false N M) (q : ℂ)
    (h : IsFusionParameter (labelSet o false N M) q (familyValue o N q)) :
    ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
      HasModel.{v, u} (labelSet o false N M) P := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨qu, rfl, -, hd, hd'⟩ := exists_loop_of_isFusionParameter h3 h
  have h2 := two_mem_labelSet h3
  cases o
  · have hr : ((Param.symp N qu (hd' rfl)).r : ℂ) = familyValue false N qu := by
      simp [Param.symp, familyValue]
    refine ⟨_, rfl, hr, hasModel_of_isRegular
      (isRegular_labelSet_false_false hN hM _ ?_) h2.1 h2.2
      (BraidDatum.symp N qu (hd' rfl)).exists_model⟩
    rw [hr]
    exact h
  · have hodd : Odd N := Nat.not_even_iff_odd.1 fun he =>
      not_isFusionParameter_orthoSymplecticLabels hN hM he _ _ (by rwa [← labelSet_true_false])
    have hr : ((Param.orth N qu (hd rfl)).r : ℂ) = familyValue true N qu := by
      simp [Param.orth, familyValue]
    refine ⟨_, rfl, hr, hasModel_of_isRegular
      (isRegular_labelSet_true_false hN hodd hM _ ?_ hr) h2.1 h2.2
      (BraidDatum.orth (by omega) qu (hd rfl)).exists_model⟩
    rw [hr]
    exact h

/-- A symplectic or ortho-symplectic fusion label set with a parameter has a labelled
categorification with the eigenvalues of a fusion triple. -/
theorem exists_fusion_model {o : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o false N M)
    (hodd : o = true → Odd N) :
    ∃ (A : Type w) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
      (X : YoungDiagram → 𝒞.C) (q r γ : ℂ), IsBoxRuleLabelling (labelSet o false N M) X ∧
        IsFusionTriple (labelSet o false N M) q r γ ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨q, hq, hp⟩ : ∃ q, IsFusionTriple (labelSet o false N M) q (familyValue o N q) 1 ∧
      IsFusionParameter (labelSet o false N M) q (familyValue o N q) := by
    cases o
    · rw [labelSet_false_false]
      exact exists_isFusionTriple_symplecticLabels (by omega) (by omega)
    · rw [labelSet_true_false]
      exact exists_isFusionTriple_orthoSymplecticLabels hN (hodd rfl) (by omega)
  obtain ⟨P, hPq, hPr, hP⟩ := exists_hasModel_fusion h3 q hp
  obtain ⟨A, _, B, 𝒞, X, hX, hev⟩ := hP.exists_categorification.{w}
  refine ⟨A, inferInstance, B, 𝒞, X, q, _, 1, hX, hq, ?_⟩
  rw [hPq, hPr] at hev
  rw [one_mul, one_mul, neg_one_mul]
  exact hev

/-- The reference categories of the orthogonal groups. -/
theorem exists_reference_orthogonal {N : ℕ} (hN : 3 ≤ N) (q : ℂˣ) (hq : IsClassicalValue (q : ℂ)) :
    ∃ P : Param ℂ, P.q = q ∧ (P.r : ℂ) = 1 * (q : ℂ) ^ (N - 1) ∧
      P.d = 1 + 1 * qInt q (N - 1) ∧ HasReference.{w, v, u} (permissibleOrthogonal N) P := by
  obtain ⟨P, h₁, h₂, h₃, h⟩ := exists_hasModel_orthogonal hN q hq
  exact ⟨P, h₁, h₂, h₃, h.hasReference⟩

/-- The reference categories of the symplectic groups. -/
theorem exists_reference_symplectic {N : ℕ} (hN : 2 ≤ N) (q : ℂˣ)
    (hq : IsClassicalValue (q : ℂ)) :
    ∃ P : Param ℂ, P.q = q ∧ (P.r : ℂ) = -1 * (q : ℂ) ^ (2 * N + 1) ∧
      P.d = 1 + -1 * qInt q (2 * N + 1) ∧ HasReference.{w, v, u} (permissibleSymplectic N) P := by
  obtain ⟨P, h₁, h₂, h₃, h⟩ := exists_hasModel_symplectic hN q hq
  exact ⟨P, h₁, h₂, h₃, h.hasReference⟩

/-- The reference categories of the symplectic and ortho-symplectic fusion label sets. -/
theorem exists_reference_fusion {o : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o false N M) (q : ℂ)
    (h : IsFusionParameter (labelSet o false N M) q (familyValue o N q)) :
    ∃ P : Param ℂ, (P.q : ℂ) = q ∧ (P.r : ℂ) = familyValue o N q ∧
      HasReference.{w, v, u} (labelSet o false N M) P := by
  obtain ⟨P, h₁, h₂, hP⟩ := exists_hasModel_fusion h3 q h
  exact ⟨P, h₁, h₂, hP.hasReference⟩

end TubaWenzl
