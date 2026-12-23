/-
The eigenvalues of two one-box labellings of one braided category by a fusion label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Permissible
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.CommonSummand
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.SameSquare

/-!
# Two labellings of one category

* `TubaWenzl.HasThreeSummandSquare.finrank_end_tensor_eq_one`: the product of two objects whose
  squares have only the unit object in common.
* `TubaWenzl.exists_sign_of_labellings`: two labellings of one braided category by a fusion label
  set have the same eigenvalues up to a common sign and an exchange of the first two.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat Module

universe w v u

section

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsSemisimple C]

/-- If the squares of two objects have only the unit object in common, the endomorphisms of their
product have dimension `1`. -/
theorem HasThreeSummandSquare.finrank_end_tensor_eq_one {x A B y A' B' : C}
    (h : HasThreeSummandSquare x A B) (h' : HasThreeSummandSquare y A' B')
    (h₁ : IsEmpty (A ≅ A')) (h₂ : IsEmpty (A ≅ B')) (h₃ : IsEmpty (B ≅ A'))
    (h₄ : IsEmpty (B ≅ B')) : finrank k (y ⊗ x ⟶ y ⊗ x) = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := h.simple_left
  have := h.simple_right
  have := h'.simple_left
  have := h'.simple_right
  obtain ⟨p⟩ := h.nonempty_exactPairing k
  obtain ⟨p'⟩ := h'.nonempty_exactPairing k
  have hs : ∀ {Z W : C}, IsEmpty (Z ≅ W) → IsEmpty (W ≅ Z) := fun h => ⟨fun e => h.false e.symm⟩
  rw [(Semisimple.tensorLeftHomLinearEquiv (k := k) x y y (y ⊗ x)).finrank_eq,
    (Linear.homCongr k (Iso.refl x) (α_ y y x).symm).finrank_eq, ← finrank_hom_tensor_right k x x x,
    h'.finrank_hom_square k h, finrank_hom_simple_eq_zero k (hs h₁),
    finrank_hom_simple_eq_zero k (hs h₂), finrank_hom_simple_eq_zero k (hs h₃),
    finrank_hom_simple_eq_zero k (hs h₄)]

end

variable {A : Type w} [Ring A] {B : Set A} {L : Set YoungDiagram} {o o' : Bool} {N M : ℕ}

/-- **Two labellings of one category.** The eigenvalues of two labellings of one braided category by
a fusion label set agree up to a common sign and an exchange of the first two. -/
theorem exists_sign_of_labellings
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o o' N M) (hL : IsConnectedBelow L)
    (hsub : labelSet o o' N M ⊆ L) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    (X Y : YoungDiagram → 𝒞.C) (hX : IsBoxRuleLabelling L X) (hY : IsBoxRuleLabelling L Y)
    (q r γ q' r' γ' : ℂ) (h : IsFusionTriple (labelSet o o' N M) q r γ)
    (h' : IsFusionTriple (labelSet o o' N M) q' r' γ')
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (he' : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹)) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ γ' * r'⁻¹ = s * (γ * r⁻¹) ∧
      (γ' * q' = s * (γ * q) ∧ -γ' * q'⁻¹ = s * (-γ * q⁻¹) ∨
        γ' * q' = s * (-γ * q⁻¹) ∧ -γ' * q'⁻¹ = s * (γ * q)) := by
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  have := 𝒞.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒞.C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ 𝒞.C := IsMultitensor.monoidalLinear
  have hmem : ∀ μ : YoungDiagram, μ.card ≤ 3 → μ ∈ L := fun μ hμ => hsub (by
    have h1 := colLen_add_colLen_le μ
    have h2 := colLen_add_colLen_le μ.transpose
    rw [YoungDiagram.colLen_transpose, YoungDiagram.colLen_transpose,
      YoungDiagram.card_transpose] at h2
    exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩)
  have R : IsRegularLabelling L X _ _ q r γ := ⟨hX, hL, hmem, h.isRegularTriple hN hM, he⟩
  have R' : IsRegularLabelling L Y _ _ q' r' γ' := ⟨hY, hL, hmem, h'.isRegularTriple hN hM, he'⟩
  have key : ∀ {Z W : YoungDiagram → 𝒞.C} {S S' : Set YoungDiagram} {l n n' : ℕ} {p p' : ℂ},
      IsRegularLabelling S Z l n p r γ → IsRegularLabelling S' W l n' p' r' γ' →
      Nonempty (Z twoRow ≅ W twoRow) → ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ γ' * p' = s * (γ * p) ∧
        -γ' * p'⁻¹ = s * (-γ * p⁻¹) ∧ γ' * r'⁻¹ = s * (γ * r⁻¹) :=
    fun {Z W _ _ _ _ _ _ _} hZ hW ⟨i⟩ => (isEmpty_or_nonempty (Z twoCol ≅ W twoCol)).elim
      (exists_sign_of_common_row hZ hW i) fun ⟨j⟩ => exists_sign_of_same_square 𝒞 hZ hW i j
  have hinv : ∀ z : ℂ, (-z⁻¹)⁻¹ = -z := fun z => by rw [inv_neg, inv_inv]
  by_cases h₁ : Nonempty (X twoRow ≅ Y twoRow)
  · obtain ⟨s, hs, e1, e2, e3⟩ := key R R' h₁
    exact ⟨s, hs, e3, .inl ⟨e1, e2⟩⟩
  by_cases h₂ : Nonempty (X twoRow ≅ Y twoCol)
  · obtain ⟨s, hs, e1, e2, e3⟩ := key R R'.transpose (by simpa only [twoRow_transpose] using h₂)
    rw [hinv] at e2
    exact ⟨s, hs, e3, .inr ⟨by linear_combination e2, by linear_combination e1⟩⟩
  by_cases h₃ : Nonempty (X twoCol ≅ Y twoRow)
  · obtain ⟨s, hs, e1, e2, e3⟩ := key R.transpose R' (by simpa only [twoRow_transpose] using h₃)
    rw [hinv] at e2
    exact ⟨s, hs, e3, .inr ⟨by linear_combination e1, by linear_combination e2⟩⟩
  by_cases h₄ : Nonempty (X twoCol ≅ Y twoCol)
  · obtain ⟨s, hs, e1, e2, e3⟩ := key R.transpose R'.transpose
      (by simpa only [twoRow_transpose] using h₄)
    rw [hinv, hinv] at e2
    exact ⟨s, hs, e3, .inl ⟨by linear_combination e2, by linear_combination e1⟩⟩
  have hX₃ := hX.hasThreeSummandSquare ℂ (hmem twoRow (by decide)) (hmem twoCol (by decide))
  have hY₃ := hY.hasThreeSummandSquare ℂ (hmem twoRow (by decide)) (hmem twoCol (by decide))
  have := hY₃.simple
  exact (finrank_end_tensor_ne_one hX hL he' R'.triple.sq_ne.1 (hX₃.finrank_end_tensor_eq_one ℂ hY₃
    (not_nonempty_iff.1 h₁) (not_nonempty_iff.1 h₂) (not_nonempty_iff.1 h₃)
    (not_nonempty_iff.1 h₄))).elim

end TubaWenzl
