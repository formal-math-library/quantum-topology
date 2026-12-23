/-
Labellings of a braided category by a fusion label set with both bounds at least three.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.CrossingData
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.RegularTriple

/-!
# Labellings with the parameters of a fusion triple

* `TubaWenzl.IsRegularLabelling`: a labelling under the one-box rule, by a set with all diagrams of
  at most three boxes, with the eigenvalues of a regular triple.
* `TubaWenzl.IsRegularLabelling.transpose`: the labels may be transposed.
* `TubaWenzl.IsRegularLabelling.exists_crossingData`: the braiding of the object of one box.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl KazhdanWenzl.SelfDual

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The simple objects are labelled under the one-box rule by a set of diagrams that is connected
below and contains all diagrams of at most three boxes, and the braiding of the object of one box
has the eigenvalues of a regular triple. -/
structure IsRegularLabelling (S : Set YoungDiagram) (X : YoungDiagram → C) (l n : ℕ)
    (q r γ : ℂ) : Prop where
  /-- The one-box rule. -/
  labelling : IsBoxRuleLabelling S X
  /-- Each label but the empty diagram has a label with one box less below it. -/
  lower : IsConnectedBelow S
  /-- The diagrams of at most three boxes are labels. -/
  mem : ∀ μ : YoungDiagram, μ.card ≤ 3 → μ ∈ S
  /-- The parameters. -/
  triple : IsRegularTriple l n q r γ
  /-- The eigenvalues of the braiding. -/
  eigenvalues : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹)

variable {S : Set YoungDiagram} {X : YoungDiagram → C} {l n : ℕ} {q r γ : ℂ}

/-- The labels may be transposed. -/
theorem IsRegularLabelling.transpose (R : IsRegularLabelling S X l n q r γ) :
    IsRegularLabelling (YoungDiagram.transpose ⁻¹' S) (fun μ => X μ.transpose) l (l - n) (-q⁻¹) r
      γ := by
  refine ⟨R.labelling.transpose, fun μ hμ h => ?_, fun μ hμ => R.mem _ ?_, R.triple.transpose, ?_⟩
  · obtain ⟨ν, hν, hle, hc⟩ := R.lower _ hμ (by rwa [YoungDiagram.card_transpose])
    refine ⟨ν.transpose, by rwa [Set.mem_preimage, ν.transpose_transpose], ?_, ?_⟩
    · exact μ.transpose_transpose ▸ YoungDiagram.transpose_mono hle
    · rwa [YoungDiagram.card_transpose] at hc ⊢
  · rwa [YoungDiagram.card_transpose]
  · have key : ∀ Z A B : C, Z = X oneBox → A = X twoCol → B = X twoRow →
        HasEigenvalues Z A B (γ * -q⁻¹) (-γ * (-q⁻¹)⁻¹) (γ * r⁻¹) := by
      rintro _ _ _ rfl rfl rfl
      rw [inv_neg, inv_inv, neg_mul_neg, mul_neg, ← neg_mul]
      exact ⟨R.eigenvalues.2.1, R.eigenvalues.1, R.eigenvalues.2.2⟩
    exact key _ _ _ (congrArg X oneBox_transpose) (congrArg X twoRow_transpose)
      (congrArg X twoCol_transpose)

/-- The squares of the eigenvalues. -/
theorem IsRegularTriple.sq_ne (h : IsRegularTriple l n q r γ) :
    (γ * q) ^ 2 ≠ (-γ * q⁻¹) ^ 2 ∧ (γ * q) ^ 2 ≠ (γ * r⁻¹) ^ 2 ∧ (-γ * q⁻¹) ^ 2 ≠ (γ * r⁻¹) ^ 2 ∧
      (γ * r⁻¹) ^ 2 ≠ -(γ * q * (-γ * q⁻¹)) := by
  have h2 := h.two_le
  have h2' := h.add_two_le
  have hγ : γ ^ 2 ≠ 0 := fun h0 => zero_ne_one (α := ℂ) (by
    rw [← h.gamma_pow, show γ ^ 4 = (γ ^ 2) ^ 2 by ring, h0, zero_pow two_ne_zero])
  have hq : q ^ 2 ≠ 0 := h.isPrimitiveRoot.ne_zero (by omega)
  have hr : r ^ 2 ≠ 0 := h.sq_eq ▸ pow_ne_zero n hq
  have hp : ∀ k : ℕ, 0 < k → k < l → (q ^ 2) ^ k ≠ 1 := fun k h0 hk =>
    h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt h0.ne' hk
  simp only [mul_pow, neg_sq, inv_pow]
  refine ⟨fun e => hp 2 two_pos (by omega) ?_, fun e => hp (n + 1) (by omega) (by omega) ?_,
    fun e => hp (n - 1) (by omega) (by omega) ?_, fun e => hp n (by omega) (by omega) ?_⟩
  · have e' := mul_left_cancel₀ hγ e
    rw [sq (q ^ 2)]
    nth_rw 1 [e']
    exact inv_mul_cancel₀ hq
  · have e' := mul_left_cancel₀ hγ e
    rw [pow_succ, ← h.sq_eq, e', mul_inv_cancel₀ hr]
  · have e' := inv_injective (mul_left_cancel₀ hγ e)
    refine mul_right_cancel₀ hq ?_
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← h.sq_eq, ← e', one_mul]
  · have e' : γ ^ 2 * (r ^ 2)⁻¹ = γ ^ 2 * 1 := by
      have hq' : q ≠ 0 := (pow_ne_zero_iff two_ne_zero).1 hq
      rw [e]
      field_simp
    rw [← h.sq_eq, ← inv_eq_one, mul_left_cancel₀ hγ e']

variable [IsTensor ℂ C] [IsSemisimple C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The object of one box is dual to itself, and its braiding satisfies the relations of the three
eigenvalues. -/
theorem IsRegularLabelling.exists_crossingData (R : IsRegularLabelling S X l n q r γ) :
    ∃ (_ : ExactPairing (X oneBox) (X oneBox)) (δ : ℂ),
      CrossingData (X oneBox) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) δ := by
  have hs := R.labelling.hasThreeSummandSquare ℂ (R.mem _ (by decide)) (R.mem _ (by decide))
  obtain ⟨p⟩ := hs.nonempty_exactPairing ℂ
  let := p
  obtain ⟨δ, E, F, hD, -⟩ := hs.exists_eigenDecomposition ℂ R.eigenvalues.1.2
    R.eigenvalues.2.1.2 R.eigenvalues.2.2.2
  exact ⟨p, δ, CrossingData.of_eigenDecomposition hD fun e => R.triple.sq_ne.1 (by rw [e])⟩

end TubaWenzl
