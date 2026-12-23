/-
Elementary facts about valuing balls: counting cuts, closure under equivalence, gluing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Sides

/-!
# Elementary facts about the valuation

Values mark their balls and may be replaced by equivalent markings. The number of cuts of a
derivation is recorded, and gluing along a cut is written without a chosen pocket. Star-like
values are carried along paths through star-like balls.

## Main definitions and results

* `HandleCalculus.Gamma4.IsValueN`: a value with a given number of cuts.
* `HandleCalculus.Gamma4.IsGlue`: the marking glued from markings of the two sides of a cut.
* `HandleCalculus.Gamma4.IsStarValue.transport`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- The marking of a straight ball given by cutting a given number of times. -/
inductive IsValueN (A : Finset ℝ) :
    ℕ → Set (ℂ × ℝ) → ((ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) → Prop
  | star {B : Set (ℂ × ℝ)} {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsStarValue B φ)
      (hA : ∀ a ∈ A, Disjoint (frontier B) (Prod.snd ⁻¹' {a})) : IsValueN A 0 B φ
  | push {B B₁ B₂ : Set (ℂ × ℝ)} {φ φ₁ φ₂ R : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {n₁ n₂ : ℕ} (c : Cut)
      (hc : c.IsAt A) (hs : c.Splits B B₁ B₂) (h₁ : IsValueN A n₁ B₁ φ₁)
      (h₂ : IsValueN A n₂ B₂ φ₂) (hR : IsPush c B₂ φ₁ R) (hφ : φ '' unitBall = B)
      (h : MarkingEquiv (φ₂.trans R) φ) : IsValueN A (n₁ + n₂ + 1) B φ

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)} {φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Values are the values with some number of cuts. -/
theorem isValue_iff : IsValue A B φ ↔ ∃ n, IsValueN A n B φ := by
  constructor
  · intro h
    induction h with
    | star h hA => exact ⟨0, .star h hA⟩
    | push c hc hs _ _ hR hφ h ih₁ ih₂ =>
      obtain ⟨n₁, h₁⟩ := ih₁
      obtain ⟨n₂, h₂⟩ := ih₂
      exact ⟨_, .push c hc hs h₁ h₂ hR hφ h⟩
  · rintro ⟨n, h⟩
    induction h with
    | star h hA => exact .star h hA
    | push c hc hs _ _ hR hφ h ih₁ ih₂ => exact .push c hc hs ih₁ ih₂ hR hφ h

/-- A value marks its ball. -/
theorem IsValueN.image_eq {n : ℕ} (h : IsValueN A n B φ) : φ '' unitBall = B := by
  cases h with
  | star h => exact h.choose_spec.2.2.2.1
  | push _ _ _ _ _ _ hφ => exact hφ

/-- A marking equivalent to a star-like value is one. -/
theorem IsStarValue.congr (h : IsStarValue B φ) (he : MarkingEquiv φ φ') :
    IsStarValue B φ' := by
  obtain ⟨Φ, hΦ, hst, h0, himg, h1⟩ := h
  exact ⟨Φ, hΦ, hst, h0, he.image_eq ▸ himg, h1.trans he⟩

/-- A marking equivalent to a value is one, with the same number of cuts. -/
theorem IsValueN.congr {n : ℕ} (h : IsValueN A n B φ) (he : MarkingEquiv φ φ') :
    IsValueN A n B φ' := by
  cases h with
  | star h hA => exact .star (h.congr he) hA
  | push c hc hs h₁ h₂ hR hφ h => exact .push c hc hs h₁ h₂ hR (he.image_eq ▸ hφ) (h.trans he)

/-- A marking equivalent to a value is one. -/
theorem IsValue.congr (h : IsValue A B φ) (he : MarkingEquiv φ φ') : IsValue A B φ' := by
  obtain ⟨n, hn⟩ := isValue_iff.1 h
  exact isValue_iff.2 ⟨n, hn.congr he⟩

/-- **Transport of star-like values** along a path through star-like balls. -/
theorem IsStarValue.transport {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hst : ∀ t ∈ Icc (0 : ℝ) 1, IsStar (Φ t '' unitBall))
    (h : IsStarValue (Φ 0 '' unitBall) φ) (he : MarkingEquiv φ (Φ 0)) :
    IsStarValue (Φ 1 '' unitBall) (Φ 1) := by
  obtain ⟨Ψ, hΨ, hΨst, ⟨c, r, hr, h0⟩, himg, h1⟩ := h
  set s₁ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  set s₂ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hs₁ : ContDiff ℝ ∞ s₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hs₂ : ContDiff ℝ ∞ s₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun t => ((Ψ (s₁ t)).trans (Φ 0).symm).trans (Φ (s₂ t)),
    ((hΨ.reparam hs₁).trans_const _).trans (hΦ.reparam hs₂), fun t _ => ?_, ⟨c, r, hr, fun p => ?_⟩,
    rfl, ?_⟩
  · rcases le_total t (1 / 2) with h2 | h2
    · have e : s₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [image_trans, image_trans, e, ← image_trans, ← image_trans]
      have : (Φ 0).symm.trans (Φ 0) = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ :=
        (Φ 0).symm_trans_self
      rw [image_trans, image_trans, ← image_trans (Φ 0).symm (Φ 0), this]
      simpa using hΨst _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · have e : s₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [image_trans, image_trans, e, h1.image_eq, he.image_eq, symm_image_image]
      exact hst _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · simp only [s₁, s₂, mul_zero, zero_sub, Real.smoothTransition.zero,
      Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
    change Φ 0 ((Φ 0).symm (Ψ 0 p)) = c + r • p
    rw [Diffeomorph.apply_symm_apply, h0]
  · have e₁ : s₁ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e₂ : s₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [e₁, e₂]
    refine (((h1.trans he).comp_left (Φ 0).symm).comp_left (Φ 1)).trans
      (MarkingEquiv.of_eqOn fun p _ => ?_)
    change Φ 1 ((Φ 0).symm (Φ 0 p)) = Φ 1 p
    rw [Diffeomorph.symm_apply_apply]

/-- The marking of `B` glued from markings of the two sides of a cut: one side is pushed across
the other when the neck is outside the latter. -/
def IsGlue (c : Cut) (B B₁ B₂ : Set (ℂ × ℝ)) (φ₁ φ₂ φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  φ '' unitBall = B ∧
    ((c.map 0 ∉ B₁ ∧ ∃ R, IsPush c B₂ φ₁ R ∧ MarkingEquiv (φ₂.trans R) φ) ∨
      (c.map 0 ∉ B₂ ∧ ∃ R, IsPush c.flip B₁ φ₂ R ∧ MarkingEquiv (φ₁.trans R) φ))

/-- A glued marking of values is a value. -/
theorem IsGlue.isValueN {c : Cut} {B₁ B₂ : Set (ℂ × ℝ)} {φ₁ φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    {n₁ n₂ : ℕ} (hc : c.IsAt A) (hd : c.Divides B B₁ B₂) (h₁ : IsValueN A n₁ B₁ φ₁)
    (h₂ : IsValueN A n₂ B₂ φ₂) (h : IsGlue c B B₁ B₂ φ₁ φ₂ φ) :
    IsValueN A (n₁ + n₂ + 1) B φ := by
  obtain ⟨himg, ⟨hn, R, hR, he⟩ | ⟨hn, R, hR, he⟩⟩ := h
  · exact .push c hc (Cut.splits_iff.2 ⟨hd, hn⟩) h₁ h₂ hR himg he
  · rw [add_comm n₁ n₂]
    refine .push c.flip ?_ (Cut.splits_iff.2 ⟨hd.flip, by rwa [Cut.map_flip_zero]⟩) h₂ h₁ hR himg he
    exact ⟨hc.1, fun a ha hne => by simpa [Cut.flip] using hc.2 a ha hne⟩

/-- A value with a cut is glued from the values of the sides. -/
theorem IsValueN.cases_glue {n : ℕ} (h : IsValueN A n B φ) :
    (n = 0 ∧ IsStarValue B φ ∧ ∀ a ∈ A, Disjoint (frontier B) (Prod.snd ⁻¹' {a})) ∨
      ∃ (c : Cut) (B₁ B₂ : Set (ℂ × ℝ)) (φ₁ φ₂ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (n₁ n₂ : ℕ),
        c.IsAt A ∧ c.Divides B B₁ B₂ ∧ IsValueN A n₁ B₁ φ₁ ∧ IsValueN A n₂ B₂ φ₂ ∧
          n = n₁ + n₂ + 1 ∧ IsGlue c B B₁ B₂ φ₁ φ₂ φ := by
  cases h with
  | star h hA => exact .inl ⟨rfl, h, hA⟩
  | push c hc hs h₁ h₂ hR hφ h =>
    obtain ⟨hd, hn⟩ := Cut.splits_iff.1 hs
    exact .inr ⟨c, _, _, _, _, _, _, hc, hd, h₁, h₂, rfl, hφ, .inl ⟨hn, _, hR, h⟩⟩

/-- A ball with no circle on the levels is valued by its star-like value only. -/
theorem IsValueN.eq_zero {n : ℕ} (h : IsValueN A n B φ)
    (hA : ∀ a ∈ A, Disjoint (frontier B) (Prod.snd ⁻¹' {a})) : n = 0 ∧ IsStarValue B φ := by
  rcases h.cases_glue with ⟨h0, hs, -⟩ | ⟨c, B₁, B₂, -, -, -, -, hc, hd, -⟩
  · exact ⟨h0, hs⟩
  · exfalso
    obtain ⟨-, -, -, κ, -, P, Q, -, -, -, -, -, he, -⟩ := hd
    have hm : ((1 : ℂ), (0 : ℝ)) ∈ c.map ⁻¹' frontier B :=
      he ▸ Or.inl (Or.inr ⟨by simp, by norm_num⟩)
    exact disjoint_left.1 (hA _ hc.1) hm (by simp)

end HandleCalculus.Gamma4

end
