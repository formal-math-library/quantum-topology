import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Pure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Augmentation varieties of unlinks and of torus links on two strands
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact

/-- The unlink of `n` components: the fibre product over `Q` of `n` sets of the unknot. -/
theorem mem_augmentationSet_unlink_iff {n : ℕ} (lam μ : Fin n → ℂ) (Q : ℂ) :
    Fin.append (Fin.append μ lam) ![Q] ∈ augmentationSet n [] (n + n + 1) ↔
      Q ≠ 0 ∧ ∀ i, lam i ≠ 0 ∧ μ i ≠ 0 ∧ Q - lam i - μ i + lam i * μ i = 0 := by
  have hπ : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk [])) = 1 := by
    rw [← FreeGroup.one_eq_mk, map_one, map_one]
  simp only [mem_augmentationSet_pure_iff hπ, augments_pure_iff hπ]
  constructor
  · rintro ⟨l, m, q, hl, hm, rfl, a, -, hA', -⟩
    refine ⟨q.ne_zero, fun i => ⟨hl i ▸ (l i).ne_zero, hm i ▸ (m i).ne_zero, ?_⟩⟩
    have h := congrFun (congrFun hA' i) i
    simp [linkMatrix, homologyLeftMatrix, Matrix.map_one, Matrix.diagonal_mul] at h
    rw [hl, hm]
    linear_combination h
  · rintro ⟨hQ, h⟩
    refine ⟨fun i => Units.mk0 _ (h i).1, fun i => Units.mk0 _ (h i).2.1, Units.mk0 _ hQ,
      fun _ => rfl, fun _ => rfl, rfl, fun _ => 0, fun q => ?_, ?_, ?_⟩
    · simp [homologyBraidAction, homologyLift_cord _ _ _ q.2]
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp [linkMatrix, homologyLeftMatrix, Matrix.map_one, Matrix.diagonal_mul]
        linear_combination (h i).2.2
      · simp [linkMatrix, homologyLeftMatrix, Matrix.map_one, Matrix.diagonal_mul, hij]
    · ext i j
      by_cases hij : i = j
      · subst hij
        have := (h i).1
        simp [linkMatrix, homologyRightMatrix, Matrix.map_one, Matrix.mul_diagonal]
        field_simp
        linear_combination -(h i).2.2
      · simp [linkMatrix, homologyRightMatrix, Matrix.map_one, Matrix.mul_diagonal, hij]

section TwoStrands

variable {w : List (Fin (2 - 1) × Bool)}

/-- The points for a pure braid on two strands: the two cords have the values `x` and `y`. -/
theorem mem_augmentationSet_two_iff
    (hw : Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w)) = 1)
    (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 2 w 5 ↔
      ∃ L₁ L₂ M₁ M₂ q : ℂˣ, l₁ = L₁ ∧ l₂ = L₂ ∧ m₁ = M₁ ∧ m₂ = M₂ ∧ Q = q ∧
        ∃ x y : ℂ, Augments w ![L₁, L₂] ![M₁, M₂] q fun p => if p.1.1 = 0 then x else y := by
  have h : ![m₁, m₂, l₁, l₂, Q] = Fin.append (Fin.append ![m₁, m₂] ![l₁, l₂]) ![Q] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  refine (mem_augmentationSet_pure_iff hw _ _ Q).trans ⟨?_, ?_⟩
  · rintro ⟨l, m, q, hl, hm, rfl, a, ha⟩
    refine ⟨l 0, l 1, m 0, m 1, q, hl 0, hl 1, hm 0, hm 1, rfl, a ⟨(0, 1), by decide⟩,
      a ⟨(1, 0), by decide⟩, ?_⟩
    have e : ∀ f : Fin 2 → ℂˣ, ![f 0, f 1] = f := fun f => by
      funext i
      fin_cases i <;> rfl
    have e' : (fun p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2} => if p.1.1 = 0 then a ⟨(0, 1), by decide⟩
        else a ⟨(1, 0), by decide⟩) = a := by
      funext ⟨⟨i, j⟩, hij⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
    rwa [e, e, e']
  · rintro ⟨L₁, L₂, M₁, M₂, q, rfl, rfl, rfl, rfl, rfl, x, y, h⟩
    exact ⟨![L₁, L₂], ![M₁, M₂], q, fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl, rfl, _, h⟩

theorem toPerm_hopf : Braid.BraidGroup.toPerm 2
    (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin 1), true), (0, true)])) = 1 := by
  have e : FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)] =
      FreeGroup.of 0 * FreeGroup.of 0 := rfl
  rw [e, map_mul, map_mul, Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm_σ_eq_swap,
    Equiv.swap_mul_self]

/-- The Hopf link `σ₁²`. -/
theorem mem_augmentationSet_hopf_iff (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 2 [(0, true), (0, true)] 5 ↔
      (l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ Q ≠ 0) ∧
        (Q - l₁ - m₁ + l₁ * m₁ = 0 ∧ Q - l₂ - m₂ + l₂ * m₂ = 0 ∨ l₂ = m₁ ∧ l₁ = m₂) := by
  simp only [mem_augmentationSet_two_iff toPerm_hopf, augments_pure_iff toPerm_hopf]
  constructor
  · rintro ⟨L₁, L₂, M₁, M₂, q, rfl, rfl, rfl, rfl, rfl, x, y, h⟩
    simp only [AugmentsWith, Subtype.forall, Prod.forall, Fin.forall_fin_two, ← Matrix.ext_iff] at h
    simp [linkMatrix, homologyBraidAction, homologyLetterAction,
      homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
      homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
      Fin.sum_univ_two] at h
    have h₁ := L₁.ne_zero
    have h₂ := L₂.ne_zero
    have h₃ := M₁.ne_zero
    have h₄ := M₂.ne_zero
    refine ⟨⟨h₁, h₂, h₃, h₄, q.ne_zero⟩, ?_⟩
    obtain ⟨⟨f₁, f₂⟩, ⟨⟨e₁₁, -⟩, e₂₁, e₂₂⟩, ⟨-, g₁₂⟩, -⟩ := h
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      exact Or.inl ⟨by linear_combination e₁₁, by linear_combination e₂₂⟩
    · have h₅ : (L₂ : ℂ) = M₁ := by
        field_simp at g₁₂
        rcases not_and_or.1 hxy with hx | hy
        · exact mul_right_cancel₀ hx (by linear_combination g₁₂)
        · exact mul_right_cancel₀ hy (by linear_combination e₂₁)
      have h₆ : (L₁ : ℂ) * M₁ = L₂ * M₂ := by
        field_simp at f₁ f₂
        rcases not_and_or.1 hxy with hx | hy
        · exact mul_right_cancel₀ hx (by linear_combination -f₁)
        · exact mul_right_cancel₀ hy (by linear_combination f₂)
      refine Or.inr ⟨h₅, mul_right_cancel₀ h₃ ?_⟩
      rw [h₆, h₅, mul_comm]
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h⟩
    refine ⟨Units.mk0 _ h₁, Units.mk0 _ h₂, Units.mk0 _ h₃, Units.mk0 _ h₄, Units.mk0 _ h₅,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    suffices ∃ x y : ℂ, (x = 0 ∧ y = 0 ∨ l₂ = m₁ ∧ l₁ = m₂) ∧
        Q - l₁ - m₁ + l₁ * m₁ + m₁ * x * y = 0 ∧ Q - l₂ - m₂ + l₂ * m₂ + m₁ * x * y = 0 by
      obtain ⟨x, y, hxy, e₁, e₂⟩ := this
      refine ⟨x, y, ?_⟩
      simp only [AugmentsWith, Subtype.forall, Prod.forall, Fin.forall_fin_two, ← Matrix.ext_iff]
      simp [linkMatrix, homologyBraidAction, homologyLetterAction,
        homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
        homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd,
        Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
    rcases h with ⟨e₁, e₂⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 0, Or.inl ⟨rfl, rfl⟩, by simpa using e₁, by simpa using e₂⟩
    · refine ⟨1, -(Q - l₁ - l₂ + l₁ * l₂) / l₂, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- The values of the variables of the Hopf link at which its DGA has an augmentation. -/
theorem hasAugmentation_hopf_iff (l₁ l₂ m₁ m₂ Q : ℂˣ) :
    HasAugmentation (linkDifferential 2 [(0, true), (0, true)] ![l₁, l₂] ![m₁, m₂] Q) ↔
      (Q - l₁ - m₁ + l₁ * m₁ : ℂ) = 0 ∧ (Q - l₂ - m₂ + l₂ * m₂ : ℂ) = 0 ∨ l₂ = m₁ ∧ l₁ = m₂ := by
  have h : ![(m₁ : ℂ), m₂, l₁, l₂, Q] =
      Fin.append (Fin.append ![(m₁ : ℂ), m₂] ![(l₁ : ℂ), l₂]) ![(Q : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  have h' := mem_augmentationSet_hopf_iff l₁ l₂ m₁ m₂ Q
  rw [h, mem_augmentationSet_pure_iff toPerm_hopf] at h'
  rw [hasAugmentation_iff]
  simp only [Units.ne_zero, ne_eq, not_false_eq_true, and_self, true_and, Units.val_inj] at h'
  rw [← h']
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, _, _, Fin.forall_fin_two.2 ⟨rfl, rfl⟩, Fin.forall_fin_two.2 ⟨rfl, rfl⟩, rfl, a, ha⟩
  · rintro ⟨l, m, q, hl, hm, hq, a, ha⟩
    obtain rfl : ![l₁, l₂] = l :=
      funext <| Fin.forall_fin_two.2 ⟨Units.ext (hl 0), Units.ext (hl 1)⟩
    obtain rfl : ![m₁, m₂] = m :=
      funext <| Fin.forall_fin_two.2 ⟨Units.ext (hm 0), Units.ext (hm 1)⟩
    obtain rfl : Q = q := hq
    exact ⟨a, ha⟩

theorem toPerm_four : Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.mk 2
    (FreeGroup.mk [((0 : Fin 1), true), (0, true), (0, true), (0, true)])) = 1 := by
  have e : FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true), (0, true)] =
      FreeGroup.of 0 * FreeGroup.of 0 * (FreeGroup.of 0 * FreeGroup.of 0) := rfl
  rw [e, map_mul, map_mul, map_mul, map_mul, Braid.BraidGroup.mk_of,
    Braid.BraidGroup.toPerm_σ_eq_swap, Equiv.swap_mul_self, one_mul]

/-- The `(2, 4)` torus link `σ₁⁴`. -/
theorem mem_augmentationSet_four_iff (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 2 [(0, true), (0, true), (0, true), (0, true)] 5 ↔
      (l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ Q ≠ 0) ∧
        (Q - l₁ - m₁ + l₁ * m₁ = 0 ∧ Q - l₂ - m₂ + l₂ * m₂ = 0 ∨
          l₁ * m₁ ^ 2 = l₂ * m₂ ^ 2 ∧
            m₁ * l₁ ^ 2 + (-m₁ * m₂ ^ 2 + Q * m₂) * l₁ - m₂ ^ 3 = 0) := by
  simp only [mem_augmentationSet_two_iff toPerm_four, augments_pure_iff toPerm_four]
  constructor
  · rintro ⟨L₁, L₂, M₁, M₂, q, rfl, rfl, rfl, rfl, rfl, x, y, h⟩
    simp only [AugmentsWith, Subtype.forall, Prod.forall, Fin.forall_fin_two, ← Matrix.ext_iff] at h
    simp [linkMatrix, homologyBraidAction, homologyLetterAction,
      homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
      homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
      Fin.sum_univ_two] at h
    have h₁ := L₁.ne_zero
    have h₂ := L₂.ne_zero
    have h₃ := M₁.ne_zero
    have h₄ := M₂.ne_zero
    refine ⟨⟨h₁, h₂, h₃, h₄, q.ne_zero⟩, ?_⟩
    obtain ⟨⟨f₁, f₂⟩, ⟨⟨e₁₁, -⟩, e₂₁, e₂₂⟩, ⟨-, g₁₂⟩, -, g₂₂⟩ := h
    generalize (L₁ : ℂ) = l₁, (L₂ : ℂ) = l₂, (M₁ : ℂ) = m₁, (M₂ : ℂ) = m₂, (q : ℂ) = Q at *
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      exact Or.inl ⟨by linear_combination e₁₁, by linear_combination e₂₂⟩
    · field_simp at f₁ f₂ e₂₁ e₂₂ g₁₂ g₂₂
      have h₅ : l₁ * m₁ ^ 2 = l₂ * m₂ ^ 2 := by
        rcases not_and_or.1 hxy with hx | hy
        · exact mul_left_cancel₀ hx (by linear_combination -f₁)
        · exact mul_right_cancel₀ hy f₂
      have h₆ : m₂ * l₂ ^ 2 + (Q * m₁ - m₁ ^ 2 * m₂) * l₂ - m₁ ^ 3 = 0 := by
        rcases not_and_or.1 hxy with hx | hy
        · have h₇ : l₂ * m₂ = (Q - m₁) * (-(-(x * m₁ * y) + m₂) + -m₁) +
              Q * (-(x * m₁ * y) + m₂) := mul_left_cancel₀ hx (by linear_combination g₁₂)
          clear f₁ f₂ g₁₂ e₂₁ e₂₂ e₁₁ hxy hx h₅
          grind
        · have h₇ : -m₁ ^ 2 = l₂ * ((-(m₁ * (-(x * y) + 1)) + -m₂) * (1 - m₁) +
              -(m₁ ^ 2 * (-(x * y) + 1))) := mul_right_cancel₀ hy (by linear_combination e₂₁)
          clear f₁ f₂ g₁₂ e₂₁ g₂₂ e₁₁ hxy hy h₅
          grind
      refine Or.inr ⟨h₅, mul_left_cancel₀ (pow_ne_zero 3 h₃) ?_⟩
      linear_combination m₂ ^ 3 * h₆ + (m₁ ^ 2 * l₁ + l₂ * m₂ ^ 2 - m₁ ^ 2 * m₂ ^ 2 +
        Q * m₁ * m₂) * h₅
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h⟩
    refine ⟨Units.mk0 _ h₁, Units.mk0 _ h₂, Units.mk0 _ h₃, Units.mk0 _ h₄, Units.mk0 _ h₅,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [AugmentsWith, Subtype.forall, Prod.forall, Fin.forall_fin_two, ← Matrix.ext_iff]
    simp [linkMatrix, homologyBraidAction, homologyLetterAction,
        homologyLeftMatrix, homologyLetterLeft, homologyRightMatrix, homologyLetterRight,
        homologyLift_cord, homologyCrossingImage, blockMatrix, letterFst, letterSnd,
        Matrix.mul_apply, Fin.sum_univ_two]
    rcases h with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine ⟨0, 0, ?_⟩
      simp
      field_simp
      grind
    · refine ⟨1, 1 + m₂ / m₁ - m₂ - m₁ / l₂, ?_⟩
      obtain rfl : l₁ = l₂ * m₂ ^ 2 / m₁ ^ 2 := by field_simp; exact e₁
      obtain rfl : Q = m₁ * m₂ + m₁ ^ 2 / l₂ - l₂ * m₂ / m₁ := by
        field_simp at e₂ ⊢
        refine mul_left_cancel₀ (pow_ne_zero 3 h₄) ?_
        linear_combination e₂
      field_simp
      refine ⟨⟨trivial, trivial⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
end TwoStrands

end FurtherTheory.LinkAugmentation
