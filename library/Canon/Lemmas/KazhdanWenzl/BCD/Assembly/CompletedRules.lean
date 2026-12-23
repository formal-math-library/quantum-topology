/-
Walk rules on the completed orthogonal fusion label sets.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedModel
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Leaf
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Orthogonal
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.OrthogonalEffective

/-!
# The walk rules on the completed orthogonal label sets

At a parameter pair `(q, q ^ (N - 1))` of `orthogonalLabels N M` the printed set is regular
inside, and the step that leaves it at the hook `[M - 1, 1 ^ (N - 2)]` leads to the missing label.

* `TubaWenzl.hasCompletedRules`: the marked walk rules.
-/

namespace TubaWenzl

open YoungDiagram

variable {N M : ℕ}

/-- A parameter pair of the orthogonal label set in the family of `O(N)`: `q ^ 2` has the order
`N + M - 2`, and `q ^ (N + M - 2) = -1` for even `M`. -/
theorem orthogonal_parameter (hN : 3 ≤ N) (hM : 3 ≤ M) {q r : ℂ}
    (h : IsFusionParameter (orthogonalLabels N M) q r) (hr : r = q ^ (N - 1)) :
    IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧ (Even M → q ^ (N + M - 2) = -1) := by
  rw [← labelSet_true_true] at h
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM h
  obtain rfl : l = N + M - 2 := by
    rw [order_eq_exponent_add hl hb hb']
    simp only [exponent]
    omega
  refine ⟨hl, fun hev => ?_⟩
  obtain ⟨-, -, h'⟩ := hb'
  have e : -r⁻¹ = q ^ (M - 1) := h'.resolve_right fun h => Nat.not_odd_iff_even.2 hev h.1
  have hr0 : r ≠ 0 := fun h0 => by
    rw [h0, inv_zero, neg_zero] at e
    rw [h0] at hr
    have hq : q = 0 := eq_zero_of_pow_eq_zero hr.symm
    have h1 := hl.pow_eq_one
    rw [hq, zero_pow two_ne_zero, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  rw [show N + M - 2 = (N - 1) + (M - 1) by omega, pow_add, ← hr, ← e, mul_neg,
    mul_inv_cancel₀ hr0]


/-- A box rule that has the usual eigenvalues on the printed set is marked. -/
theorem WalkRule.IsBoxRule.isMarkedBoxRule {P : Param ℂ} {Γ : WalkRule P}
    {f : Γ.V → YoungDiagram} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hΓ : Γ.IsBoxRule (completedLabels N M) f)
    (hval : ∀ b c, f b ∈ orthogonalLabels N M → f c ∈ orthogonalLabels N M →
      Γ.val b c = P.stepValue (f b) (f c)) :
    Γ.IsMarkedBoxRule (completedLabels N M) f := by
  have h₃ : ∀ μ : YoungDiagram, μ.card ≤ 2 → μ ∈ orthogonalLabels N M := fun μ hμ => by
    have h := colLen_add_colLen_le μ
    have h' := colLen_add_colLen_le μ.transpose
    rw [YoungDiagram.colLen_transpose, YoungDiagram.colLen_transpose,
      YoungDiagram.card_transpose] at h'
    exact ⟨by omega, by omega⟩
  refine ⟨hΓ, ⟨.inl (h₃ _ (by decide)), .inl (h₃ _ (by decide)), .inl (h₃ _ (by decide))⟩,
    fun b c hb hc => ?_, fun b c hb hc => ?_⟩
  · rw [hval b c (hb ▸ h₃ _ (by decide)) (hc ▸ h₃ _ (by decide)), hb, hc, Param.stepValue,
      if_pos (by decide), show contentSum twoRow - contentSum oneBox = 0 + 1 by decide,
      P.content_add_one, P.content_zero, Param.right, mul_zero, add_zero]
  · rw [hval b c (hb ▸ h₃ _ (by decide)) (hc ▸ h₃ _ (by decide)), hb, hc, Param.stepValue,
      if_pos (by decide), show contentSum twoCol - contentSum oneBox = 0 - 1 by decide,
      P.content_sub_one, P.content_zero, Param.below, mul_zero, add_zero]

/-- **The walk rules of the completed orthogonal label sets.** -/
theorem hasCompletedRules
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M) :
    HasCompletedRules N M := by
  intro P hP hr
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨hq, hs⟩ := orthogonal_parameter hN hM hP hr
  have h := isRegularInside_orthogonalLabels hN hM hq hr hs two_ne_zero
  have he := hook_mem_orthogonalLabels hN hM
  obtain ⟨hle, hcard⟩ := hookShape_le_extraLabel hN hM
  obtain ⟨Γ, f, hΓ, hval⟩ := h.exists_leafRule two_ne_zero (d := extraLabel N M) he
    (fun e => by
      have := card_hookShape (M - 2) (N - 2)
      rw [e, YoungDiagram.card_bot] at this
      omega)
    (extraLabel_notMem hN) (Or.inl ⟨hle, hcard⟩) hcard
    (fun μ hμ hadj => (adjacent_extraLabel_iff hN hM).1
      ⟨orthogonalLabels_subset_completedLabels N M hμ, hadj⟩)
    (fun μ hμ hadj => (adjacent_hook hN hM hq hr hμ hadj).1)
    (fun μ hμ hadj => (adjacent_hook hN hM hq hr hμ hadj).2)
    (fun μ hμ hne => exists_isEffective_orthogonal hN hM hq hr hs hμ hne)
    (exists_isEffective_hook hN hM hq hr
      (h.stepGain_oneBox two_ne_zero (h.lower _ he _ fun ⟨i, j⟩ hij => by
        rw [oneBox, ← mem_cells] at hij
        simp [YoungDiagram.ofRowLens, YoungDiagram.cellsOfRowLens] at hij
        rw [mem_hookShape]
        omega)))
    (ratio_hook hN hM hq hr)
  rw [← completedLabels_eq_insert hN hM] at hΓ
  exact ⟨Γ, f, hΓ.isMarkedBoxRule hN hM hval⟩

end TubaWenzl
