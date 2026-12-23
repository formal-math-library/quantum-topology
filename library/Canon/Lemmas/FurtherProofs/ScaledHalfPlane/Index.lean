/-
The index of operators on half planes with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CappedPlane
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.DirectSum
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Homotopy

/-!
# The index

## Main results

* `ScaledHalfPlane.endIndex_const`: the index of a constant end in one variable.
* `ScaledHalfPlane.endIndex_consTerm`: a further variable with a constant term.
* `ScaledHalfPlane.exists_index`: the index is a sum over the ends, and its properties.
-/

open Set
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {c : ℝ} {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The index of the constant end `c` in one variable. -/
theorem endIndex_const (hc : ∀ n : ℤ, c ≠ n) :
    endIndex (fun _ => c • .id ℝ (Fin 1 → ℂ)) = ⌊c⌋ + 1 := by
  have h1 : ⌊(-1 / 2 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
  have h2 := endIndex_const_sub neg_half_ne hc
  rw [endIndex_neg_half, h1] at h2
  linarith

/-- A further variable with a constant term that is not integral. -/
theorem endIndex_consTerm (hc : ∀ n : ℤ, c ≠ n) (hT : IsInvertibleEnd T) :
    IsInvertibleEnd (consTerm c T) ∧ endIndex (consTerm c T) = endIndex T + ⌊c⌋ + 1 := by
  have hS := isInvertibleEnd_const hc
  have h0 : ContinuousOn (consTerm c T) (Icc 0 Real.pi) :=
    continuousOn_clm_apply.2 fun v => continuousOn_pi.2 <| Fin.cases continuousOn_const fun k =>
      continuousOn_pi.1 (hT.1.clm_apply continuousOn_const) k
  have h1 (z : ℂ) (v : Fin (d + 1) → ℂ) : endTerm (consTerm c T) z v 0 =
      endTerm (fun _ => c • .id ℝ (Fin 1 → ℂ)) z (fun _ => v 0) 0 := rfl
  have h2 (z : ℂ) (v : Fin (d + 1) → ℂ) (k : Fin d) : endTerm (consTerm c T) z v k.succ =
      endTerm T z (fun k => v k.succ) k := rfl
  have hX := isMarking_singleton (a := 0) (by simp)
  have ht {n : ℕ} {T : ℝ → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hT : ContinuousOn T (Icc 0 Real.pi)) :
      IsTerm {0} (endTerm T) := by
    simpa using (hasLimits_endTerm hT (a := 0) (by simp)).isTerm hX
  refine ⟨⟨h0, (isFredholm_index_split hX isWeight_one (ht h0) (ht hS.1) (ht hT.1)
    (fun z _ => h1 z) fun z _ => h2 z).1 hS.2 hT.2⟩, ?_⟩
  have h3 := (isFredholm_index isMarking_cap (hasLimits_endIndex hS.1) (fun _ _ _ => hS) hS).1
  have h4 := (isFredholm_index isMarking_cap (hasLimits_endIndex hT.1) (fun _ _ _ => hT) hT).1
  have h5 := ((isFredholm_index_split isMarking_cap isWeight_one
    ((hasLimits_endIndex h0).isTerm isMarking_cap) ((hasLimits_endIndex hS.1).isTerm isMarking_cap)
    ((hasLimits_endIndex hT.1).isTerm isMarking_cap) (fun _ _ _ => rfl)
    fun _ _ _ _ => rfl).2 h3 h4).2
  have h6 := endIndex_const hc
  rw [endIndex] at h6 ⊢
  rw [h5, h6, endIndex]
  ring

/-- **The index** of an operator on the half plane with marked points is the sum of contributions of
its ends, one number `μ d T` for each invertible term `T`.  It is constant along paths of invertible
terms, and a further variable with the constant term `c` adds the number of the integers
`0 ≤ n < c`, or takes off that of the integers `c < n < 0`. -/
theorem exists_index :
    ∃ μ : ∀ d, (ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) → ℤ,
      (∀ (d : ℕ) (X : Finset ℂ) (B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ)
          (T : ℂ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ),
        IsMarking X → ContinuousOn B (upperHalf \ X) →
        (∀ a ∈ X, a.im = 0 → IsInvertibleEnd (T a) ∧ HasEnd B a (T a)) →
        IsInvertibleEnd T' → HasTop B T' →
        (operator X (fun _ => 1) (realBoundary d) B).toLinearMap.index =
          μ d T' - ∑ a ∈ X with a.im = 0, μ d (T a)) ∧
      (∀ (d : ℕ) (T : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ),
        ContinuousOn (fun x : ℝ × ℝ => T x.1 x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) →
        (∀ s ∈ Icc (0 : ℝ) 1, IsInvertibleEnd (T s)) → μ d (T 0) = μ d (T 1)) ∧
      ∀ (d : ℕ) (c : ℝ) (T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ), (∀ n : ℤ, c ≠ n) →
        IsInvertibleEnd T → IsInvertibleEnd (consTerm c T) ∧
          μ (d + 1) (consTerm c T) = μ d T + ⌊c⌋ + 1 :=
  ⟨fun _ => endIndex, fun _ _ _ _ _ hX hB hT hT' hBT' => index_operator_eq hX hB hT hT' hBT',
    fun _ _ => endIndex_eq_of_homotopy, fun _ _ _ => endIndex_consTerm⟩

end ScaledHalfPlane

end
