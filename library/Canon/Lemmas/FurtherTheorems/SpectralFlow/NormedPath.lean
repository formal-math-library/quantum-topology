/-
Pair sums of a path of interactions of finite norm and of its derivatives.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.InteractionNorm

/-!
# Bounds of paths of finite norm

* `FurtherTheorems.SpectralFlow.exists_hasPairSums_card`: bounds of the terms, multiplied by the
  cardinality of their sets, when these multiples have finite norm.
* `FurtherTheorems.SpectralFlow.interactionNorm_lt_top`: an interaction with such bounds has finite
  norm.
-/

open Set Quantum.Lattice StandardForms.SpectralFlow
open scoped ENNReal

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {F : ℝ → ℝ}

/-- When the terms multiplied by the cardinality of their sets have finite norm for `F`, there are
bounds of the terms whose multiples have sums through two sites dominated by `F`. -/
theorem exists_hasPairSums_card (hF : ∀ r, 0 ≤ r → 0 < F r)
    {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} (hΦ : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1))
    (h : interactionNorm F (Icc (0 : ℝ) 1) (fun s X => (X.card : ℂ) • Φ s X) < ⊤) :
    ∃ (c : Finset V → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ c X) ∧
      HasPairSums id (fun X => max 1 (X.card : ℝ) * c X) (fun x y => F (dist x y)) K := by
  obtain ⟨g, K, hK0, hg, hK⟩ := exists_hasPairSums hF (Φ := fun s X => (X.card : ℂ) • Φ s X)
    (fun X => (hΦ X).const_smul (X.card : ℂ)) h
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ ∅)
  refine ⟨fun X => if X.Nonempty then g X / X.card else B₀, K, hK0, fun s hs X => ?_,
    fun x y T hT => ?_⟩
  · dsimp only
    split_ifs with hX
    · rw [le_div_iff₀ (Nat.cast_pos.2 hX.card_pos), mul_comm]
      refine le_trans (le_of_eq ?_) (hg s hs X)
      rw [norm_smul, Complex.norm_natCast]
    · obtain rfl : X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hX
      exact hB₀ s hs
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun X hX => ?_)) (hK x y T hT)
    have hne : X.Nonempty := ⟨x, (hT X hX).1⟩
    have h1 : (1 : ℝ) ≤ X.card := Nat.one_le_cast.2 hne.card_pos
    simp only [if_pos hne]
    rw [max_eq_right h1, mul_div_cancel₀ _ (zero_lt_one.trans_le h1).ne']

/-- Bounds whose sums over the sets through two sites are dominated by `F` make the norm finite. -/
theorem interactionNorm_lt_top {κ : Type*} {S : Set κ} {Ψ : κ → ∀ X : Finset V, VolumeOp d X}
    (hF : ∀ r, 0 ≤ r → 0 < F r) {b : Finset V → ℝ} (hb : ∀ s ∈ S, ∀ X, ‖Ψ s X‖ ≤ b X)
    (hb0 : ∀ X, 0 ≤ b X) {K : ℝ} (hK : HasPairSums id b (fun x y => F (dist x y)) K) :
    interactionNorm F S Ψ < ⊤ := by
  refine lt_of_le_of_lt (iSup₂_le fun x y => ?_) (ENNReal.ofReal_lt_top (r := K))
  have hpos := hF _ (dist_nonneg (x := x) (y := y))
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul' hpos.le, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  calc ∑ X ∈ T, ⨆ s ∈ S, ‖Ψ s X‖ₑ ≤ ∑ X ∈ T, ENNReal.ofReal (b X) :=
        Finset.sum_le_sum fun X _ => iSup₂_le fun s hs => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hb s hs X)
    _ = ENNReal.ofReal (∑ X ∈ T.map (Function.Embedding.subtype _), b X) := by
        rw [Finset.sum_map, ENNReal.ofReal_sum_of_nonneg fun X _ => hb0 _]
        rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hK x y _ fun X hX => by
        obtain ⟨Y, -, rfl⟩ := Finset.mem_map.1 hX
        exact Y.2)

end FurtherTheorems.SpectralFlow
