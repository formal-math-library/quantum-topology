/-
The bounds through two sites of a path of interactions of finite norm.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.Comparison
import Canon.StandardForms.SpectralFlow

/-!
# Paths of interactions of finite norm

* `FurtherTheorems.SpectralFlow.exists_hasPairSums`: a continuous path of interactions of finite norm
  for a decay function has bounds whose sums over the sets through two sites are dominated by the
  function of their distance.
-/

open Set Quantum.Lattice StandardForms.SpectralFlow
open scoped ENNReal

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {F : ℝ → ℝ}

/-- A continuous path of interactions of finite norm for `F` has bounds whose sums over the sets
through two sites are at most a multiple of `F` of their distance. -/
theorem exists_hasPairSums (hF : ∀ r, 0 ≤ r → 0 < F r)
    {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} (hΦ : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1))
    (h : interactionNorm F (Icc (0 : ℝ) 1) Φ < ⊤) :
    ∃ (b : Finset V → ℝ) (K : ℝ), 0 ≤ K ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ b X) ∧
      HasPairSums id b (fun x y => F (dist x y)) K := by
  choose t ht hmax using fun X => isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (hΦ X).norm
  refine ⟨fun X => ‖Φ (t X) X‖, (interactionNorm F (Icc (0 : ℝ) 1) Φ).toReal, ENNReal.toReal_nonneg,
    fun s hs X => hmax X hs, fun x y I hI => ?_⟩
  have hpos := hF (dist x y) dist_nonneg
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hpos.le)).1 ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine le_trans ?_ ((ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top).1
    (le_iSup₂_of_le x y le_rfl))
  rw [← Finset.sum_subtype_of_mem (fun X => ENNReal.ofReal ‖Φ (t X) X‖) hI]
  refine (Finset.sum_le_sum fun X _ => ?_).trans (ENNReal.sum_le_tsum _)
  rw [ofReal_norm]
  exact le_iSup₂_of_le (t X.1) (ht X.1) le_rfl

end FurtherTheorems.SpectralFlow
