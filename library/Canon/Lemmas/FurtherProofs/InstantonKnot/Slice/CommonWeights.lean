/-
Convex combinations of tails for countably many bounded sequences at once.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TailAverages
import Mathlib.Analysis.InnerProductSpace.l2Space
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Common weights

For countably many bounded sequences in Hilbert spaces there are convex combinations of the tails,
with the same weights for all of them, which converge.

## Main results

* `FurtherProofs.InstantonKnot.exists_isTailWeight_tendsto_forall`: the weights.
* `FurtherProofs.InstantonKnot.exists_tailSum_convergesInMean_forall`: the same for functions.
-/

open Filter Topology MeasureTheory Manifold FurtherProofs.PropertyP
open scoped ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Common weights** for countably many bounded sequences. -/
theorem exists_isTailWeight_tendsto_forall {H : ℕ → Type*} [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℝ (H j)] [∀ j, CompleteSpace (H j)] {b : ∀ j, ℕ → H j} {R : ℕ → ℝ}
    (hb : ∀ j k, ‖b j k‖ ≤ R j) :
    ∃ (w : ℕ → ℕ →₀ ℝ) (p : ∀ j, H j), (∀ n, IsTailWeight n (w n)) ∧
      ∀ j, Tendsto (fun n => (w n).sum fun k a => a • b j k) atTop (𝓝 (p j)) := by
  -- scale the sequences so that they have a bounded sum of squares
  set c : ℕ → ℝ := fun j => (1 / 2) ^ j / (|R j| + 1)
  have hc : ∀ j, 0 < c j := fun j => by positivity
  have hcb : ∀ j k, ‖c j • b j k‖ ≤ (1 / 2) ^ j := fun j k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc j), div_mul_eq_mul_div]
    refine (div_le_iff₀ (by positivity)).2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (hb j k).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hsum : ∀ (k : ℕ) (s : Finset ℕ),
      ∑ j ∈ s, ‖c j • b j k‖ ^ (2 : ℝ≥0∞).toReal ≤ 2 ^ (2 : ℝ≥0∞).toReal := fun k s => by
    have h1 : ∑ j ∈ s, ‖c j • b j k‖ ^ (2 : ℝ≥0∞).toReal ≤ ∑ j ∈ s, (1 / 2 : ℝ) ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hcb j k) 2).trans ?_
      exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) two_ne_zero
    have h2 : ∑ j ∈ s, (1 / 2 : ℝ) ^ j ≤ 2 :=
      (summable_geometric_two.sum_le_tsum s fun j _ => by positivity).trans_eq tsum_geometric_two
    refine (h1.trans h2).trans ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    norm_num
  let y : ℕ → lp H 2 := fun k => ⟨fun j => c j • b j k, memℓp_gen' (hsum k)⟩
  obtain ⟨w, p, hw, hp⟩ := exists_isTailWeight_tendsto (b := y) (R := 2) fun k =>
    lp.norm_le_of_forall_sum_le (by simp) zero_le_two (hsum k)
  refine ⟨w, fun j => (c j)⁻¹ • p j, hw, fun j => ?_⟩
  have h1 := (((lp.evalCLM ℝ H 2 j).continuous.tendsto p).comp hp).const_smul (c j)⁻¹
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show (c j)⁻¹ • w n k • c j • b j k = _
  rw [smul_comm, inv_smul_smul₀ (hc j).ne']

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- **Common weights** for sequences of functions which are bounded in square mean. -/
theorem exists_tailSum_convergesInMean_forall {ν : ℕ → Measure X} {b : ℕ → X → F}
    (hb : ∀ j k, MemLp (b k) 2 (ν j)) {R : ℕ → ℝ≥0} (hR : ∀ j k, eLpNorm (b k) 2 (ν j) ≤ R j) :
    ∃ (w : ℕ → ℕ →₀ ℝ) (p : ℕ → X → F), (∀ n, IsTailWeight n (w n)) ∧
      ∀ j, ConvergesInMean 2 (ν j) (fun n x => (w n).sum fun k a => a • b k x) (p j) := by
  obtain ⟨w, p, hw, hp⟩ := exists_isTailWeight_tendsto_forall
    (b := fun j k => (hb j k).toLp (b k)) (R := fun j => R j) fun j k => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_coe_of_le_coe (hR j k)
  refine ⟨w, fun j => p j, hw, fun j => ⟨fun n => memLp_finsetSum _ fun k _ =>
    (hb j k).const_smul _, Lp.memLp (p j), ?_⟩⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (hp j)).congr fun n => eLpNorm_congr_ae ?_
  have h1 : ∀ᵐ x ∂ν j, ∀ k, ((hb j k).toLp (b k)) x = b k x :=
    ae_all_iff.2 fun k => (hb j k).coeFn_toLp
  have h2 : ∀ᵐ x ∂ν j, ∀ k, (w n k • (hb j k).toLp (b k)) x = w n k • ((hb j k).toLp (b k)) x :=
    ae_all_iff.2 fun k => Lp.coeFn_smul _ _
  filter_upwards [h1, h2, Lp.coeFn_finsetSum (w n).support fun k => w n k • (hb j k).toLp (b k)]
    with x hx1 hx2 hx3
  rw [Pi.sub_apply, Pi.sub_apply]
  refine congrArg (· - p j x) (hx3.trans ?_)
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => (hx2 k).trans (congrArg _ (hx1 k))

end FurtherProofs.InstantonKnot
