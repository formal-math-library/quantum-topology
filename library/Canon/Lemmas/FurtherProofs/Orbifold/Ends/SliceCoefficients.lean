/-
Series of perturbations over a slice with small coefficients.
-/
import Mathlib.Analysis.PSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceRescale
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceSeries

/-!
# Series of perturbations over a slice with small coefficients

A sequence of smooth perturbations over a slice has a series with given coefficients as soon as
these decrease faster than the constants of the perturbations grow.  For any sequence this holds for
all small enough coefficients, with one bound for all of these series.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_forall_tsum_of_mem`,
  `FurtherProofs.Orbifold.SliceTerm.exists_tsum_of_mem`: coefficients that decrease fast.
* `FurtherProofs.Orbifold.SliceTerm.exists_forall_tsum`: small coefficients.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (exists_forall_summable_mul)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable [I.Boundaryless] [CompactSpace N]

/-- Multiples with bounded coefficients form a series. -/
private theorem exists_tsum_rescale {Q : ℕ → SliceTerm F} (hQ : ∀ i, (Q i).IsSmoothTerm) {c : ℕ → ℝ}
    {t : ℕ → ℝ≥0} (ht : ∀ i, 0 < t i) (h1 : ∀ i, ‖c i‖₊ ≤ t i) (h2 : ∀ i, ‖c i‖₊ ≤ t i ^ 2)
    (h3 : ∀ i, ‖c i‖₊ ≤ t i ^ 3) {B : ℕ → ℝ≥0} {C M : ℕ → ℕ → ℝ≥0} (hB : ∀ i, (Q i).IsBound 0 (B i))
    (hC : ∀ m i, (Q i).IsBound m (C m i)) (hM : ∀ m, Summable (M m))
    (hle : ∀ m i, t i * B i + ‖c i‖₊ * C m i * (1 + (t i)⁻¹) ^ (m + 2) ≤ M m i) :
    ∃ W : SliceTerm F, W.IsSmoothTerm ∧ (∀ m, W.IsBound m (∑' i, M m i)) ∧
      (∀ K : Set N, (∀ i, DependsOn (Q i).majorant.toFun K) → DependsOn W.majorant.toFun K) ∧
      ∀ A, F.IsConnection A → HasSum (fun i => c i * (Q i).function A) (W.function A) ∧
        (∀ x, HasSum (fun i => c i • (Q i).toFun A x) (W.toFun A x)) ∧
        ∀ a, F.IsConnection a → ∀ x,
          HasSum (fun i => c i • (Q i).deriv A a x) (W.deriv A a x) := by
  choose W hW hb hK hf hF hd using fun i => exists_rescale (hQ i) (ht i) (h1 i) (h2 i) (h3 i)
  have hM' (m i : ℕ) : (W i).IsBound m (M m i) := (hb i m _ _ (hB i) (hC m i)).mono (hle m i)
  obtain ⟨V, hV, hVb, hVK, h⟩ := exists_tsum hW fun m => ⟨M m, hM m, hM' m⟩
  refine ⟨V, hV, fun m => hVb m _ (hM m) (hM' m), fun K h => hVK K fun i => hK i K (h i), ?_⟩
  simpa only [hf, hF, hd, Pi.smul_apply, smul_eq_mul] using h

/-- **Coefficients that decrease faster than the constants grow.**  The sequences in `D` measure
the growth of the constants.  The series have one bound for all coefficients in a set where the sums
have one. -/
theorem exists_forall_tsum_of_mem {Q : ℕ → SliceTerm F} (hQ : ∀ i, (Q i).IsSmoothTerm)
    {D : Subalgebra ℝ≥0 (ℕ → ℝ≥0)} (hD : (fun i : ℕ => (i : ℝ≥0)) ∈ D)
    (h : ∀ m, ∃ C ∈ D, ∀ i, (Q i).IsBound m (C i)) {𝓒 : Set (ℕ → ℝ)}
    (hc : ∀ d ∈ D, ∃ B : ℝ≥0, ∀ c ∈ 𝓒, ∀ s : Finset ℕ, ∑ i ∈ s, ‖c i‖₊ * d i ≤ B) :
    ∃ M : ℕ → ℝ≥0, ∀ c ∈ 𝓒, ∃ W : SliceTerm F, W.IsSmoothTerm ∧ (∀ m, W.IsBound m (M m)) ∧
      (∀ K : Set N, (∀ i, DependsOn (Q i).majorant.toFun K) → DependsOn W.majorant.toFun K) ∧
      ∀ A, F.IsConnection A → HasSum (fun i => c i * (Q i).function A) (W.function A) ∧
        (∀ x, HasSum (fun i => c i • (Q i).toFun A x) (W.toFun A x)) ∧
        ∀ a, F.IsConnection a → ∀ x, HasSum (fun i => c i • (Q i).deriv A a x) (W.deriv A a x) := by
  choose C hCD hC using h
  choose B hB using hc
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ≥0, u = (1 + fun i : ℕ => (i : ℝ≥0)) ^ 2 * (1 + C 0) := ⟨_, rfl⟩
  have huD : u ∈ D :=
    hu ▸ mul_mem (pow_mem (add_mem (one_mem D) hD) 2) (add_mem (one_mem D) (hCD 0))
  have hu1 (i : ℕ) : 1 ≤ u i := by
    rw [hu]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ le_self_add) le_self_add
  have hu0 (i : ℕ) : 0 < u i := one_pos.trans_le (hu1 i)
  have hs : Summable fun i : ℕ => ((1 + i : ℝ≥0) ^ 2)⁻¹ := NNReal.summable_coe.1 (by
    simpa [add_comm] using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two))
  have hdD (m : ℕ) : C m * (1 + u) ^ (m + 2) ∈ D :=
    mul_mem (hCD m) (pow_mem (add_mem (one_mem D) huD) _)
  obtain ⟨K, hKd⟩ : ∃ K, K = B _ (pow_mem huD 3) := ⟨_, rfl⟩
  refine ⟨fun m => (1 + K) * ∑' i : ℕ, ((1 + i : ℝ≥0) ^ 2)⁻¹ + B _ (hdD m), fun c hc => ?_⟩
  have hK (i : ℕ) : ‖c i‖₊ * (u ^ 3) i ≤ K := by
    simpa [hKd] using hB _ (pow_mem huD 3) c hc {i}
  have hK1 : 1 ≤ 1 + K := le_self_add
  have ht {n : ℕ} (h0 : n ≠ 0) (hn : n ≤ 3) (i : ℕ) : ‖c i‖₊ ≤ ((1 + K) * (u i)⁻¹) ^ n := by
    rw [mul_pow]
    refine ((le_div_iff₀ (pow_pos (hu0 i) 3)).2 (hK i)).trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul' (le_add_self.trans (le_self_pow₀ hK1 h0))
      (pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ (hu1 i)) hn)
  have hle (m i : ℕ) : (1 + K) * (u i)⁻¹ * C 0 i +
      ‖c i‖₊ * C m i * (1 + ((1 + K) * (u i)⁻¹)⁻¹) ^ (m + 2) ≤
      (1 + K) * ((1 + i : ℝ≥0) ^ 2)⁻¹ + ‖c i‖₊ * (C m * (1 + u) ^ (m + 2)) i := by
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [inv_mul_le_iff₀ (hu0 i), hu]
      change C 0 i ≤ (1 + i : ℝ≥0) ^ 2 * (1 + C 0 i) * ((1 + i : ℝ≥0) ^ 2)⁻¹
      rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
      exact le_add_self
    · rw [mul_assoc]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' (add_le_add le_rfl ?_) _))
      rw [mul_inv, inv_inv]
      exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ hK1)
  have hsum (m : ℕ) : Summable fun i => ‖c i‖₊ * (C m * (1 + u) ^ (m + 2)) i :=
    NNReal.summable_coe.1 (summable_of_sum_le (fun i => NNReal.coe_nonneg _)
      fun s => by exact_mod_cast hB _ (hdD m) c hc s)
  obtain ⟨W, hW, hb, h⟩ := exists_tsum_rescale hQ
    (fun i => mul_pos (one_pos.trans_le hK1) (inv_pos.2 (hu0 i)))
    (fun i => (ht one_ne_zero (by norm_num) i).trans_eq (pow_one _))
    (ht two_ne_zero (by norm_num)) (ht three_ne_zero le_rfl) (hC 0) hC
    (fun m => (hs.mul_left _).add (hsum m)) hle
  refine ⟨W, hW, fun m => (hb m).mono ?_, h⟩
  rw [(hs.mul_left _).tsum_add (hsum m), NNReal.tsum_mul_left]
  exact add_le_add le_rfl ((hsum m).tsum_le_of_sum_le (hB _ (hdD m) c hc))

/-- **Coefficients that decrease faster than the constants grow.** -/
theorem exists_tsum_of_mem {Q : ℕ → SliceTerm F} (hQ : ∀ i, (Q i).IsSmoothTerm)
    {D : Subalgebra ℝ≥0 (ℕ → ℝ≥0)} (hD : (fun i : ℕ => (i : ℝ≥0)) ∈ D)
    (h : ∀ m, ∃ C ∈ D, ∀ i, (Q i).IsBound m (C i)) {c : ℕ → ℝ}
    (hc : ∀ d ∈ D, Summable fun i => ‖c i‖₊ * d i) :
    ∃ W : SliceTerm F, W.IsSmoothTerm ∧
      (∀ K : Set N, (∀ i, DependsOn (Q i).majorant.toFun K) → DependsOn W.majorant.toFun K) ∧
      ∀ A, F.IsConnection A → HasSum (fun i => c i * (Q i).function A) (W.function A) ∧
        (∀ x, HasSum (fun i => c i • (Q i).toFun A x) (W.toFun A x)) ∧
        ∀ a, F.IsConnection a → ∀ x, HasSum (fun i => c i • (Q i).deriv A a x) (W.deriv A a x) := by
  obtain ⟨M, hM⟩ := exists_forall_tsum_of_mem hQ hD h (𝓒 := {c}) fun d hd =>
    ⟨∑' i, ‖c i‖₊ * d i, by
      rintro _ rfl s
      exact (hc d hd).sum_le_tsum s fun _ _ => zero_le⟩
  obtain ⟨W, hW, -, h⟩ := hM c rfl
  exact ⟨W, hW, h⟩

/-- **Small coefficients.**  For any sequence of smooth perturbations all series with small enough
coefficients are smooth perturbations with one bound.  The coefficients may be asked to be so small
that their products with given numbers are summable. -/
theorem exists_forall_tsum {Q : ℕ → SliceTerm F} (hQ : ∀ i, (Q i).IsSmoothTerm) (B : ℕ → ℝ≥0) :
    ∃ (w : ℕ → ℝ≥0) (M : ℕ → ℝ≥0), (∀ i, 0 < w i) ∧ (Summable fun i => w i * B i) ∧
      ∀ c : ℕ → ℝ, (∀ i, ‖c i‖₊ ≤ w i) → ∃ W : SliceTerm F, W.IsSmoothTerm ∧
        (∀ m, W.IsBound m (M m)) ∧
        (∀ K : Set N, (∀ i, DependsOn (Q i).majorant.toFun K) → DependsOn W.majorant.toFun K) ∧
        ∀ A, F.IsConnection A → HasSum (fun i => c i * (Q i).function A) (W.function A) ∧
          (∀ x, HasSum (fun i => c i • (Q i).toFun A x) (W.toFun A x)) ∧
          ∀ a, F.IsConnection a → ∀ x,
            HasSum (fun i => c i • (Q i).deriv A a x) (W.deriv A a x) := by
  choose C hC using fun i m => (hQ i).exists_isBound m
  -- the weights of the averages
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ≥0, ∀ i, τ i = (1 / 2) ^ i / (1 + C i 0) := ⟨_, fun _ => rfl⟩
  have hτ0 (i : ℕ) : 0 < τ i := by rw [hτ]; positivity
  have hτ1 (i : ℕ) : τ i ≤ 1 := by
    rw [hτ, div_le_one (by positivity)]
    exact (pow_le_one₀ zero_le (by norm_num)).trans le_self_add
  have hg : Summable fun i => τ i * C i 0 := by
    refine NNReal.summable_of_le (fun i => ?_)
      (NNReal.summable_geometric (r := 1 / 2) (by norm_num))
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul' le_rfl le_add_self
  obtain ⟨σ, hσ0, hσ1, hσ⟩ :=
    exists_forall_summable_mul fun i m => C i m * (1 + (τ i)⁻¹) ^ (m + 2) + B i
  have hw {n : ℕ} (hn : n ≤ 3) (i : ℕ) : τ i ^ 3 * σ i ≤ τ i ^ n :=
    (mul_le_of_le_one_right' (hσ1 i)).trans (pow_le_pow_of_le_one zero_le (hτ1 i) hn)
  have hw' (i : ℕ) : τ i ^ 3 * σ i ≤ σ i :=
    mul_le_of_le_one_left' (pow_le_one₀ zero_le (hτ1 i))
  refine ⟨fun i => τ i ^ 3 * σ i, fun m => ∑' i, (τ i * C i 0 +
    τ i ^ 3 * σ i * C i m * (1 + (τ i)⁻¹) ^ (m + 2)), fun i => mul_pos (pow_pos (hτ0 i) 3) (hσ0 i),
    NNReal.summable_of_le (fun i => mul_le_mul' (hw' i) le_add_self) (hσ 0), fun c hc => ?_⟩
  refine exists_tsum_rescale hQ hτ0 (fun i => ((hc i).trans (hw (by norm_num) i)).trans_eq
    (pow_one _)) (fun i => (hc i).trans (hw (by norm_num) i)) (fun i => (hc i).trans (hw le_rfl i))
    (fun i => hC i 0) (fun m i => hC i m) (fun m => hg.add (NNReal.summable_of_le (fun i => ?_)
      (hσ m))) fun m i => add_le_add le_rfl (mul_le_mul' (mul_le_mul' (hc i) le_rfl) le_rfl)
  rw [mul_assoc]
  exact mul_le_mul' (hw' i) le_self_add

end SliceTerm

end FurtherProofs.Orbifold
