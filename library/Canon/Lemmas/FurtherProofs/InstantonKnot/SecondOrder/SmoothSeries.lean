/-
Smooth series with summable coefficients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothExtension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Smooth series

Let the derivatives of the maps `f i` along lines be bounded on bounded sets, uniformly in `i`.
Then the series with the terms `f i` and with summable coefficients is a smooth function of the
coefficients and of the point together.

## Main results

* `FurtherProofs.InstantonKnot.exists_contDiff_hasSum`: the series.
* `FurtherProofs.InstantonKnot.exists_contDiff_hasSum_smul`: small factors make up for bounds
  which depend on `i`.
-/

open Set Filter
open scoped ContDiff NNReal Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Finite sequences as summable ones. -/
private def toSummable : (ℕ →₀ ℝ) →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 1 :=
  Finsupp.linearCombination ℝ fun i => lp.single (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ)

private theorem toSummable_single (i : ℕ) (c : ℝ) :
    toSummable (Finsupp.single i c) = lp.single (E := fun _ : ℕ => ℝ) 1 i c := by
  rw [toSummable, Finsupp.linearCombination_single, ← lp.single_smul, smul_eq_mul, mul_one]

private theorem toSummable_apply (u : ℕ →₀ ℝ) (i : ℕ) : toSummable u i = u i := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, lp.coeFn_add, Pi.add_apply, hu, hv, Finsupp.add_apply]
  | single j c =>
    rw [toSummable_single, lp.single_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]

private theorem denseRange_toSummable : DenseRange toSummable := fun w =>
  mem_closure_of_tendsto (lp.hasSum_single ENNReal.one_ne_top w) (.of_forall fun s =>
    ⟨∑ i ∈ s, Finsupp.single i (w i), by simp only [map_sum, toSummable_single]⟩)

private theorem sum_abs_le (u : ℕ →₀ ℝ) (s : Finset ℕ) : ∑ i ∈ s, |u i| ≤ ‖toSummable u‖ := by
  have h := lp.sum_rpow_le_norm_rpow (by norm_num) (toSummable u) s
  simpa [toSummable_apply] using h

private theorem norm_iteratedDeriv_affine_le (c d : ℝ) (m : ℕ) :
    ‖iteratedDeriv m (fun s : ℝ => c + s * d) 0‖ ≤ |c| + |d| := by
  cases m with
  | zero => simp
  | succ m =>
    have h : deriv (fun s : ℝ => c + s * d) = fun _ => d := funext fun s => by simp
    rw [iteratedDeriv_succ', h, iteratedDeriv_const]
    split_ifs
    · simp
    · simpa using by positivity

variable {U X Z : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {e : U →ₗ[ℝ] X} {f : ℕ → U → Z}

/-- **Smooth series with summable coefficients.** -/
theorem exists_contDiff_hasSum [CompleteSpace Z] (he : DenseRange e)
    (hf : ∀ (i n : ℕ) (a : U) (b : Fin n → U),
      ContDiff ℝ ∞ fun s : Fin n → ℝ => f i (a + ∑ k, s k • b k))
    (h0 : ∃ C, ∀ i, ‖f i 0‖ ≤ C)
    (hb : ∀ (m : ℕ) (R : ℝ), ∃ C, ∀ i a b, ‖e a‖ ≤ R → ‖e b‖ ≤ R →
      ‖iteratedDeriv (m + 1) (fun s : ℝ => f i (a + s • b)) 0‖ ≤ C) :
    ∃ g : lp (fun _ : ℕ => ℝ) 1 × X → Z, ContDiff ℝ ∞ g ∧
      ∀ w a, HasSum (fun i => w i • f i a) (g (w, e a)) := by
  have hl (i : ℕ) (a b : U) : ContDiff ℝ ∞ fun s : ℝ => f i (a + s • b) := by
    have h1 : ContDiff ℝ ∞ fun (s : ℝ) (_ : Fin 1) => s := contDiff_pi.2 fun _ => contDiff_id
    simpa [Function.comp_def] using (hf i 1 a fun _ => b).comp h1
  have hb' (R : ℝ) (m : ℕ) : ∃ C, ∀ i a b, ‖e a‖ ≤ R → ‖e b‖ ≤ R →
      ‖iteratedDeriv m (fun s : ℝ => f i (a + s • b)) 0‖ ≤ C := by
    cases m with
    | zero =>
      obtain ⟨C₀, h0⟩ := h0
      obtain ⟨C, hC⟩ := hb 0 R
      refine ⟨C₀ + C, fun i a b ha _ => ?_⟩
      rw [iteratedDeriv_zero, zero_smul, add_zero]
      exact (norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add (h0 i) (norm_sub_le_of_lines (hl i) (hC i) ha))
    | succ m => exact hb m R
  let F (z : (ℕ →₀ ℝ) × U) : Z := z.1.sum fun i c => c • f i z.2
  have hF (z : (ℕ →₀ ℝ) × U) {S : Finset ℕ} (hS : z.1.support ⊆ S) :
      F z = ∑ i ∈ S, z.1 i • f i z.2 :=
    Finsupp.sum_of_support_subset _ hS _ fun i _ => zero_smul _ _
  have hFs (n : ℕ) (a : (ℕ →₀ ℝ) × U) (b : Fin n → (ℕ →₀ ℝ) × U) :
      ContDiff ℝ ∞ fun s : Fin n → ℝ => F (a + ∑ k, s k • b k) := by
    classical
    set S := a.1.support ∪ Finset.univ.biUnion fun k => (b k).1.support
    have h1 (s : Fin n → ℝ) : F (a + ∑ k, s k • b k) = ∑ i ∈ S,
        (a.1 i + ∑ k, s k * (b k).1 i) • f i (a.2 + ∑ k, s k • (b k).2) := by
      rw [hF _ (S := S)]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · intro i hi
        by_contra h
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
          not_exists, Finsupp.notMem_support_iff] at h
        simp [Prod.fst_sum, h.1, h.2] at hi
    simp only [h1]
    exact .sum fun i _ => ContDiff.fun_smul (by fun_prop) (hf i n a.2 fun k => (b k).2)
  have hFb (m : ℕ) (R : ℝ) : ∃ C, ∀ a b, ‖toSummable.prodMap e a‖ ≤ R →
      ‖toSummable.prodMap e b‖ ≤ R →
        ‖iteratedDeriv (m + 1) (fun s : ℝ => F (a + s • b)) 0‖ ≤ C := by
    choose C hC using hb' R
    refine ⟨∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) * (2 * R) * |C (m + 1 - j)|,
      fun a b ha hb => ?_⟩
    set S := a.1.support ∪ b.1.support
    have h1 (s : ℝ) : F (a + s • b) =
        ∑ i ∈ S, (a.1 i + s * b.1 i) • f i (a.2 + s • b.2) := by
      rw [hF _ (S := S)]
      · simp
      · intro i hi
        by_contra h
        simp only [S, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at h
        simp [h.1, h.2] at hi
    have ha' : ‖toSummable a.1‖ ≤ R := (norm_fst_le _).trans ha
    have hb' : ‖toSummable b.1‖ ≤ R := (norm_fst_le _).trans hb
    have hs (i : ℕ) : ContDiff ℝ ∞ fun s : ℝ => (a.1 i + s * b.1 i) • f i (a.2 + s • b.2) :=
      ContDiff.fun_smul (by fun_prop) (hl i a.2 b.2)
    have h2 (i : ℕ) : ‖iteratedDeriv (m + 1) (fun s : ℝ => (a.1 i + s * b.1 i) •
        f i (a.2 + s • b.2)) 0‖ ≤ ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℝ) *
          (|a.1 i| + |b.1 i|) * |C (m + 1 - j)| := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine (norm_iteratedFDeriv_smul_le (N := ∞) (by fun_prop) (hl i a.2 b.2) 0
        (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      gcongr
      · exact norm_iteratedDeriv_affine_le _ _ j
      · exact (hC _ i a.2 b.2 ((norm_snd_le _).trans ha) ((norm_snd_le _).trans hb)).trans
          (le_abs_self _)
    simp only [h1]
    rw [iteratedDeriv_fun_sum fun i _ => ((hs i).of_le (by exact_mod_cast le_top)).contDiffAt]
    refine (norm_sum_le_of_le _ fun i _ => h2 i).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, two_mul]
    gcongr
    · exact (sum_abs_le a.1 S).trans ha'
    · exact (sum_abs_le b.1 S).trans hb'
  obtain ⟨g, hg, hgF⟩ := exists_contDiff_extension_of_denseRange (e := toSummable.prodMap e)
    (denseRange_toSummable.prodMap he) hFs hFb
  refine ⟨g, hg, fun w a => ?_⟩
  have h1 : Tendsto (fun S : Finset ℕ => g (∑ i ∈ S, lp.single 1 i (w i), e a)) atTop
      (𝓝 (g (w, e a))) := ((hg.continuous.tendsto (w, e a)).comp
    ((lp.hasSum_single ENNReal.one_ne_top w).prodMk_nhds tendsto_const_nhds))
  refine h1.congr fun S => ?_
  have h2 : toSummable (∑ i ∈ S, Finsupp.single i (w i)) = ∑ i ∈ S, lp.single 1 i (w i) := by
    simp only [map_sum, toSummable_single]
  have h3 := hgF (∑ i ∈ S, Finsupp.single i (w i), a)
  rw [LinearMap.prodMap_apply, h2, hF _ (S := S)] at h3
  · refine h3.trans (Finset.sum_congr rfl fun i hi => ?_)
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hi]
  · intro i hi
    by_contra h
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, h] at hi

/-- **Smooth series with small factors.**  The factors `s i` make up for the bounds of the terms. -/
theorem exists_contDiff_hasSum_smul [CompleteSpace Z] (he : DenseRange e) {c : ℕ → Z}
    (hf : ∀ (i n : ℕ) (a : U) (b : Fin n → U),
      ContDiff ℝ ∞ fun s : Fin n → ℝ => f i (a + ∑ k, s k • b k))
    (h0 : ∀ i, f i 0 = 0) {K₀ : ℕ → ℝ≥0} {K : ℕ → ℕ → ℝ≥0 → ℝ≥0} (hc : ∀ i, ‖c i‖ ≤ K₀ i)
    (hb : ∀ (i m : ℕ) (R : ℝ≥0) (a b : U), ‖e a‖ ≤ R → ‖e b‖ ≤ R →
      ‖iteratedDeriv (m + 1) (fun s : ℝ => f i (a + s • b)) 0‖ ≤ K i m R) {s : ℕ → ℝ≥0}
    (hs0 : ∃ C, ∀ i, s i * K₀ i ≤ C) (hs : ∀ (m : ℕ) (R : ℝ≥0), ∃ C, ∀ i, s i * K i m R ≤ C) :
    ∃ g : lp (fun _ : ℕ => ℝ) 1 × X → Z, ContDiff ℝ ∞ g ∧
      ∀ w a, HasSum (fun i => w i • (s i : ℝ) • (c i + f i a)) (g (w, e a)) := by
  refine exists_contDiff_hasSum he (fun i n a b => (contDiff_const.add (hf i n a b)).const_smul _)
    ?_ fun m R => ?_
  · obtain ⟨C, hC⟩ := hs0
    refine ⟨C, fun i => ?_⟩
    rw [h0, add_zero, norm_smul, NNReal.norm_eq]
    exact (mul_le_mul_of_nonneg_left (hc i) (s i).2).trans (NNReal.coe_le_coe.2 (hC i))
  · obtain ⟨C, hC⟩ := hs m R.toNNReal
    refine ⟨C, fun i a b ha hb' => ?_⟩
    rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_const_add m.succ_pos, norm_smul,
      NNReal.norm_eq]
    exact (mul_le_mul_of_nonneg_left (hb i m _ a b (ha.trans (Real.le_coe_toNNReal R))
      (hb'.trans (Real.le_coe_toNNReal R))) (s i).2).trans (NNReal.coe_le_coe.2 (hC i))

end FurtherProofs.InstantonKnot
