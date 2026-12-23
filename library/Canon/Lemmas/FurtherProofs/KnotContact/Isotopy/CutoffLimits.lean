/-
Smooth limits and cutoffs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth limits and cutoffs

Maps that tend to zero with all derivatives still do so after multiplication by functions with
locally bounded derivatives.  A function of the length of the covectors that is constant for short
and for long covectors has such derivatives at all scales.

## Main definitions and results

* `KnotContact.lengthCutoff`: a smooth function of the length of covectors.
* `KnotContact.tendstoSmoothlyOn_smul`: products with functions with bounded derivatives.
* `KnotContact.exists_norm_iteratedFDeriv_lengthCutoff_smul_le`: bounds at all scales.
* `KnotContact.StructureTendsto.tendstoSmoothlyOn`: the two readings of smooth convergence.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (TendstoSmoothlyOn punctured isOpen_punctured)

/-- Structures that converge on compact sets converge locally uniformly. -/
theorem StructureTendsto.tendstoSmoothlyOn {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (h : StructureTendsto R J J₀) :
    TendstoSmoothlyOn univ punctured J J₀ := fun k => by
  rw [inter_univ]
  have h1 : TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (J n) punctured)
      (iteratedFDerivWithin ℝ k J₀ punctured) atTop punctured :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_punctured).2 fun C hC hC' =>
      h.tendsto k C hC' hC
  simp only [iteratedFDerivWithin_univ]
  refine (h1.congr fun n => iteratedFDerivWithin_of_isOpen k isOpen_punctured).congr_right
    (iteratedFDerivWithin_of_isOpen k isOpen_punctured)

/-- Products of maps that tend to zero with functions with locally bounded derivatives. -/
theorem tendstoSmoothlyOn_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {c : ℕ → E → ℝ} {W : ℕ → E → F}
    (hA : IsOpen A) (hc : ∀ n, ContDiffOn ℝ ∞ (c n) A) (hW : ∀ n, ContDiffOn ℝ ∞ (W n) A)
    (hb : ∀ k, ∀ x ∈ A, ∃ M, ∀ᶠ y in 𝓝 x, ∀ n, ‖iteratedFDeriv ℝ k (c n) y‖ ≤ M)
    (h : TendstoSmoothlyOn univ A W fun _ => 0) :
    TendstoSmoothlyOn univ A (fun n x => c n x • W n x) fun _ => 0 := by
  intro k
  have h0 : ∀ (i : ℕ), ∀ x ∈ A, Tendsto (fun q : ℕ × E => ‖iteratedFDeriv ℝ i (W q.1) q.2‖)
      (atTop ×ˢ 𝓝[A] x) (𝓝 0) := fun i x hx => by
    have h1 := h i
    rw [inter_univ, tendstoLocallyUniformlyOn_iff_forall_tendsto] at h1
    have h2 := tendsto_uniformity_iff_dist_tendsto_zero.1 (h1 x hx)
    simpa only [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply, dist_zero_left]
      using h2
  rw [inter_univ, tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  simp only [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply, dist_zero_left]
  choose M hM using fun i => hb i x hx
  have h1 : Tendsto (fun q : ℕ × E => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * M i * ‖iteratedFDeriv ℝ (k - i) (W q.1) q.2‖) (atTop ×ˢ 𝓝[A] x) (𝓝 0) := by
    have h2 := tendsto_finsetSum (Finset.range (k + 1)) fun i _ =>
      (h0 (k - i) x hx).const_mul ((k.choose i : ℝ) * M i)
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ y in 𝓝[A] x, ∀ i ∈ Finset.range (k + 1), ∀ n, ‖iteratedFDeriv ℝ i (c n) y‖ ≤ M i :=
    nhdsWithin_le_nhds ((Finset.eventually_all _).2 fun i _ => hM i)
  filter_upwards [tendsto_snd.eventually h2, tendsto_snd.eventually eventually_mem_nhdsWithin] with
    q hq hqA
  have h3 := norm_iteratedFDerivWithin_smul_le (hc q.1) (hW q.1) hA.uniqueDiffOn hqA (n := k)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hA hqA] at h3
  refine h3.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [iteratedFDerivWithin_of_isOpen i hA hqA, iteratedFDerivWithin_of_isOpen (k - i) hA hqA]
  gcongr
  exact hq i hi q.1

/-- A smooth function of covectors that is zero up to length `2` and one from length `3` on. -/
def lengthCutoff (p : Space) : ℝ :=
  Real.smoothTransition ((‖p‖ ^ 2 - 4) / 5)

theorem contDiff_lengthCutoff : ContDiff ℝ ∞ lengthCutoff :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 5)

theorem contDiff_lengthCutoff_smul (s : ℝ) : ContDiff ℝ ∞ fun x : Phase => lengthCutoff (s • x.2) :=
  contDiff_lengthCutoff.comp (contDiff_snd.const_smul s)

theorem lengthCutoff_of_le {p : Space} (hp : ‖p‖ ≤ 2) : lengthCutoff p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg p])

theorem lengthCutoff_of_ge {p : Space} (hp : 3 ≤ ‖p‖) : lengthCutoff p = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; nlinarith)

theorem lengthCutoff_mem (p : Space) : lengthCutoff p ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem exists_norm_iteratedFDeriv_lengthCutoff_le (k : ℕ) :
    ∃ M, ∀ p : Space, ‖iteratedFDeriv ℝ k lengthCutoff p‖ * ‖p‖ ^ k ≤ M := by
  have hc : Continuous fun p => ‖iteratedFDeriv ℝ k lengthCutoff p‖ * ‖p‖ ^ k :=
    (contDiff_lengthCutoff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.mul
      (continuous_norm.pow k)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : Space) 3).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 1, fun p => ?_⟩
  by_cases hp : ‖p‖ ≤ 3
  · exact (le_abs_self _).trans ((hM p (by simpa using hp)).trans (le_max_left _ _))
  · have h1 : lengthCutoff =ᶠ[𝓝 p] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.1 hp))] with q hq
      exact lengthCutoff_of_ge hq.le
    refine le_trans ?_ (le_max_right _ _)
    rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [iteratedFDeriv_const_of_ne hk]

/-- The derivatives are bounded at all scales. -/
theorem exists_norm_iteratedFDeriv_lengthCutoff_smul_le (k : ℕ) {x : Phase} (hx : x ∈ punctured) :
    ∃ M, ∀ᶠ y in 𝓝 x, ∀ s : ℝ, 0 < s →
      ‖iteratedFDeriv ℝ k (fun y : Phase => lengthCutoff (s • y.2)) y‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_lengthCutoff_le k
  have h0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ _).trans (hM 0)
  refine ⟨M / (‖x.2‖ / 2) ^ k, ?_⟩
  have h1 : ∀ᶠ y : Phase in 𝓝 x, ‖x.2‖ / 2 < ‖y.2‖ :=
    continuous_snd.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self h0))
  filter_upwards [h1] with y hy s hs
  have h2 := (s • ContinuousLinearMap.snd ℝ Space Space).iteratedFDeriv_comp_right
    contDiff_lengthCutoff y (i := k) (by exact_mod_cast le_top)
  have h3 : ‖s • ContinuousLinearMap.snd ℝ Space Space‖ ≤ s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (ContinuousLinearMap.norm_snd_le ℝ Space Space)
  have h4 : ‖iteratedFDeriv ℝ k (fun y : Phase => lengthCutoff (s • y.2)) y‖ ≤
      ‖iteratedFDeriv ℝ k lengthCutoff (s • y.2)‖ * s ^ k := by
    refine (congrArg norm h2).trans_le
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    rfl
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ ‖iteratedFDeriv ℝ k lengthCutoff (s • y.2)‖ * s ^ k * ‖y.2‖ ^ k := by gcongr
    _ = ‖iteratedFDeriv ℝ k lengthCutoff (s • y.2)‖ * ‖s • y.2‖ ^ k := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, mul_assoc]
    _ ≤ M := hM _

end KnotContact
