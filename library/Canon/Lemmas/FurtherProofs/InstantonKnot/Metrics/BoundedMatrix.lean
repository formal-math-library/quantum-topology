/-
Families of Riemannian metrics as smooth maps to the space of bounded functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SmoothParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Mathlib.MeasureTheory.Function.Holder

/-!
# Families of metrics as smooth maps

Let a smooth family of Riemannian metrics be constant off a compact set.  Then the matrices of the
metrics are smooth maps of the parameter to the space of bounded functions.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_contDiff_apply`: the entries of
  the matrices.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  [MeasurableSpace M] {μ : Measure M}

omit [TopologicalSpace M] in
/-- Multiplication with a bounded function. -/
private theorem exists_mul {c : M → ℝ} (hc : StronglyMeasurable c) {C : ℝ} (hC : ∀ x, |c x| ≤ C) :
    ∃ L : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ, ∀ v, L v =ᵐ[μ] fun x => c x * v x := by
  have h := memLp_top_of_bound (μ := μ) hc.aestronglyMeasurable C (ae_of_all _ hC)
  refine ⟨(ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ ∞ ∞ (h.toLp c), fun v => ?_⟩
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ∞) (h.toLp c) v, h.coeFn_toLp]
    with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

variable [BorelSpace M] [T2Space M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {G : P → T.Stretch} {K : Set M}

/-- **The matrices of a smooth family of metrics** are smooth maps of the parameter to the space of
bounded functions. -/
theorem IsSmoothFamily.exists_contDiff_apply (hG : IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (i j : Fin n) : ∃ u : P → Lp ℝ ∞ μ, ContDiff ℝ ∞ u ∧
      ∀ s, u s =ᵐ[μ] fun x => (G s).toFun x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have h1 : ∃ S, K ⊆ S ∧ MeasurableSet S ∧ ∃ u : P → Lp ℝ ∞ μ, ContDiff ℝ ∞ u ∧ ∀ s, u s =ᵐ[μ]
      S.indicator fun x => (G s).toFun x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    refine hK.induction_on (p := fun K => ∃ S, K ⊆ S ∧ MeasurableSet S ∧ ∃ u : P → Lp ℝ ∞ μ,
      ContDiff ℝ ∞ u ∧ ∀ s, u s =ᵐ[μ] S.indicator fun x => (G s).toFun x i j -
        (1 : Matrix (Fin n) (Fin n) ℝ) i j) ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, MeasurableSet.empty, 0, contDiff_const, fun s => ?_⟩
      simp only [indicator_empty, Pi.zero_apply]
      exact Lp.coeFn_zero _ _ _
    · exact fun K K' hK ⟨S, h1, h2⟩ => ⟨S, hK.trans h1, h2⟩
    · rintro K K' ⟨S, hS, hSm, u, hu, hu'⟩ ⟨S', hS', hSm', v, hv, hv'⟩
      obtain ⟨L, hL⟩ := exists_mul (μ := μ) (c := (S' \ S).indicator 1)
        (stronglyMeasurable_one.indicator (hSm'.diff hSm)) (C := 1) fun x => by
          by_cases hx : x ∈ S' \ S <;> simp [hx]
      refine ⟨S ∪ S', union_subset_union hS hS', hSm.union hSm', fun s => u s + L (v s),
        hu.add (L.contDiff.comp hv), fun s => ?_⟩
      filter_upwards [Lp.coeFn_add (u s) (L (v s)), hu' s, hv' s, hL (v s)] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h4, h3]
      by_cases hx : x ∈ S
      · simp [hx]
      · by_cases hx' : x ∈ S' <;> simp [hx, hx']
    · intro x₀ _
      set k := T.index x₀
      obtain ⟨K', hKx, hKk, hK'⟩ :=
        local_compact_nhds ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀))
      refine ⟨K', mem_nhdsWithin_of_mem_nhds hKx, K', Subset.rfl, hK'.measurableSet, ?_⟩
      have h1 (a b : Fin n) := exists_contDiff_indicator (μ := μ) hK'
        (f := fun s x => (G s).turned k x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b) fun s x hx =>
          ((hG k a b).contMDiffAt ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds
            ⟨mem_univ s, hKk hx⟩)).sub contMDiffAt_const
      choose v hv hv' using h1
      have h2 (a b : Fin n) := exists_mul (μ := μ) (c := fun x => T.turn k x a i * T.turn k x b j)
        ((T.stronglyMeasurable_turn_apply k a i).mul (T.stronglyMeasurable_turn_apply k b j))
        (C := 1) fun x => by
          rw [abs_mul]
          exact mul_le_one₀ (T.abs_turn_apply_le k x a i) (abs_nonneg _)
            (T.abs_turn_apply_le k x b j)
      choose L hL using h2
      refine ⟨fun s => ∑ a, ∑ b, L a b (v a b s), ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
        (L a b).contDiff.comp (hv a b), fun s => ?_⟩
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun a => ∑ b, L a b (v a b s),
        eventually_all.2 fun a => Lp.coeFn_finsetSum Finset.univ fun b => L a b (v a b s),
        eventually_all.2 fun a => eventually_all.2 fun b => hL a b (v a b s),
        eventually_all.2 fun a => eventually_all.2 fun b => hv' a b s] with x h1 h2 h3 h4
      rw [h1, Finset.sum_apply]
      simp only [h2, Finset.sum_apply, h3, h4]
      by_cases hx : x ∈ K'
      · have h5 : ∑ a, ∑ b, T.turn k x a i * (1 : Matrix (Fin n) (Fin n) ℝ) a b * T.turn k x b j =
            (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
          refine .trans ?_ (congrFun (congrFun (T.transpose_mul_turn k x) i) j)
          simp [Matrix.mul_apply, Matrix.one_apply]
        simp only [indicator_of_mem hx]
        rw [(G s).toFun_eq_sum k, ← h5]
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · simp [hx]
  obtain ⟨S, hKS, -, u, hu, hu'⟩ := h1
  refine ⟨u, hu, fun s => (hu' s).trans (ae_of_all _ fun x => ?_)⟩
  by_cases hx : x ∈ S
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    show 0 = (G s).toFun x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [h s x fun h => hx (hKS h), sub_self]

/-- Products of two entries of the matrices. -/
theorem IsSmoothFamily.exists_contDiff_mul (hG : IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (G s).toFun x = 1) (i j k l : Fin n) : ∃ u : P → Lp ℝ ∞ μ,
      ContDiff ℝ ∞ u ∧ ∀ s, u s =ᵐ[μ] fun x => (G s).toFun x i k * (G s).toFun x j l -
        (1 : Matrix (Fin n) (Fin n) ℝ) i k * (1 : Matrix (Fin n) (Fin n) ℝ) j l := by
  obtain ⟨u, hu, hu'⟩ := hG.exists_contDiff_apply (μ := μ) hK h i k
  obtain ⟨v, hv, hv'⟩ := hG.exists_contDiff_apply (μ := μ) hK h j l
  set a := (1 : Matrix (Fin n) (Fin n) ℝ) i k
  set b := (1 : Matrix (Fin n) (Fin n) ℝ) j l
  let L := (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ ∞ ∞
  refine ⟨fun s => L (u s) (v s) + (a • v s + b • u s), ((L.contDiff.comp hu).clm_apply hv).add
    ((hv.const_smul a).add (hu.const_smul b)), fun s => ?_⟩
  filter_upwards [Lp.coeFn_add (L (u s) (v s)) (a • v s + b • u s),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ∞) (u s) (v s),
    Lp.coeFn_add (a • v s) (b • u s), Lp.coeFn_smul a (v s), Lp.coeFn_smul b (u s), hu' s, hv' s]
    with x h1 h2 h3 h4 h5 h6 h7
  have h8 : L (u s) (v s) x = u s x * v s x := h2
  rw [h1, Pi.add_apply, h8, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7]
  simp only [smul_eq_mul]
  ring

end FurtherProofs.InstantonKnot.MetricFrame
