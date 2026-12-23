/-
Cut-offs on two manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Cut-offs on two manifolds

Open sets of two manifolds are identified.  A smooth function on one of the manifolds with compact
support in the open set is a cut-off on both.  Other functions are, too, if the image of their
support is closed.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.exists_isSharedCutoff_of_isClosed`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.exists_isSharedCutoff`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {χ : N → ℝ} {δ : ℝ}

/-- A smooth function whose support has a closed image, extended by zero. -/
private theorem exists_extension (h : T'.IsIdentification T j) (hχ : ContMDiff I' 𝓘(ℝ) ∞ χ)
    (hs : tsupport χ ⊆ j.source) (hK : IsClosed (j '' tsupport χ)) :
    ∃ χ' : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ' ∧ tsupport χ' ⊆ j '' tsupport χ ∧
      (∀ x ∈ j.source, χ' (j x) = χ x) ∧ ∀ y ∉ j.target, χ' y = 0 := by
  have hKt : j '' tsupport χ ⊆ j.target := image_subset_iff.2 fun x hx => j.map_source (hs hx)
  have h0 (y : M) (hy : y ∉ j '' tsupport χ) : j.target.indicator (χ ∘ j.symm) y = 0 :=
    indicator_apply_eq_zero.2 fun hy' =>
      image_eq_zero_of_notMem_tsupport (f := χ) fun h => hy ⟨_, h, j.right_inv hy'⟩
  refine ⟨j.target.indicator (χ ∘ j.symm), fun y => ?_,
    closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK, fun x hx =>
      (indicator_of_mem (j.map_source hx) _).trans (congrArg χ (j.left_inv hx)),
    fun y hy => indicator_of_notMem hy _⟩
  by_cases hy : y ∈ j.target
  · refine (hχ.contMDiffAt.comp y (h.contMDiffOn_symm.contMDiffAt
      (j.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy (hKt h)] with z hz using h0 z hz

/-- **A smooth function whose support has a closed image** under an identification is a cut-off on
both manifolds. -/
theorem MetricFrame.IsIdentification.exists_isSharedCutoff_of_isClosed (h : T'.IsIdentification T j)
    (hχ : ContMDiff I' 𝓘(ℝ) ∞ χ) (hs : tsupport χ ⊆ j.source) (hK : IsClosed (j '' tsupport χ))
    (h1 : ∀ x, |χ x| ≤ 1) (hδ : 0 ≤ δ) (h2 : ∀ x, ∑ i, frameDeriv T'.frame i χ x ^ 2 ≤ δ ^ 2) :
    ∃ χ', T'.IsSharedCutoff T j δ χ χ' := by
  obtain ⟨χ', hχ', hsupp, h3, h0⟩ := exists_extension h hχ hs hK
  have hKt : tsupport χ' ⊆ j.target :=
    hsupp.trans (image_subset_iff.2 fun x hx => j.map_source (hs hx))
  have h4 {y : M} (hy : y ∈ j.target) : ∃ x ∈ j.source, j x = y :=
    ⟨_, j.map_target hy, j.right_inv hy⟩
  refine ⟨χ', h, hχ, hχ', hs, hKt, h3, fun y => ?_, hδ, fun y => ?_⟩ <;> by_cases hy : y ∈ j.target
  · obtain ⟨x, hx, rfl⟩ := h4 hy
    exact (congrArg abs (h3 x hx)).trans_le (h1 x)
  · exact (congrArg abs (h0 y hy)).trans_le (abs_zero.trans_le zero_le_one)
  · obtain ⟨x, hx, rfl⟩ := h4 hy
    have h5 : χ =ᶠ[𝓝 x] χ' ∘ j := by
      filter_upwards [j.open_source.mem_nhds hx] with z hz using (h3 z hz).symm
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_) (h2 x)
    rw [← h.frameDeriv_comp hx i (hχ'.mdifferentiableAt (by simp))]
    exact (congrArg (fun L : TangentSpace I' x →L[ℝ] ℝ => L (T'.frame i x))
      (h5.mfderiv_eq (I := I') (I' := 𝓘(ℝ)))).symm
  · have h5 (i : Fin n) : frameDeriv T.frame i χ' y = 0 :=
      frameDeriv_eq_zero_of_notMem_tsupport T.frame i fun h => hy (hKt h)
    simpa [h5] using sq_nonneg δ

/-- **A smooth function with compact support** in the source of an identification is a cut-off on
both manifolds. -/
theorem MetricFrame.IsIdentification.exists_isSharedCutoff [FiniteDimensional ℝ E] [T2Space M]
    (h : T'.IsIdentification T j) (hχ : ContMDiff I' 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ j.source) (h1 : ∀ x, |χ x| ≤ 1) :
    ∃ δ χ', T'.IsSharedCutoff T j δ χ χ' := by
  have hK : IsCompact (j '' tsupport χ) :=
    hc.isCompact.image_of_continuousOn (j.continuousOn.mono hs)
  obtain ⟨χ', hχ', hsupp, h3, h0⟩ := exists_extension h hχ hs hK.isClosed
  obtain ⟨C, hC⟩ := (MetricBundle.isBoundedCutoff_of_hasCompactSupport T hχ'
    (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)).exists_bound
  refine ⟨√n * |C|, χ', h, hχ, hχ', hs, hsupp.trans (image_subset_iff.2 fun x hx =>
    j.map_source (hs hx)), h3, fun y => ?_, by positivity, fun y => ?_⟩
  · by_cases hy : y ∈ j.target
    · exact (congrArg abs ((congrArg χ' (j.right_inv hy)).symm.trans
        (h3 _ (j.map_target hy)))).trans_le (h1 _)
    · exact (congrArg abs (h0 y hy)).trans_le (abs_zero.trans_le zero_le_one)
  · rw [mul_pow, Real.sq_sqrt n.cast_nonneg, sq_abs]
    refine (Finset.sum_le_card_nsmul _ _ (C ^ 2) fun i _ => ?_).trans_eq (by simp)
    exact sq_le_sq.2 (((hC y).2 i).trans (le_abs_self C))

end FurtherProofs.InstantonKnot
