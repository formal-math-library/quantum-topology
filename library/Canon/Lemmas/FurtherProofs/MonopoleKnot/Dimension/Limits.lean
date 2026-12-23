/-
The dimension of monopoles changes with their limits by spectral flows.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Dimension

/-!
# The dimension and the limits

The dimension at a field with non-degenerate limits on the ends of a four-manifold depends only on
the limits.  If they change, it changes by the sum of the spectral flows on the slices.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.hasDimension_add_flow`: the dimension.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory MonopoleFloer Module
open FurtherProofs.PropertyP (IsLayered)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The change of the dimension with the limit at an end, by the sign of the end. -/
theorem End.sign_mul_flow (e : S.End) {x y : MonopoleFloer.Field e.datum.Slice}
    (hx : IsSmoothField x) (hy : IsSmoothField y) :
    e.sign * e.datum.flow x y = (e.flow x y : ℝ) := by
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h
  · rw [h, one_mul, End.flow, if_pos (h ▸ one_pos)]
  · have h1 := SliceDatum.flow_add hx hy hx
    rw [SliceDatum.flow_self hx] at h1
    rw [h, End.flow, if_neg (by rw [h]; norm_num), eq_neg_of_add_eq_zero_right h1]
    push_cast
    ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {Λ Λ' Ψ Ψ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [NormedAddCommGroup Ψ']
  [NormedSpace ℝ Ψ'] {P : S.Family Λ} {P' : S.Family Λ'} {l : Λ} {l' : Λ'}
  {C : Λ → (M → PairSpace) → Ψ} {C' : Λ' → (M → PairSpace) → Ψ'} {κ : Type*} [Fintype κ]
  {Φ : κ → S.End} {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
  {u u' v v' : M → PairSpace} {x x' : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice}
include h

/-- The indices at two fields which are constant far out differ by the flows on the slices. -/
private theorem Family.index_sub_index (hP : P.IsAdapted Φ)
    (hx : ∀ k, (Φ k).datum.IsNondegenerate (x k)) (hx' : ∀ k, (Φ k).datum.IsNondegenerate (x' k))
    {R R' : ℝ} (hu : S.pairs.IsSmooth u) (hu' : S.pairs.IsSmooth u')
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    (hux' : ∀ k t, R' < (Φ k).sign * t → (Φ k).time u' t = 0 ∧ (Φ k).slice u' t = x' k)
    {B B' : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} (hB : P.IsTermDeriv l u B)
    (hB' : P.IsTermDeriv l u' B') (hτ : IsLayered τ B) (hτ' : IsLayered τ B')
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T.volume) :
    (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm' + B')).toLinearMap.index -
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).toLinearMap.index =
        ∑ k, (Φ k).flow (x k) (x' k) := by
  obtain ⟨r, hr, h1⟩ := hB.isEndOperator h hP hu (fun k => (hx k).1.smooth) hux hm
  obtain ⟨r', hr', h1'⟩ := hB'.isEndOperator h hP hu' (fun k => (hx' k).1.smooth) hux' hm'
  choose K hK using fun k => SliceDatum.exists_isExtension_hessian (hx k).1.smooth
  choose K' hK' using fun k => SliceDatum.exists_isExtension_hessian (hx' k).1.smooth
  choose c hc hD using fun k => SliceDatum.exists_isSliceOperator_hessian (hx k).1 (hx k).2
  choose c' hc' hD' using fun k => SliceDatum.exists_isSliceOperator_hessian (hx' k).1 (hx' k).2
  obtain ⟨b, ⟨hb, hb'⟩, hb0⟩ := (((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hc k)).and
    (Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hc' k))).and self_mem_nhdsWithin).exists
  have h2 := S.isParallelSymbol_pairSymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_pairSymbol h (fun k => (Φ k).isSliceBundle_pairs)
    (fun k => (Φ k).isSliceBundle_targets) (fun p => congrArg slicePair (pairSymbol_zero p))
    (fun k => (Φ k).datum.isParallelSymbol_slicePairSymbol)
    (fun i p => (slicePairSymbol_slicePair i p).symm)
    ((PropertyP.isLayered_fieldMulL hm τ).add hτ) ((PropertyP.isLayered_fieldMulL hm' τ).add hτ')
    (R := max r r')
    (fun J v hJ hv hs k hv' => (h1 J v hJ hv (fun y hy => (le_max_left r r').trans_lt (hs hy)) k
      hv').mono fun p hp hr => hp ((le_max_left _ _).trans_lt hr))
    (fun J v hJ hv hs k hv' => (h1' J v hJ hv (fun y hy => (le_max_right r r').trans_lt (hs hy)) k
      hv').mono fun p hp hr => hp ((le_max_right _ _).trans_lt hr))
    (lt_max_of_lt_left hr) (fun k => (hD k).mono (le_of_lt hb0) (hb k).2.le)
    (fun k => (hD' k).mono (le_of_lt hb0) (hb' k).2.le) hb0 hK hK'
  refine Int.cast_injective (α := ℝ) (h2.trans ((Finset.sum_congr rfl fun k _ => ?_).trans
    (Int.cast_sum _ _).symm))
  exact (congrArg (fun n : ℤ => (Φ k).sign * (n : ℝ)) (SliceDatum.boundedFlow_eq_flow
    (hx k).1.smooth (hx' k).1.smooth (hK k) (hK' k))).trans
      ((Φ k).sign_mul_flow (hx k).1.smooth (hx' k).1.smooth)

/-- **The dimension and the limits.**  If the limits change, the dimension changes by the sum of the
flows on the slices. -/
theorem Family.hasDimension_add_flow [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Ψ] [FiniteDimensional ℝ Ψ'] (hP : P.IsAdapted Φ)
    (hl : ∀ y, ((P.metric l).toFun y).PosDef) (hP' : P'.IsAdapted Φ)
    (hl' : ∀ y, ((P'.metric l').toFun y).PosDef) (hC' : S.theory.IsCondition C')
    (hx : ∀ k, (Φ k).datum.IsNondegenerate (x k)) (hx' : ∀ k, (Φ k).datum.IsNondegenerate (x' k))
    (hv : IsAsymptotic Φ v x) (hv' : IsAsymptotic Φ v' x') {d : ℤ}
    (hd : (P.problem C).HasDimension (l, v) (d + finrank ℝ Λ - finrank ℝ Ψ)) :
    (P'.problem C').HasDimension (l', v')
      (d + ∑ k, (Φ k).flow (x k) (x' k) + finrank ℝ Λ' - finrank ℝ Ψ') := by
  have hxs (k) := (hx k).1.smooth
  have hxs' (k) := (hx' k).1.smooth
  obtain ⟨u, R, hu, hux⟩ := S.exists_isSmooth_eq h hxs
  obtain ⟨u', R', hu', hux'⟩ := S.exists_isSmooth_eq h hxs'
  have hua (k) : ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ :=
    ⟨R, 1, one_pos, End.isAsymptotic_of_eq (hux k) 1⟩
  have hua' (k) : ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x' k) r δ :=
    ⟨R', 1, one_pos, End.isAsymptotic_of_eq (hux' k) 1⟩
  obtain ⟨L, hL, -, hd⟩ : (P'.problem C').HasDimension (l', u) (d + finrank ℝ Λ' - finrank ℝ Ψ') :=
    hasDimension_of_isAsymptotic h (fun k => (hx k).1) (fun k => (hx k).2) hP hl hP' hl' hv.1 hv.2
      hC' hu hua hd
  refine hasDimension_of_isAsymptotic (C := C') h (fun k => (hx' k).1) (fun k => (hx' k).2) hP' hl'
    hP' hl' hu' hua' hC' hv'.1 hv'.2 ?_
  have hu₀ : S.theory.IsField u := ⟨hu, S.exists_norm_le_of_isAsymptotic h hu hxs hua⟩
  have hu₀' : S.theory.IsField u' := ⟨hu', S.exists_norm_le_of_isAsymptotic h hu' hxs' hua'⟩
  obtain ⟨B, hB, hτ⟩ := Family.exists_isTermDeriv h hP' l' hu hxs hua
  obtain ⟨B', hB', hτ'⟩ := Family.exists_isTermDeriv h hP' l' hu' hxs' hua'
  have hm := memLp_pairProduct hu₀
  have hm' := memLp_pairProduct hu₀'
  obtain ⟨L', hL'⟩ := Family.exists_isLinearization hC' hu₀' hB'
  obtain ⟨-, h1⟩ := Family.IsLinearization.isFredholm_index_eq h hP' hP' hl' hu hu hxs hua hua hB hm
    (hB.isFredholm h (fun k => (hx k).1) (fun k => (hx k).2) hP' hu hux hτ hm) hL
  obtain ⟨h2, h3⟩ := Family.IsLinearization.isFredholm_index_eq h hP' hP' hl' hu' hu' hxs' hua' hua'
    hB' hm' (hB'.isFredholm h (fun k => (hx' k).1) (fun k => (hx' k).2) hP' hu' hux' hτ' hm') hL'
  refine ⟨L', hL', h2, h3.trans ?_⟩
  have h4 := Family.index_sub_index h hP' hx hx' hu hu' hux hux' hB hB' hτ hτ' hm hm'
  have h5 := h1.symm.trans hd
  clear * - h4 h5
  omega

end FurtherProofs.MonopoleKnot.SpincBundle
