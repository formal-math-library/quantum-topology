/-
The linearised Seiberg-Witten equations at pairs with non-degenerate limits have a dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FiniteParameters
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.ForMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Linearisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FixedParameters

/-!
# Dimensions

At a pair on a four-manifold with cylindrical ends which tends exponentially to non-degenerate
monopoles, the linearised problem of every family of metrics and perturbations is Fredholm.  Its
index depends only on the limits and on the numbers of parameters and conditions.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_hasDimension`: there is a dimension.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.hasDimension_of_isAsymptotic`: it depends only on
  the limits.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory MonopoleFloer Module
open FurtherProofs.PropertyP (IsLayered)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u u' : M → PairSpace}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] {P : S.Family Λ} {P' : S.Family Λ'} {l : Λ} {l' : Λ'}
  {B B' : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
  {Ψ Ψ' : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [NormedAddCommGroup Ψ']
  [NormedSpace ℝ Ψ'] {C : Λ → (M → PairSpace) → Ψ} {C' : Λ' → (M → PairSpace) → Ψ'}
  {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}
  {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- The linearised equations at two fields with the same limits have the same index. -/
private theorem Family.IsTermDeriv.isFredholm_index_eq (hP : P.IsAdapted Φ) (hP' : P'.IsAdapted Φ)
    (hu : S.pairs.IsSmooth u) (hu' : S.pairs.IsSmooth u') (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (hux' : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x k) r δ)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B')
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T.volume)
    (hF : (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm) :
    (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm') +
      B' ∘L S.pairs.jetValue).IsFredholm ∧
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm') +
        B' ∘L S.pairs.jetValue).toLinearMap.index =
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).toLinearMap.index := by
  have h1 := FloerAnalysis.isFredholm_add_compact
    (K := (fieldMulL T.volume _ hm' - fieldMulL T.volume _ hm) ∘L S.pairs.jetValue +
      (B' - B) ∘L S.pairs.jetValue) hF
    ((isCompactOperator_fieldMulL_pairProduct_sub h hu' hu hx hux' hux hm' hm).add
      (hB'.isCompactOperator_sub h hP' hP hu' hu hx hux' hux hB))
  have h2 : S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B) +
      ((fieldMulL T.volume _ hm' - fieldMulL T.volume _ hm) ∘L S.pairs.jetValue +
        (B' - B) ∘L S.pairs.jetValue) =
      S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm') + B' ∘L S.pairs.jetValue := by
    simp only [MetricBundle.diracOperator, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.sub_comp]
    abel
  rwa [h2] at h1

/-- The linearised problem has the index of the linearised equation at any field with the same
limits, up to the numbers of parameters and conditions. -/
theorem Family.IsLinearization.isFredholm_index_eq [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Ψ'] (hP : P.IsAdapted Φ) (hP' : P'.IsAdapted Φ)
    (hP₀' : ∀ y, ((P'.metric l').toFun y).PosDef)
    (hu : S.pairs.IsSmooth u) (hu' : S.pairs.IsSmooth u') (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (hux' : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x k) r δ)
    (hB : P.IsTermDeriv l u B)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (hF : (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm)
    {L : Λ' × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ'}
    (hL : (P'.problem C').IsLinearization (l', u') L) :
    L.IsFredholm ∧ L.toLinearMap.index = (S.pairs.diracOperator pairSymbol
      (fieldMulL T.volume _ hm + B)).toLinearMap.index + finrank ℝ Λ' - finrank ℝ Ψ' := by
  have hb := exists_norm_le_of_isAsymptotic h hu' hx hux'
  obtain ⟨B', hB₁, hB₁'⟩ := P'.exists_isTermDeriv h hP' l' hu' hx hux'
  obtain ⟨_, _, -, hD⟩ := exists_isEquationDeriv_eq ⟨hu', hb⟩ P'.isCompact_core
    fun _ => P'.metric_eq_one l'
  have hm' := memLp_pairProduct (S := S) ⟨hu', hb⟩
  obtain ⟨h1, h2⟩ := hB.isFredholm_index_eq h hP hP' hu hu' hx hux hux' hB₁ hm hm' hF
  obtain ⟨h3, h4⟩ := hD.isFredholm_index_eq ⟨hu', hb⟩ P'.isCompact_core
    (fun _ => P'.metric_eq_one l') hP₀' hm'
    (S.pairs.isLowerTerm_comp_jetValue h.contMDiff h.isCompact_le hB₁') h1
  obtain ⟨h5, h6⟩ := isFredholm_of_fst_comp_inr (L := L) h3 fun J =>
    (Family.fst_linearization_apply hL ⟨hu', hb⟩ hD hB₁ J).trans
      (add_apply _ (B' ∘L S.pairs.jetValue) J).symm
  exact ⟨h5, h6.trans (congrArg (· + (finrank ℝ Λ' : ℤ) - finrank ℝ Ψ') (h4.trans h2))⟩

variable (hx : ∀ k, IsMonopole (Φ k).datum.isLocalFrameOn (Φ k).datum.field
    (Φ k).datum.perturbation (x k))
  (hN : ∀ k, IsNondegenerate (Φ k).datum.isLocalFrameOn (Φ k).datum.field
    (Φ k).datum.perturbation (blowUp (Φ k).datum.frame (x k)))
include hx hN

/-- There are fields with given limits at which the linearised equation is Fredholm. -/
private theorem Family.exists_isFredholm (hP : P.IsAdapted Φ) (l : Λ) :
    ∃ (u : M → PairSpace) (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume)
      (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume),
      S.pairs.IsSmooth u ∧ (∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ) ∧
        P.IsTermDeriv l u B ∧
          (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm := by
  have hxs (k : κ) : IsSmoothField (x k) := (hx k).smooth
  obtain ⟨u, R, hu, hux⟩ := exists_isSmooth_eq h hxs
  have hux' (k : κ) : ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ :=
    ⟨R, 1, one_pos, End.isAsymptotic_of_eq (hux k) 1⟩
  obtain ⟨B, hB, hB'⟩ := P.exists_isTermDeriv h hP l hu hxs hux'
  have hm := memLp_pairProduct (S := S) ⟨hu, exists_norm_le_of_isAsymptotic h hu hxs hux'⟩
  exact ⟨u, B, hm, hu, hux', hB, hB.isFredholm h hx hN hP hu hux hB' hm⟩

/-- **The linearised problem is Fredholm** at fields with non-degenerate limits. -/
theorem Family.exists_hasDimension [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
    (hP : P.IsAdapted Φ) (hP' : ∀ y, ((P.metric l).toFun y).PosDef)
    (hC : S.theory.IsCondition C) (hu : S.pairs.IsSmooth u)
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ) :
    ∃ d, (P.problem C).HasDimension (l, u) d := by
  have hxs (k : κ) : IsSmoothField (x k) := (hx k).smooth
  obtain ⟨u₀, B₀, hm, hu₀, hux₀, hB₀, hF⟩ := Family.exists_isFredholm h hx hN hP l
  obtain ⟨B, hB, -⟩ := P.exists_isTermDeriv h hP l hu hxs hux
  obtain ⟨L, hL⟩ := P.exists_isLinearization hC
    ⟨hu, exists_norm_le_of_isAsymptotic h hu hxs hux⟩ hB
  obtain ⟨h1, h2⟩ := Family.IsLinearization.isFredholm_index_eq h hP hP hP' hu₀ hu hxs hux₀ hux
    hB₀ hm hF hL
  exact ⟨_, L, hL, h1, h2⟩

/-- **The dimension** depends only on the limits and on the numbers of parameters and conditions. -/
theorem Family.hasDimension_of_isAsymptotic [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
    [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Ψ']
    (hP : P.IsAdapted Φ) (hP₀ : ∀ y, ((P.metric l).toFun y).PosDef)
    (hP' : P'.IsAdapted Φ) (hP₀' : ∀ y, ((P'.metric l').toFun y).PosDef)
    (hu : S.pairs.IsSmooth u) (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (hC' : S.theory.IsCondition C') (hu' : S.pairs.IsSmooth u')
    (hux' : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x k) r δ) {d : ℤ}
    (hd : (P.problem C).HasDimension (l, u) (d + finrank ℝ Λ - finrank ℝ Ψ)) :
    (P'.problem C').HasDimension (l', u') (d + finrank ℝ Λ' - finrank ℝ Ψ') := by
  have hxs (k : κ) : IsSmoothField (x k) := (hx k).smooth
  obtain ⟨u₀, B₀, hm, hu₀, hux₀, hB₀, hF⟩ := Family.exists_isFredholm h hx hN hP l
  obtain ⟨B, hB, -⟩ := P'.exists_isTermDeriv h hP' l' hu' hxs hux'
  obtain ⟨L', hL'⟩ := P'.exists_isLinearization hC'
    ⟨hu', exists_norm_le_of_isAsymptotic h hu' hxs hux'⟩ hB
  obtain ⟨L, hL, -, hd⟩ := hd
  obtain ⟨-, h1⟩ := Family.IsLinearization.isFredholm_index_eq h hP hP hP₀ hu₀ hu hxs hux₀ hux
    hB₀ hm hF hL
  obtain ⟨h2, h3⟩ := Family.IsLinearization.isFredholm_index_eq h hP hP' hP₀' hu₀ hu' hxs hux₀
    hux' hB₀ hm hF hL'
  refine ⟨L', hL', h2, h3.trans ?_⟩
  have h4 := h1.symm.trans hd
  omega

end FurtherProofs.MonopoleKnot.SpincBundle
