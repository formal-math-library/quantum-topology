/-
Cutting off commutes with differential operators up to compact operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.CompactBound

/-!
# Cutting off up to compact operators

A cut-off which lives on two manifolds commutes with the covariant derivative up to its
differential.  If the support of the latter is compact, the error is a compact operator.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.isCompactOperator_jetGradient_sub`: the
  covariant derivative.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.isCompactOperator_comp_cutJets_sub`:
  operators of first order with a constant symbol.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (isCompactOperator_of_norm_le)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [T2Space N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {σ : (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
  {D b : F.jets →L[ℝ] Lp W 2 T.volume} {D' b' : F'.jets →L[ℝ] Lp W 2 T'.volume} {K : Set M}

/-- **The covariant derivative commutes with cutting off** up to a compact operator. -/
theorem isCompactOperator_jetGradient_sub (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : IsCompact K)
    (hχ : ∀ y ∉ K, ∀ i, frameDeriv T.frame i χ' y = 0) :
    IsCompactOperator (F'.jetGradient ∘L h.cutJets hF - h.cutLp _ ∘L F.jetGradient) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hc : HasCompactSupport θ := HasCompactSupport.intro hL hθ0
  have hθ := MetricBundle.isBoundedCutoff_of_hasCompactSupport T θ.contMDiff hc
  have := FiniteDimensional.complete ℝ V
  refine isCompactOperator_of_norm_le (F.isCompactOperator_jetValue_jetSmul hθ hc) (C := δ)
    fun J => ?_
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := δ)
    (g := h.toIsIdentification.carryLp V (F.jetValue (F.jetSmul hθ J))) ?_).trans
      (mul_le_mul_of_nonneg_left (h.toIsIdentification.norm_carryLp_le _) h.nonneg)
  filter_upwards [Lp.coeFn_sub (F'.jetGradient (h.cutJets hF J)) (h.cutLp _ (F.jetGradient J)),
    h.coeFn_jetGradient_cutJets hF J, h.coeFn_cutLp (F.jetGradient J),
    h.toIsIdentification.coeFn_carryLp (F.jetValue (F.jetSmul hθ J)),
    h.toIsIdentification.ae_comp (MetricBundle.coeFn_jetValue_jetSmul hθ J)] with x hx h1 h2 h3 h4
  refine (congrArg norm (hx.trans ((congrArg₂ _ h1 h2).trans
    (add_sub_cancel_left _ _)))).trans_le ?_
  rw [h3]
  by_cases hxj : x ∈ j.source
  · rw [indicator_of_mem hxj, Function.comp_apply, h4 hxj]
    by_cases hxK : j x ∈ K
    · rw [(hθ1.filter_mono (nhds_le_nhdsSet hxK)).self_of_nhds, one_smul]
      exact h.norm_tensorDeriv_le x _
    · have h5 : T'.tensorDeriv V χ x (F.jetValue J (j x)) = 0 := by
        ext i
        rw [tensorDeriv_apply, h.frameDeriv_eq hxj, hχ _ hxK, zero_smul]
        rfl
      rw [h5, norm_zero]
      exact mul_nonneg h.nonneg (norm_nonneg _)
  · rw [h.tensorDeriv_eq_zero hxj, indicator_of_notMem hxj, norm_zero, mul_zero]
    exact norm_zero.le

/-- **Operators with one symbol commute with cutting off** up to compact operators. -/
theorem isCompactOperator_comp_cutJets_sub (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hK : IsCompact K)
    (hχ : ∀ y ∉ K, ∀ i, frameDeriv T.frame i χ' y = 0)
    (hD : D = σ.compLpL 2 T.volume ∘L F.jetGradient + b)
    (hD' : D' = σ.compLpL 2 T'.volume ∘L F'.jetGradient + b')
    (hb : IsCompactOperator (b' ∘L h.cutJets hF - h.cutLp W ∘L b)) :
    IsCompactOperator (D' ∘L h.cutJets hF - h.cutLp W ∘L D) := by
  have h1 := ((h.isCompactOperator_jetGradient_sub hF hK hχ).clm_comp
    (σ.compLpL 2 T'.volume)).add hb
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp h1
  show σ.compLpL 2 T'.volume (F'.jetGradient (h.cutJets hF J) - h.cutLp _ (F.jetGradient J)) +
    (b' (h.cutJets hF J) - h.cutLp W (b J)) = D' (h.cutJets hF J) - h.cutLp W (D J)
  rw [hD, hD', map_sub, ← h.cutLp_compLpL]
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add]
  abel

end FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff
