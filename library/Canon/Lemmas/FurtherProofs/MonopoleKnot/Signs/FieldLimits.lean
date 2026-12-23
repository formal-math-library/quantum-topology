/-
The linearised monopole equations at fields which tend to monopoles at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators

/-!
# Limits of the linearised monopole equations

A field on a four-manifold tends to monopoles on the slices at the ends.  Then the linearised
equations at the field, for any metric and perturbation of a family, tend to the linearised
equations at these monopoles.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic.fieldOperator_mem_operators`
-/

open scoped Manifold ContDiff ENNReal
open Set Filter Manifold MeasureTheory MonopoleFloer
open FurtherProofs.PropertyP (IsLayered approximable isLayered_fieldMulL mem_approximable_comp
  mem_approximable_of_isCompactOperator)

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

/-- Changes of the principal part with the limit zero, and changes by limits of operators of finite
rank, do not matter for the limits at the ends. -/
private theorem add_mem_endClass {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
    [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
    [Fintype κ] {l : Filter ι} {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
    {K : ∀ k, E₀ k →L[ℝ] F₀ k} {D D' X X' : E →L[ℝ] F} (h : D + X ∈ endClass l P D K)
    (hD : ∀ k, IsSplitting l (P k) (fun _ => D' - D) ((D' - D).prodMap 0))
    (hX : ∀ k, IsSplitting l (P k) (fun _ => X' - X) ((X' - X).prodMap 0))
    (hX' : X' - X ∈ approximable E F) : D' + X' ∈ endClass l P D' K := by
  refine ⟨h.1.mono fun a ha => ?_, fun k => ?_⟩
  · have h1 := add_mem (mem_approximable_comp hX' (core P a)) ha
    rw [add_sub_cancel_left, ← ContinuousLinearMap.add_comp, sub_add_cancel] at h1
    rwa [add_sub_cancel_left]
  · have h1 := ((h.2 k).add (hD k)).add (hX k)
    have h2 : (D + X).prodMap (K k) + (D' - D).prodMap 0 + (X' - X).prodMap 0 =
        (D' + X').prodMap (K k) := ContinuousLinearMap.ext fun v => Prod.ext
      (by
        change D v.1 + X v.1 + (D' v.1 - D v.1) + (X' v.1 - X v.1) = D' v.1 + X' v.1
        abel) ((add_zero _).trans (add_zero _))
    have h3 : D + X + (D' - D) + (X' - X) = D' + X' := by abel
    simp only [h2, h3] at h1
    exact h1

end InstantonKnot

namespace MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  {W : S.Ends N ε}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The principal part of the linearised equations on the ends. -/
private theorem isEndOperator_principal {τ : M → ℝ} {Φ : κ → S.End}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {R : ℝ} (hR : 0 < R) :
    IsEndOperator τ (fun k => (Φ k).toMetricEnd)
      (fun k => (Φ k).datum.isParallelSymbol_slicePairSymbol.operator) R slicePair slicePair
        (S.pairs.diracOperator pairSymbol 0) := by
  have h1 := isEndOperator_diracOperator (F := S.pairs) (F₁ := fun k => (Φ k).datum.pairs)
    (D := fun k => (Φ k).datum.isParallelSymbol_slicePairSymbol.operator) (R := R)
      (σ := slicePair) (γ := pairSymbol) (B := 0) h hR (fun k => (Φ k).isSliceBundle_pairs)
        fun p => by rw [pairSymbol_zero]
  refine h1 (fun _ _ _ => 0) (fun k v y => ?_) fun K u hK hu hs k hv => ?_
  · refine ((Φ k).datum.isParallelSymbol_slicePairSymbol.operator_apply v y).trans
      ((Finset.sum_congr rfl fun i _ => ?_).trans (add_zero _).symm)
    exact ((cylinderSymbol_slicePairSymbol i.succ _).trans
      (congrArg (slicePairSymbol i) (slicePair.apply_symm_apply _))).symm
  · filter_upwards [(Φ k).toMetricEnd.isIdentification.ae_comp
      (Lp.coeFn_zero PairSpace 2 T.volume)] with p h1 hp
    have hp' := ((Φ k).toMetricEnd.mem_source_map p).2 (hR.trans hp)
    rw [MetricFrame.End.pull_apply _ hp']
    exact (congrArg slicePair (h1 hp')).trans (map_zero slicePair)

variable [Fintype κ]

/-- Another metric and compact terms. -/
private theorem mem_operators_of_sub_mem {x : ∀ k, (N k).Label} (G : T.Metric)
    {X X₀ : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
    (h : S.metricOperator 1 + X₀ ∈ W.operators x 1)
    (hX : X - X₀ ∈ approximable S.pairs.jets (Lp PairSpace 2 T.volume)) :
    S.metricOperator G + X ∈ W.operators x G := by
  have hc (k : κ) := (W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.continuous
  have h1 (k : κ) {U : S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume}
      (hU : IsSmallFarOut (hc k).measurable U) :
      IsSplitting atTop (W.pieces k) (fun _ => U) (U.prodMap 0) :=
    W.isEndSystem.isSplitting_of_isSmallFarOut (fun c => isIdentification_pairs ((sliceSpinors
      (N k).isLocalFrameOn (N k).contMDiff_field (N k).field_ne_zero).toMetricBundle
      |>.isIdentification_translate c)) (isIdentification_pairs (W.isIdentification_plus k)) hU
  exact add_mem_endClass h (fun k => h1 k (S.pairs.isSmallFarOut_metricOperator_sub
    continuous_metricSymbol _ (hc k) 1 G)) (fun k => h1 k (isSmallFarOut_of_mem_approximable _ hX))
      hX

/-- Operators which are the linearised equations on the ends have these limits. -/
private theorem mem_operators_of_isEndOperator {B : ∀ k, (N k).Monopole} {R : ℝ} (hR : 0 < R)
    {b : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} (hb : IsLayered W.time b)
    (h : IsEndOperator W.time (fun k => (W.toEnd k).toMetricEnd)
      (fun k => (N k).hessian (B k).2.smooth) R slicePair slicePair
        (S.pairs.diracOperator pairSymbol b)) :
    S.metricOperator 1 + b ∘L S.pairs.jetValue ∈ W.operators (fun k => .inl (B k)) 1 := by
  have h1 : S.metricOperator 1 = S.pairs.diracOperator pairSymbol 0 :=
    MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one
  have h2 : S.pairs.diracOperator pairSymbol b = S.metricOperator 1 + b ∘L S.pairs.jetValue :=
    ContinuousLinearMap.ext fun J => (MetricBundle.diracOperator_eq_add J).trans
      (congrArg (fun L => L J + b (S.pairs.jetValue J)) h1.symm)
  rw [Ends.operators, ← h2, h1]
  exact W.isEndSystem.diracOperator_mem_endClass (F := fun k => (N k).pairs)
    (F' := fun k => (N k).spinc.pairs) (β := fun k => (N k).limitTerm (B k).2.smooth)
    (fun k c => isIdentification_pairs ((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate c))
    (fun k => isIdentification_pairs (W.isIdentification_plus k))
    (fun k => (N k).isParallel_slicePair) hR hb h
      (isEndOperator_principal (Φ := W.toEnd) W.isEndSystem hR)
        fun k => (N k).limitTerm_coe (B k).2.smooth

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}
  {B : ∀ k, (N k).Monopole} {v : M → PairSpace}

/-- The linearised equations for the first metric at some field with given limits. -/
private theorem exists_mem_operators (hP : P.IsAdapted W.toEnd) (l : Λ) (B : ∀ k, (N k).Monopole) :
    ∃ (u : M → PairSpace) (b : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume)
      (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume),
      IsAsymptotic W.toEnd u (fun k => (B k).1) ∧ P.IsTermDeriv l u b ∧
        S.metricOperator 1 + (fieldMulL T.volume _ hm + b) ∘L S.pairs.jetValue ∈
          W.operators (fun k => .inl (B k)) 1 := by
  have e : IsEndSystem W.time fun k => (W.toEnd k).toMetricEnd := W.isEndSystem
  have hx (k : κ) : IsSmoothField (B k).1 := (B k).2.smooth
  obtain ⟨u, R, hu, hux⟩ := exists_isSmooth_eq (Φ := W.toEnd) e hx
  have hux' (k : κ) : ∃ r, ∃ δ > 0, (W.toEnd k).IsAsymptotic u (B k).1 r δ :=
    ⟨R, 1, one_pos, End.isAsymptotic_of_eq (hux k) 1⟩
  obtain ⟨b, hb, hb'⟩ := P.exists_isTermDeriv e hP l hu hx hux'
  have hm := memLp_pairProduct (S := S) ⟨hu, exists_norm_le_of_isAsymptotic e hu hx hux'⟩
  obtain ⟨R', hR', h1⟩ := hb.isEndOperator e hP hu hx hux hm
  exact ⟨u, b, hm, ⟨hu, hux'⟩, hb,
    mem_operators_of_isEndOperator hR' ((isLayered_fieldMulL hm W.time).add hb') h1⟩

private theorem add_comp_apply {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (m : X →L[ℝ] Z) (p r b : Y →L[ℝ] Z) (j : X →L[ℝ] Y) (x : X) :
    (m + p ∘L j + r ∘L j) x + b (j x) = (m + (p + r + b) ∘L j) x := by
  change m x + p (j x) + r (j x) + b (j x) = m x + (p (j x) + r (j x) + b (j x))
  abel

/-- Compact operators as differences. -/
private theorem sub_mem_approximable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {j : X →L[ℝ] Y} {p q r b b₀ : Y →L[ℝ] Z} (h : IsCompactOperator ((p - q) ∘L j))
    (h' : IsCompactOperator ((b - b₀) ∘L j)) (h'' : IsCompactOperator (r ∘L j)) :
    (p + r + b) ∘L j - (q + b₀) ∘L j ∈ approximable X Z := by
  have h1 : (p + r + b) ∘L j - (q + b₀) ∘L j = (p - q) ∘L j + (b - b₀) ∘L j + r ∘L j := by
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp]
    abel
  rw [h1]
  exact mem_approximable_of_isCompactOperator ((h.add h').add h'')

/-- **The linearised equations** at a field which tends to monopoles have these limits. -/
theorem IsAsymptotic.fieldOperator_mem_operators [FiniteDimensional ℝ Λ]
    (h : IsAsymptotic W.toEnd v fun k => (B k).1) (hP : P.IsCylindrical W) {G : T.Metric}
    (hG : G.toStretch = P.metric l) :
    (P.problem fun _ _ => ()).fieldOperator (l, v) ∈ W.operators (fun k => .inl (B k)) G := by
  obtain ⟨G, hG', hG''⟩ := G
  obtain rfl : G = P.metric l := hG
  have e : IsEndSystem W.time fun k => (W.toEnd k).toMetricEnd := W.isEndSystem
  have hx (k : κ) : IsSmoothField (B k).1 := (B k).2.smooth
  have hA := hP.hasEnds.isAdapted
  obtain ⟨u, b₀, hm, hu, hb₀, h1⟩ := exists_mem_operators hA l B
  obtain ⟨b, hb, -⟩ := P.exists_isTermDeriv e hA l h.1 hx h.2
  have hv : S.theory.IsField v := ⟨h.1, exists_norm_le_of_isAsymptotic e h.1 hx h.2⟩
  obtain ⟨β, hβ, hβ0, hD⟩ := exists_isEquationDeriv_eq hv P.isCompact_core
    fun y => P.metric_eq_one l
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (C := fun _ _ => ())
    (S.theory.isCondition_of_contDiff contDiff_const) hv hb
  have h2 : (P.problem fun _ _ => ()).fieldOperator (l, v) = S.metricOperator ⟨_, hG', hG''⟩ +
      (fieldMulL T.volume _ (memLp_pairProduct hv) + fieldMulL T.volume β hβ + b) ∘L
        S.pairs.jetValue := by
    rw [hL.fieldOperator_eq hv]
    exact ContinuousLinearMap.ext fun J =>
      (Family.fst_linearization_apply hL hv hD hb J).trans (add_comp_apply _ _ _ _ _ J)
  rw [h2]
  exact mem_operators_of_sub_mem _ h1 (sub_mem_approximable
    (isCompactOperator_fieldMulL_pairProduct_sub e h.1 hu.1 hx h.2 hu.2 _ hm)
    (hb.isCompactOperator_sub e hA hA h.1 hu.1 hx h.2 hu.2 hb₀)
    (S.pairs.isCompactOperator_fieldMulL hβ P.isCompact_core hβ0))

end MonopoleKnot.SpincBundle

end FurtherProofs
