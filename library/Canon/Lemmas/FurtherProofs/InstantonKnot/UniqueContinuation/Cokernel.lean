/-
Unique continuation for the cokernels of operators of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Global
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Leaves
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core

/-!
# Unique continuation for cokernels

On a complete manifold consider an operator of Dirac type whose part of order zero is the sum of a
smooth field and of an operator which need not be local.  The square integrable sections orthogonal
to its range solve the adjoint equation.  On a connected manifold with ends and necks they are zero
if they vanish on an open set, if the second operator sees the slices of the ends and necks.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSliced F Ω t N S`: operators along the slices.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothAt_adjoint`: the adjoint of a smooth field.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isSolutionAlong`: the adjoint equation.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSliced.ae_eq_zero`: unique continuation from an
  open set.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion coeFn_lpSmul inner_lpSmul lpSmul
  norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The operator `S` on square integrable sections vanishes on those with support in the open set
`Ω`, and it commutes with functions of the time on the sets `N k`. -/
structure MetricBundle.IsSliced (F : MetricBundle T V) (Ω : Set M) (t : κ → M → ℝ) (N : κ → Set M)
    (S : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) : Prop where
  eq_zero_of_tsupport {K : F.jets} {u : M → V} : F.IsJet K.1 u → HasCompactSupport u →
    tsupport u ⊆ Ω → S (F.jetValue K) = 0
  lpSmul_comm (k : κ) {χ : ℝ → ℝ}
    (hχ : IsBoundedCutoff T.frame ((N k).indicator fun x => χ (t k x))) (f : Lp V 2 T.volume) :
    S (lpSmul V hχ f) = lpSmul W hχ (S f)

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {Y : M → V →L[ℝ] W}
  {S : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M}
  {J : κ → Set ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The adjoint field in the gauges. -/
private theorem MetricBundle.contMDiffOn_turn_adjoint [T2Space M]
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) (k : T.Index) (q : W) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => F.turn k x (ContinuousLinearMap.adjoint (Y x)
      ((F'.turn k x).symm q))) (T.source k) := by
  set b := stdOrthonormalBasis ℝ V
  have h1 (i : Fin (Module.finrank ℝ V)) := (innerSL ℝ q).contMDiff.comp_contMDiffOn
    (contMDiffOn_turn_comp (Y := fun x => (Y x : V →ₗ[ℝ] W)) hY k (b i))
  refine (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
    (h1 i).smul (contMDiffOn_const (c := b i))).congr fun x _ => ?_
  rw [← b.sum_repr (F.turn k x _)]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
  rw [b.repr_apply_apply, ← (F.turn k x).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, ← (F'.turn k x).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, real_inner_comm]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The adjoint of a smooth field** of linear maps takes smooth sections to smooth sections. -/
theorem MetricBundle.isSmoothAt_adjoint [T2Space M]
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {u : M → W} {x : M}
    (hu : F'.IsSmoothAt u x) :
    F.IsSmoothAt (fun y => ContinuousLinearMap.adjoint (Y y) (u y)) x := by
  set k := T.index x
  have hx := T.mem_source_index x
  have h1 : ContMDiffAt I 𝓘(ℝ, W →L[ℝ] V) ∞ (fun y => (F.turn k y : V →L[ℝ] V) ∘L
      ContinuousLinearMap.adjoint (Y y) ∘L ((F'.turn k y).symm : W →L[ℝ] W)) x :=
    contMDiffAt_clm_of_apply fun q =>
      (contMDiffOn_turn_adjoint hY k q).contMDiffAt ((T.isOpen_source k).mem_nhds hx)
  refine (isSmoothAt_iff hx).2 ((h1.clm_apply ((isSmoothAt_iff hx).1 hu)).congr_of_eventuallyEq
    (.of_forall fun y => ?_))
  exact congrArg (fun p => F.turn k y (ContinuousLinearMap.adjoint (Y y) p))
    ((F'.turn k y).symm_apply_apply (u y)).symm

/-- Multiplication by a field commutes with functions. -/
theorem MetricFrame.fieldMulL_lpSmul {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ)
    (hY : MemLp Y ∞ T.volume) (f : Lp V 2 T.volume) :
    fieldMulL T.volume Y hY (lpSmul V hθ f) = lpSmul W hθ (fieldMulL T.volume Y hY f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hY (lpSmul V hθ f), coeFn_lpSmul hθ f, coeFn_fieldMulL hY f,
    coeFn_lpSmul hθ (fieldMulL T.volume Y hY f)] with x h1 h2 h3 h4
  rw [h1, h2, h4, h3, map_smul]

section Orthogonal

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
  {R : ℝ} (hR : F'.IsCurvatureBound R) (hY : MemLp Y ∞ T.volume) {p : Lp W 2 T.volume}
  (hp : ∀ K, ⟪p, F.diracOperator γ (fieldMulL T.volume Y hY + S) K⟫ = 0)
include h hγ hτ hR hp

/-- The sections orthogonal to the range are of class `L²_1` and solve the adjoint equation.  Its
term `S` vanishes where it vanishes in the equation, and it commutes with the same functions. -/
private theorem IsParallelSymbol.exists_jet_of_inner_eq_zero : ∃ K : F'.jets, F'.jetValue K = p ∧
    (∀ U, IsOpen U → (∀ (K : F.jets) (u : M → V), F.IsJet K.1 u → HasCompactSupport u →
        tsupport u ⊆ U → S (F.jetValue K) = 0) → ∀ᵐ x ∂T.volume, x ∈ U →
      ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i) +
        ContinuousLinearMap.adjoint (Y x) (F'.jetValue K x) = 0) ∧
    ∃ C : ℝ, ∀ θ (hθ : IsBoundedCutoff T.frame θ), (∀ f, S (lpSmul V hθ f) = lpSmul W hθ (S f)) →
      ∫ x, ‖θ x • ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i)‖ ^ 2 ∂T.volume ≤
        C * ∫ x, ‖θ x • F'.jetValue K x‖ ^ 2 ∂T.volume := by
  obtain ⟨K, rfl, hK⟩ := h.exists_jet_of_weakSolution hγ hτ hR (q := 0)
    fun K => (hp K).trans (inner_zero_left _).symm
  set B := ContinuousLinearMap.adjoint (fieldMulL T.volume Y hY + S)
  have h1 : ∀ᵐ x ∂T.volume, ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i) =
      -B (F'.jetValue K) x := by
    have h1 : F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 K =
        -B (F'.jetValue K) := by
      rw [MetricBundle.formalAdjoint, MetricBundle.diracOperator_eq_add] at hK
      exact eq_neg_of_add_eq_zero_left hK
    have h2 := MetricBundle.coeFn_diracOperator_zero
      (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) K
    rw [h1] at h2
    filter_upwards [h2, Lp.coeFn_neg (B (F'.jetValue K))] with x h3 h4
    rw [← h3, h4, Pi.neg_apply]
  refine ⟨K, rfl, fun U hU hS => ?_, ‖B‖ ^ 2, fun θ hθ hS => ?_⟩
  · have h2 : ∀ᵐ x ∂T.volume, x ∈ U → ContinuousLinearMap.adjoint S (F'.jetValue K) x = 0 := by
      refine MetricBundle.ae_eq_zero_of_integral_inner (F := F) hU (((Lp.memLp
        (ContinuousLinearMap.adjoint S _)).locallyIntegrable one_le_two).locallyIntegrableOn _)
          fun b hb hbc hbU => ?_
      obtain ⟨K', hK'⟩ := hb.exists_isJet hbc
      have h3 : ⟪ContinuousLinearMap.adjoint S (F'.jetValue K), F.jetValue K'⟫ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left, hS K' b hK' hbc hbU, inner_zero_right]
      rw [← h3, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hK'.fst_ae_eq] with x hx
      exact congrArg _ hx.symm
    have h3 : B (F'.jetValue K) = fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY)
        (F'.jetValue K) + ContinuousLinearMap.adjoint S (F'.jetValue K) := by
      rw [← PropertyP.adjoint_fieldMulL, ← _root_.add_apply, ← map_add]
    filter_upwards [h1, h2,
      Lp.coeFn_add (fieldMulL T.volume _ (PropertyP.memLp_top_adjoint hY) (F'.jetValue K))
        (ContinuousLinearMap.adjoint S (F'.jetValue K)),
      coeFn_fieldMulL (PropertyP.memLp_top_adjoint hY) (F'.jetValue K)] with x h4 h5 h6 h7 hx
    rw [h4, h3, h6, Pi.add_apply, h5 hx, h7, add_zero, neg_add_cancel]
  · have h2 : B (lpSmul W hθ (F'.jetValue K)) = lpSmul V hθ (B (F'.jetValue K)) :=
      ext_inner_right ℝ fun g => by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_lpSmul, inner_lpSmul,
          ContinuousLinearMap.adjoint_inner_left, _root_.add_apply, _root_.add_apply,
          T.fieldMulL_lpSmul, hS, map_add]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (lpSmul W hθ (F'.jetValue K))) 2
    rw [h2, mul_pow, norm_sq_eq_integral (coeFn_lpSmul hθ _),
      norm_sq_eq_integral (coeFn_lpSmul hθ _)] at h3
    refine (integral_congr_ae ?_).trans_le h3
    filter_upwards [h1] with x h4
    rw [h4, smul_neg, norm_neg]

/-- **The sections orthogonal to the range** solve the adjoint equation, whose terms see the same
sets. -/
theorem IsParallelSymbol.exists_isSolutionAlong
    (hY' : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {Z : M → Set M}
    (hS : ∀ U, IsOpen U → (∀ x, Disjoint (Z x) U) → ∀ (K : F.jets) (u : M → V), F.IsJet K.1 u →
      HasCompactSupport u → tsupport u ⊆ U → S (F.jetValue K) = 0)
    (hS' : ∀ θ (hθ : IsBoundedCutoff T.frame θ), (∀ x, ∀ y ∈ Z x, θ y = θ x) →
      ∀ f, S (lpSmul V hθ f) = lpSmul W hθ (S f)) :
    ∃ g, F'.IsSolutionAlong F (fun i => -ContinuousLinearMap.adjoint (γ i)) Z p g := by
  obtain ⟨K, rfl, h1, C, h2⟩ := h.exists_jet_of_inner_eq_zero hγ hτ hR hY hp
  exact ⟨_, MetricBundle.isLocalJet_jet K, ⟨_, MetricBundle.contMDiffOn_turn_adjoint hY',
    fun U hU hZ => h1 U hU (hS U hU hZ)⟩, C, fun θ hθ hZ => h2 θ hθ (hS' θ hθ hZ)⟩

end Orthogonal

namespace MetricBundle.IsSliced

variable (hS : F.IsSliced Ω t N S)
include hS

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

variable (hP : T.IsProductSystem Ω t N J) (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
  {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {R : ℝ} (hR : F'.IsCurvatureBound R)
  (hY : MemLp Y ∞ T.volume) {p : Lp W 2 T.volume}
  (hp : ∀ K, ⟪p, F.diracOperator γ (fieldMulL T.volume Y hY + S) K⟫ = 0)
include hP h hγ hτ hR hp

/-- The sections orthogonal to the range are solutions of the adjoint equation. -/
private theorem exists_jet : ∃ K : F'.jets, F'.jetValue K = p ∧
    (∀ᵐ x ∂T.volume, x ∈ Ω →
      ∑ i, (-ContinuousLinearMap.adjoint (γ i)) (F'.jetGradient K x i) +
        ContinuousLinearMap.adjoint (Y x) (F'.jetValue K x) = 0) ∧
    ∀ k, ∀ C ⊆ J k, IsCompact C → ∃ c : ℝ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ C →
      ∫ x in N k, ‖χ (t k x) • ∑ i, (-ContinuousLinearMap.adjoint (γ i))
        (F'.jetGradient K x i)‖ ^ 2 ∂T.volume ≤
          c * ∫ x in N k, ‖χ (t k x) • F'.jetValue K x‖ ^ 2 ∂T.volume := by
  obtain ⟨K, hK, h1, C, h2⟩ := h.exists_jet_of_inner_eq_zero hγ hτ hR hY hp
  refine ⟨K, hK, h1 Ω hP.isOpen fun _ _ => hS.eq_zero_of_tsupport, fun k L hL hLc =>
    ⟨C, fun χ hχ hχL => ?_⟩⟩
  obtain ⟨k1, k2, -⟩ := (hP.isProduct k).contMDiff_indicator hχ
    (hLc.of_isClosed_subset (isClosed_tsupport χ) hχL) (hχL.trans hL)
  have hθ := isBoundedCutoff_of_hasCompactSupport T k1 k2
  have h3 := h2 _ hθ (hS.lpSmul_comm k hθ)
  rwa [T.integral_norm_indicator (hP.isProduct k).isOpen.measurableSet,
    T.integral_norm_indicator (hP.isProduct k).isOpen.measurableSet] at h3

/-- **Unique continuation** for sections orthogonal to the range. -/
theorem ae_eq_zero [NeZero n] (hY' : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {C : Set M}
    (hC : IsPreconnected C) {O : Set M} (hO : IsOpen O) (hne : (C ∩ (Ω ∩ O)).Nonempty)
    (h0 : ∀ᵐ x ∂T.volume, x ∈ O → p x = 0) : ∀ᵐ x ∂T.volume, x ∈ C → p x = 0 := by
  obtain ⟨K, rfl, h1, h2⟩ := hS.exists_jet hP h hγ hτ hR hY hp
  exact (isLocalJet_jet K).ae_eq_zero_of_isPreconnected hP h.adjoint hγ.adjoint
    (fun k q => (contMDiffOn_turn_adjoint hY' k q).mono inter_subset_left) h1 h2 hO h0 hC hne

end MetricBundle.IsSliced

end FurtherProofs.InstantonKnot
