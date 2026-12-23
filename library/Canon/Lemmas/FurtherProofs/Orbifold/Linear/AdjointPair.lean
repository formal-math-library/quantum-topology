/-
The adjoint of an operator of Dirac type between metric bundles on a complete orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Regularity
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# The adjoint of an operator of Dirac type over orbifolds

On an orbifold with a proper function with bounded derivatives the formal adjoint of an operator of
Dirac type with a parallel symbol is its adjoint: every square integrable weak solution is of class
`L²_1` and a solution.  The part of order zero may be any bounded operator.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.exists_jet_of_weakSolution`: weak solutions are
  solutions.
* `FurtherProofs.Orbifold.IsParallelSymbol.isAdjointPair`: the operator and its formal
  adjoint are an adjoint pair.
* `FurtherProofs.Orbifold.MetricBundle.IsWeakSolution.exists_jet`: the same for weak
  solutions which are tested with smooth sections.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsAdjointPair IsDiracSymbol)
open FurtherProofs.Orbifold.MetricBundle

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {θ : M → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}
  {N : ℝ} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {p : Lp W 2 T.volume} {q : Lp V 2 T.volume}

/-- The symbol of the formal adjoint is minus the adjoint of the symbol. -/
theorem MetricFrame.inner_lpSymbol (hθ : T.IsBoundedCutoff θ) (f : Lp W 2 T.volume)
    (g : Lp V 2 T.volume) :
    ⟪T.lpSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) hθ f, g⟫ =
      -⟪f, T.lpSymbol γ hθ g⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_lpSymbol (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) hθ f,
    T.coeFn_lpSymbol (γ := γ) hθ g] with x h1 h2
  rw [h1, h2, sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, _root_.neg_apply, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, mul_neg]

/-- The part of order zero enters the formal adjoint by its adjoint. -/
theorem MetricBundle.formalAdjoint_eq_add (K : F'.jets) : F'.formalAdjoint γ B K =
    F'.formalAdjoint γ 0 K + ContinuousLinearMap.adjoint B (F'.jetValue K) := by
  simp [formalAdjoint, diracOperator]

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F' γ)
include h

/-- **Cut-offs of weak solutions are of class `L²_1`.** -/
theorem exists_jet_lpSmul [T2Space M] [I.Boundaryless] (hγ : IsDiracSymbol γ)
    (hw : ∀ J, ⟪p, F.diracOperator γ 0 J⟫ = ⟪q, F.jetValue J⟫) (hθ : T.IsBoundedCutoff θ)
    (hc : HasCompactSupport θ) : ∃ K : F'.jets, F'.jetValue K = lpSmul W hθ p := by
  have h1 : F.IsWeakSolution (fun i => -ContinuousLinearMap.adjoint (γ i)) p q := fun ψ hψ hψc => by
    obtain ⟨J, hJ⟩ := hψ.exists_isJet hψc
    have h2 := hw J
    rw [L2.inner_def, L2.inner_def] at h2
    rw [← integral_neg]
    refine Eq.trans (integral_congr_ae ?_) (h2.symm.trans (integral_congr_ae ?_))
    · filter_upwards [hJ.fst_ae_eq] with x hx
      exact congrArg _ hx.symm
    · filter_upwards [hJ.coeFn_diracOperator γ] with x hx
      rw [hx, inner_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.neg_apply, inner_neg_left, neg_neg, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨K, hK⟩ := h1.exists_jet_smul h.adjoint hγ.adjoint (fun K _ => (Lp.memLp p).restrict K)
    (fun K _ => (Lp.memLp q).restrict K) hθ.contMDiff hc
  exact ⟨K, Lp.ext (hK.trans (coeFn_lpSmul hθ p).symm)⟩

/-- The image of the cut-off of a weak solution under the formal adjoint. -/
theorem formalAdjoint_of_jetValue_eq [T2Space M] [I.Boundaryless]
    (hw : ∀ J, ⟪p, F.diracOperator γ 0 J⟫ = ⟪q, F.jetValue J⟫) (hθ : T.IsBoundedCutoff θ)
    {K : F'.jets} (hK : F'.jetValue K = lpSmul W hθ p) : F'.formalAdjoint γ 0 K =
      lpSmul V hθ q + T.lpSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) hθ p := by
  have h1 (J : F.jets) : ⟪F'.formalAdjoint γ 0 K - (lpSmul V hθ q +
      T.lpSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) hθ p), F.jetValue J⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, real_inner_comm, ← h.inner_diracOperator, hK,
      real_inner_comm, inner_lpSmul, inner_lpSmul, MetricFrame.inner_lpSymbol, ← jetValue_jetSmul,
      ← hw, diracOperator_jetSmul hθ J (by simp), inner_add_right]
    ring
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  exact congrFun (F.denseRange_jetValue.equalizer (continuous_const.inner continuous_id)
    continuous_const (funext h1)) _

variable (hγ : IsDiracSymbol γ) {τ : M → ℝ} (hτ : T.IsExhaustion τ) (hN : F'.IsCurvatureBound N)
include hγ hτ hN

/-- **Weak solutions are solutions.**  A square integrable section `p` with
`⟪p, D u⟫ = ⟪q, u⟫` for all `u` of class `L²_1` is of class `L²_1`, and `q` is its image under the
formal adjoint. -/
theorem exists_jet_of_weakSolution [I.Boundaryless] [T2Space M]
    (hw : ∀ J, ⟪p, F.diracOperator γ B J⟫ = ⟪q, F.jetValue J⟫) :
    ∃ K, F'.jetValue K = p ∧ F'.formalAdjoint γ B K = q := by
  set q₀ := q - ContinuousLinearMap.adjoint B p
  have hw₀ : ∀ J, ⟪p, F.diracOperator γ 0 J⟫ = ⟪q₀, F.jetValue J⟫ := fun J => by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ← hw,
      diracOperator_eq_add (B := B) J, inner_add_right, add_sub_cancel_right]
  obtain ⟨ψ, C, hC, -, -, hc, hb, h0, h1⟩ := hτ.exists_cutoffs
  have hcs : ∀ k, HasCompactSupport fun x => ψ k (τ x) := fun k => hτ.hasCompactSupport_comp (h0 k)
  choose K hK using fun k => h.exists_jet_lpSmul hγ hw₀ (hc k) (hcs k)
  set L := (F'.formalAdjoint γ 0).prod F'.jetValue
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ a, ‖a‖ ≤ A * ‖L a‖ := by
    set B' : Lp W 2 T.volume →L[ℝ] Lp V 2 T.volume := ContinuousLinearMap.adjoint 0
    have hA0 : 0 ≤ 1 + (1 + n ^ 2 * N + ‖B'‖) := by have := hN.nonneg; positivity
    refine ⟨.mk _ hA0, fun a => (h.adjoint.norm_le_diracOperator hγ.adjoint hN B' a).trans ?_⟩
    rw [NNReal.coe_mk, one_add_mul]
    exact add_le_add (norm_fst_le (L a)) (mul_le_mul_of_nonneg_left (norm_snd_le (L a))
      (by have := hN.nonneg; positivity))
  have hcl : IsClosed (Set.range L) :=
    (AddMonoidHomClass.antilipschitz_of_bound L hA).isClosed_range L.uniformContinuous
  have hev : ∀ x, ∀ᶠ k in atTop, ψ k (τ x) = 1 := fun x => by
    obtain ⟨m, hm⟩ := exists_nat_ge (τ x)
    filter_upwards [eventually_ge_atTop m] with k hk
    exact h1 k _ (hm.trans (by exact_mod_cast Nat.le_succ_of_le hk))
  have hzero : Tendsto (fun k => T.lpSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) (hc k) p)
      atTop (𝓝 0) := by
    set S := ∑ i, ‖-ContinuousLinearMap.adjoint (γ i)‖
    refine squeeze_zero_norm (a := fun k : ℕ => C / (k + 1) * S * ‖p‖) (fun k =>
      norm_fieldMulL_apply_le _ _ (ae_of_all _ fun x _ => ?_)) ?_
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb k x).2 i) (norm_nonneg _)
    · have h2 := ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
        ).mul_const (S * ‖p‖)
      rw [zero_mul] at h2
      refine h2.congr fun k => ?_
      simp [mul_assoc]
  have hmem : (q₀, p) ∈ Set.range L := by
    refine hcl.mem_of_tendsto (b := atTop) (f := fun k => L (K k)) ?_
      (Eventually.of_forall fun k => mem_range_self _)
    refine Tendsto.prodMk_nhds ?_ ((tendsto_lpSmul hc (fun k x => (hb k x).1) hev p).congr
      fun k => (hK k).symm)
    have h2 := (tendsto_lpSmul hc (fun k x => (hb k x).1) hev q₀).add hzero
    rw [add_zero] at h2
    exact h2.congr fun k => (h.formalAdjoint_of_jetValue_eq hw₀ (hc k) (hK k)).symm
  obtain ⟨a, ha⟩ := hmem
  have ha1 : F'.jetValue a = p := congrArg Prod.snd ha
  have ha2 : F'.formalAdjoint γ 0 a = q₀ := congrArg Prod.fst ha
  exact ⟨a, ha1, by rw [formalAdjoint_eq_add, ha1, ha2, sub_add_cancel]⟩

/-- **An operator of Dirac type and its formal adjoint are an adjoint pair.** -/
theorem isAdjointPair [T2Space M] [I.Boundaryless] (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) :
    IsAdjointPair F.jetValue (F.diracOperator γ B) F'.jetValue (F'.formalAdjoint γ B) where
  injective := F.injective_jetValue
  injective' := F'.injective_jetValue
  inner_eq := h.inner_diracOperator
  exists_eq _ _ := h.exists_jet_of_weakSolution hγ hτ hN

end IsParallelSymbol

/-- **Square integrable weak solutions** are of class `L²_1`. -/
theorem MetricBundle.IsWeakSolution.exists_jet [T2Space M] [I.Boundaryless] {u : M → V} {v : M → W}
    (hw : F'.IsWeakSolution γ u v) (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {τ : M → ℝ}
    (hτ : T.IsExhaustion τ) (hN : F.IsCurvatureBound N) (hu : MemLp u 2 T.volume)
    (hv : MemLp v 2 T.volume) :
    ∃ J : F.jets, F.jetValue J = hu.toLp ∧ F.diracOperator γ 0 J = hv.toLp := by
  set γ' : Fin n → W →L[ℝ] V := fun i => -ContinuousLinearMap.adjoint (γ i)
  have h1 (K : F'.jets) : ⟪hu.toLp, F'.diracOperator γ' 0 K⟫ = ⟪hv.toLp, F'.jetValue K⟫ := by
    refine jets_induction (isClosed_eq (continuous_const.inner (F'.diracOperator γ' 0).continuous)
      (continuous_const.inner F'.jetValue.continuous)) (fun K w hc hK => ?_) K
    rw [L2.inner_def, L2.inner_def]
    refine Eq.trans ?_ ((integral_congr_ae ?_).trans (hw w hK.isSmooth hc)).symm
    · rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hK.coeFn_diracOperator γ', hu.coeFn_toLp] with x h1 h2
      rw [h1, h2, inner_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.neg_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    · filter_upwards [hK.fst_ae_eq, hv.coeFn_toLp] with x h1 h2
      rw [h2]
      exact congrArg _ h1
  obtain ⟨J, hJ, hJ'⟩ := h.adjoint.exists_jet_of_weakSolution hγ.adjoint hτ hN h1
  refine ⟨J, hJ, ?_⟩
  rw [← hJ']
  simp [formalAdjoint]

end FurtherProofs.Orbifold
