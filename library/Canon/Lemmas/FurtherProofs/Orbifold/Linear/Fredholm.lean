/-
The Fredholm property of operators of Dirac type between metric bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Layered
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Rellich

/-!
# Fredholm operators of Dirac type over orbifolds

An operator of Dirac type on a complete orbifold which, like its formal adjoint, is bounded below on
the sections with support far out is a Fredholm operator from `L²_1` to `L²`, and its index is the
difference of the dimensions of the two kernels.  The part of order zero may be non-local, if it
commutes far out with the functions of the exhaustion.  The elliptic estimate behind it has a
constant which only depends on bounds of the curvature, of the part of order zero, of the derivative
of the cut-off and on the lower bound, so it holds uniformly on orbifolds with long necks.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.norm_le_of_cutoff`: the elliptic estimate.
* `FurtherProofs.Orbifold.IsParallelSymbol.isFredholm`: the Fredholm property.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsDiracSymbol stepCutoff stepCutoff_eq_one stepCutoff_eq_zero
  stepCutoff_le_one stepCutoff_nonneg)
open FurtherProofs.Orbifold.MetricBundle

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {γ : Fin n → V →L[ℝ] W}
  {F : MetricBundle T V} {F' : MetricBundle T W} {N N' : ℝ}
  {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hN : F.IsCurvatureBound N)
include h hγ hN

/-- **The elliptic estimate up to a compact piece.**  The operator is bounded below on the products
with `φ`, and `θ` is one where `φ` is not one. -/
theorem norm_le_of_cutoff {φ θ : X → ℝ} (hφ : T.IsBoundedCutoff φ)
    (hθ : T.IsBoundedCutoff θ) {b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hφb : ∀ x, φ x ∈ Icc 0 1 ∧ ∀ i, |T.frameDeriv i φ x| ≤ b)
    (hφθ : ∀ x, θ x = 1 ∨ φ x = 1 ∧ ∀ i, T.frameDeriv i φ x = 0)
    (hB : ∀ f, B (lpSmul V hφ f) = lpSmul W hφ (B f))
    (hlow : ∀ J, ‖F.jetValue (F.jetSmul hφ J)‖ ≤ C * ‖F.diracOperator γ B (F.jetSmul hφ J)‖)
    (J : F.jets) : ‖J‖ ≤ (1 + (1 + n ^ 2 * N + ‖B‖) * (1 + C * (1 + n * b))) *
      (‖F.diracOperator γ B J‖ + ‖F.jetValue (F.jetSmul hθ J)‖) := by
  set v := F.jetValue J
  have h1 : ‖v‖ ≤ ‖lpSmul V hφ v‖ + ‖lpSmul V hθ v‖ := by
    refine (norm_le_norm_add_norm_sub' v (lpSmul V hφ v)).trans (add_le_add le_rfl
      (Lp.norm_le_norm_of_ae_le ?_))
    filter_upwards [Lp.coeFn_sub v (lpSmul V hφ v), coeFn_lpSmul hφ v, coeFn_lpSmul hθ v]
      with x h1 h2 h3
    have h4 : v x - φ x • v x = (1 - φ x) • v x := by rw [sub_smul, one_smul]
    rw [h1, Pi.sub_apply, h2, h3, h4, norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    obtain h0 | ⟨h0, -⟩ := hφθ x
    · rw [h0, norm_one, Real.norm_of_nonneg (by linarith [(hφb x).1.2])]
      linarith [(hφb x).1.1]
    · rw [h0, sub_self, norm_zero]
      exact norm_nonneg _
  have h2 : ‖lpSmul W hφ (F.diracOperator γ B J)‖ ≤ ‖F.diracOperator γ B J‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_lpSmul hφ (F.diracOperator γ B J)] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg (hφb x).1.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφb x).1.2
  have h3 : ‖T.lpSymbol γ hφ v‖ ≤ n * b * ‖lpSmul V hθ v‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [T.coeFn_lpSymbol (γ := γ) hφ v, coeFn_lpSmul hθ v] with x h1 h2
    rw [h1, h2]
    obtain h0 | ⟨-, h0⟩ := hφθ x
    · refine (norm_sum_le_of_le _ fun i _ => (?_ : _ ≤ b * ‖v x‖)).trans_eq ?_
      · rw [norm_smul, hγ.norm_map]
        exact mul_le_mul_of_nonneg_right ((hφb x).2 i) (norm_nonneg _)
      · simp [h0, mul_assoc]
    · simp only [h0, zero_smul, Finset.sum_const_zero, norm_zero]
      positivity
  have h4 := hlow J
  have h5 := h.norm_le_diracOperator hγ hN B J
  rw [jetValue_jetSmul, diracOperator_jetSmul hφ J (hB _)] at h4
  rw [jetValue_jetSmul]
  set a := ‖F.diracOperator γ B J‖
  set t := ‖lpSmul V hθ v‖
  have ha : 0 ≤ a := norm_nonneg _
  have ht : 0 ≤ t := norm_nonneg _
  have hn : 0 ≤ n * b := by positivity
  have hc : 0 ≤ 1 + n ^ 2 * N + ‖B‖ := by have := hN.nonneg; positivity
  have h6 : ‖v‖ ≤ (1 + C * (1 + n * b)) * (a + t) := by
    have h7 := h4.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h2 h3)) hC)
    nlinarith [mul_nonneg hC ht, mul_nonneg (mul_nonneg hC hn) ha]
  nlinarith [mul_le_mul_of_nonneg_left h6 hc]

variable {τ : X → ℝ} (hτ : T.IsExhaustion τ)
include hτ

/-- **The elliptic estimate on a complete orbifold** for an operator which is bounded below on the
smooth sections with support far out. -/
theorem exists_norm_le_of_farOut (hB : IsLayered τ B) {R C : ℝ}
    (hlow : ∀ (J : F.jets) (u : X → V), F.IsJet J.1 u → HasCompactSupport u →
      tsupport u ⊆ {x | R < τ x} → ‖F.jetValue J‖ ≤ C * ‖F.diracOperator γ B J‖) :
    ∃ (θ : X → ℝ) (hθ : T.IsBoundedCutoff θ) (A : ℝ), HasCompactSupport θ ∧
      ∀ J, ‖J‖ ≤ A * (‖F.diracOperator γ B J‖ + ‖(F.jetValue ∘L F.jetSmul hθ) J‖) := by
  obtain ⟨R₁, hB⟩ := hB
  set r := max (R + 1) R₁
  have hφ := hτ.isBoundedCutoff_one_sub_step r
  have hθ := hτ.isBoundedCutoff_step (r + 1)
  obtain ⟨b, hb⟩ := hφ.exists_bound
  refine ⟨_, hθ, _, hτ.hasCompactSupport_comp fun t => stepCutoff_eq_zero, h.norm_le_of_cutoff hγ hN
    hφ hθ (abs_nonneg b) (abs_nonneg C) (fun x => ⟨⟨?_, ?_⟩, fun i => ((hb x).2 i).trans
      (le_abs_self b)⟩) (fun x => ?_) (hB (fun t => 1 - stepCutoff r t) hφ fun t ht => ?_)
    fun J => ?_⟩
  · linarith [stepCutoff_le_one r (τ x)]
  · linarith [stepCutoff_nonneg r (τ x)]
  · obtain h0 | h0 := le_or_gt (τ x) (r + 1)
    · exact .inl (stepCutoff_eq_one h0)
    · have h1 : (fun y => 1 - stepCutoff r (τ y)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_Ioi.preimage hτ.contMDiff.continuous).mem_nhds h0] with y hy
        rw [stepCutoff_eq_zero (le_of_lt hy), sub_zero]
      exact .inr ⟨h1.self_of_nhds, fun i =>
        (T.frameDeriv_congr i h1).trans (T.frameDeriv_fun_const i 1 x)⟩
  · rw [stepCutoff_eq_one (ht.trans (le_max_right _ _)), sub_self]
  · refine jets_induction (isClosed_le (F.jetValue.continuous.comp (F.jetSmul hφ).continuous).norm
      (continuous_const.mul ((F.diracOperator γ B).continuous.comp (F.jetSmul hφ).continuous).norm))
      (fun J u hc hJ => ?_) J
    refine (hlow _ _ (hJ.smulJet hφ) hc.smul_left ?_).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    refine (closure_minimal (fun x hx => ?_) (isClosed_le continuous_const
      hτ.contMDiff.continuous) : _ ⊆ {x | R + 1 ≤ τ x}).trans
        fun x (hx : R + 1 ≤ τ x) => (by linarith : R < τ x)
    by_contra hx'
    refine hx ?_
    have h1 : stepCutoff r (τ x) = 1 :=
      stepCutoff_eq_one ((not_le.1 hx').le.trans (le_max_left _ _))
    rw [Pi.smul_apply', h1, sub_self, zero_smul]

/-- **Operators of Dirac type are Fredholm** if they and their formal adjoints are bounded below on
the smooth sections with support far out, and the index is the difference of the dimensions of the
kernels. -/
theorem isFredholm (hN' : F'.IsCurvatureBound N') (hB : IsLayered τ B) {R C : ℝ}
    (hlow : ∀ (J : F.jets) (u : X → V), F.IsJet J.1 u → HasCompactSupport u →
      tsupport u ⊆ {x | R < τ x} → ‖F.jetValue J‖ ≤ C * ‖F.diracOperator γ B J‖)
    (hlow' : ∀ (K : F'.jets) (u : X → W), F'.IsJet K.1 u → HasCompactSupport u →
      tsupport u ⊆ {x | R < τ x} → ‖F'.jetValue K‖ ≤ C * ‖F'.formalAdjoint γ B K‖) :
    IsFredholm (F.diracOperator γ B) ∧ (F.diracOperator γ B).toLinearMap.index =
      (finrank ℝ (F.diracOperator γ B).ker : ℤ) - finrank ℝ (F'.formalAdjoint γ B).ker := by
  obtain ⟨θ, hθ, A, hc, hA⟩ := h.exists_norm_le_of_farOut hγ hN hτ hB hlow
  obtain ⟨θ', hθ', A', hc', hA'⟩ :=
    h.adjoint.exists_norm_le_of_farOut hγ.adjoint hN' hτ hB.adjoint hlow'
  exact (h.isAdjointPair hγ hτ hN' B).isFredholm_of_norm_le
    (F.isCompactOperator_jetValue_jetSmul hθ hc) hA (F'.isCompactOperator_jetValue_jetSmul hθ' hc')
    hA'

end IsParallelSymbol

end FurtherProofs.Orbifold
