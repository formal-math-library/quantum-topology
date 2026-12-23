/-
Signs of linear equations on a punctured surface with exponential weights.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs
import Canon.Lemmas.FloerApplications.Taubes.Systems.WeightedFramings

/-!
# Transport by coherent signs

The operators on functions that decay at the positive ends of a punctured surface, and may grow
slowly at the negative ones, act on square integrable functions after the product with an
exponential. So the coherent signs of the linear equations for these compare framings along families
of operators.

## Main results

* `FarFloer.Taubes.AreSurfaceSigns.transportSign_weighted`: **transport** along families.
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (approximable mem_approximable_of_isCompactOperator)
open SingularInstanton (Border TransportSign)
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {r δ : ℝ} {G : v.Domain → ℝ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
  (hG : IsHeight v σ (fun _ => -r) G) {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

section Differences

variable {T T' : v.Domain → ℂ →L[ℝ] ℂ}

omit [CompactSpace v.Domain] in
/-- The difference of operators is the product with the difference of the potentials. -/
private theorem surfaceMap_sub (h : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hX).volume)
    (h' : MemLp (fun z : surface v => T' z) ∞ (surfaceMetric hX).volume) :
    surfaceMap hX h - surfaceMap hX h' = fieldMulL _ _ (h.sub h') ∘L
      (MetricBundle.trivial (surfaceMetric hX) ℂ).jetValue := by
  have h1 : fieldMulL _ _ (h.sub h') = fieldMulL _ _ h - fieldMulL _ _ h' := by
    rw [fieldMulL, MemLp.toLp_sub, map_sub]
    rfl
  refine ContinuousLinearMap.ext fun J => ?_
  have h2 := (MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator_eq_add
    (γ := ![.id ℝ ℂ, mulI]) (B := fieldMulL _ _ h) J
  have h3 := (MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator_eq_add
    (γ := ![.id ℝ ℂ, mulI]) (B := fieldMulL _ _ h') J
  rw [h1]
  exact (congrArg₂ (· - ·) h2 h3).trans (add_sub_add_left_eq_sub _ _ _)

omit [CompactSpace v.Domain] in
private theorem norm_surfaceMap_sub_le {c : ℝ} (hc : 0 ≤ c) (hTT' : ∀ z, ‖T z - T' z‖ ≤ c)
    (h : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hX).volume)
    (h' : MemLp (fun z : surface v => T' z) ∞ (surfaceMetric hX).volume) :
    ‖surfaceMap hX h - surfaceMap hX h'‖ ≤ c := by
  rw [surfaceMap_sub]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun J =>
    (norm_fieldMulL_apply_le _ _ (ae_of_all _ fun (z : surface v) _ => hTT' z)).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ J.1) hc)

/-- Operators with the same limits differ by limits of operators of finite rank. -/
theorem surfaceMap_sub_mem_approximable (hT : IsSurfacePotential v σ l T A)
    (hT' : IsSurfacePotential v σ l T' A) :
    surfaceMap hX (hT.memLp hX) - surfaceMap hX (hT'.memLp hX) ∈
      approximable (SobolevField hX) (SquareField hX) := by
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hτ := hN.isExhaustion hX
  rw [surfaceMap_sub]
  refine mem_approximable_of_isCompactOperator
    (MetricBundle.isCompactOperator_comp_jetValue _ hτ.contMDiff hτ.isCompact_le fun ε hε => ?_)
  obtain ⟨R, hR⟩ := hN.exists_forall_lt (P := fun z => ‖T z - T' z‖ ≤ ε) fun p hp => by
    have h1 := ((hT.tendsto p hp).sub (hT'.tendsto p hp)).norm
    rw [sub_zero, norm_zero] at h1
    filter_upwards [h1.eventually_le_const hε] with z hz
    have h2 := smul_sub (endTurn v p (σ p) (l p) z) (T z) (T' z)
    rwa [sub_sub_sub_cancel_right, ← h2, norm_smul, norm_endTurn, one_mul] at hz
  refine ⟨R, fun f hf => norm_fieldMulL_apply_le _ f ?_⟩
  filter_upwards [hf] with z hz hfz
  exact hR z z.2 (not_le.1 fun h => hfz (hz h))

end Differences

section Family

variable (hr : 0 < r) (hrδ : r < δ) {T : ℝ → v.Domain → ℂ →L[ℝ] ℂ}
  (hT : ∀ t ∈ Icc (0 : ℝ) 1, IsSurfacePotential v σ l (T t) A)
  (hTc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ t in 𝓝[Icc 0 1] t₀, ∀ z, ‖T t z - T t₀ z‖ ≤ ε)
  (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)

include hr hrδ hT hTc hA

/-- **Transport** along a family of operators is given by the coherent signs of the equations with
an exponential weight. -/
theorem AreSurfaceSigns.transportSign_weighted {σ₀ d} {O : Type*} [LinearOrder O]
    {rk : v.Domain → O} {ν : SurfaceSystem v → ℤ} (h : AreSurfaceSigns σ₀ d hX rk ν)
    {b b' : ValueBorder v.Domain}
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v)
    (hb' : ∀ f ∈ range b'.unknown ∪ range b'.equation, f ∈ surfaceTests v) {κ κ' : ℝ}
    (h₀ : (weightedSystem hX hG (T 0) A b).IsRegular hX κ)
    (h₁ : (weightedSystem hX hG (T 1) A b').IsRegular hX κ') :
    TransportSign (fun t => surfaceOperator v X (T t)) (decayingSpace v σ δ) (decayingSpace v σ δ)
      (integralForms hX) (b.weighted hX G) (b'.weighted hX G)
        (ν (weightedSystem hX hG (T 0) A b) * ν (weightedSystem hX hG (T 1) A b')) := by
  classical
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨W, hW, hW', hR⟩ := exists_weightedSquareSpaces hX hG hr hrδ
  have hM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := ((hT t ht).weighted hX hG).memLp hX
  let L (t : ℝ) : SobolevField hX →L[ℝ] SquareField hX :=
    if ht : t ∈ Icc (0 : ℝ) 1 then surfaceMap hX (hM t ht) else 0
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t = surfaceMap hX (hM t ht) := dif_pos ht
  have hL' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (b : ValueBorder v.Domain) :
      termOperator hX (isBoundedTerm_weightedSystem hX hG (hT t ht) A b) = L t :=
    (termOperator_weightedSystem hX hG (hT t ht)).trans (hL t ht).symm
  have hF : W.RealisesFamily (integralForms hX) (Icc 0 1) (fun t => surfaceOperator v X (T t)) L :=
    { realises t ht := hL t ht ▸ (hR (hT t ht) hA).choose_spec
      isFredholm t ht := hL t ht ▸
        ((hT t ht).weighted hX hG).isFredholm_surfaceMap hX fun p hp => hA p hp r ⟨hr, hrδ.le⟩
      continuousOn := fun t₀ ht₀ => by
        refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
        filter_upwards [hTc t₀ ht₀ (ε / 2) (half_pos hε), self_mem_nhdsWithin] with t ht hti
        rw [dist_eq_norm, hL t hti, hL t₀ ht₀]
        refine (norm_surfaceMap_sub_le hX (half_pos hε).le (fun z => ?_) _ _).trans_lt
          (half_lt_self hε)
        refine (congrArg norm ?_).trans_le (ht z)
        rw [weightedPotential_eq hX hG (hT t hti), weightedPotential_eq hX hG (hT t₀ ht₀)]
        exact add_sub_add_right_eq_sub _ _ _
      isLinearMap_form := (realisesFamily_integralForms hX hG hr hrδ hT hTc hA).isLinearMap_form
      continuousOn_form := by
        rintro _ ⟨w, hw, rfl⟩ J - n f c u x - hx hu -
        refine ((squareForm hX fun z => Real.exp (G z) • w z).continuous.comp_continuousOn
          hx).congr fun t ht => ?_
        refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (squareForm_eq_integral hW hW'
          (exp_smul_mem_surfaceTests hG hw) (hu t ht)).symm
        dsimp only
        rw [← real_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul] }
  have r₀ := hL' 0 i0 b ▸
    reads_weightedSystem hG hW hW' hb h₀.isBoundedTerm h₀.isInvertible
  have r₁ := hL' 1 i1 b' ▸
    reads_weightedSystem hG hW hW' hb' h₁.isBoundedTerm h₁.isInvertible
  have c₀ : corner _ ∈ L '' Icc 0 1 := ⟨0, i0, r₀.toHasVectors.corner_eq.symm⟩
  have c₁ : corner _ ∈ L '' Icc 0 1 := ⟨1, i1, r₁.toHasVectors.corner_eq.symm⟩
  have h𝒟 : IsOperatorClass (L '' Icc 0 1) := by
    refine ⟨?_, b.m, b.n, _, c₀, h₀.isInvertible⟩
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [hL s hs, hL t ht]
    exact surfaceMap_sub_mem_approximable hX ((hT t ht).weighted hX hG) ((hT s hs).weighted hX hG)
  obtain ⟨σ', hσ, -⟩ := h𝒟.exists_orients c₀ h₀.isInvertible (one_mul 1)
  refine (hF.transportSign_iff_of_hasSign h𝒟 hσ (fun t => mem_image_of_mem L)
    (fun u hu => eq_zero_of_integralForms hX hu) (mem_integralForms_weighted hX hG hb)
      (mem_integralForms_weighted hX hG hb') ⟨_, r₀, rfl⟩ ⟨_, r₁, rfl⟩).2 ?_
  exact (h.mul_eq_sign h₀ h₁ (fun p _ => rfl) fun z _ P => by simp [weightedSystem]).trans
    (hσ.mul_eq_sign c₀ c₁ h₀.isInvertible h₁.isInvertible).symm

end Family

end FarFloer.Taubes
