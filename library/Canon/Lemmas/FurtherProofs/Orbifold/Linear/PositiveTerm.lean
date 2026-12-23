/-
The adjoint equation over the cylinder of an orbifold with a positive curvature term.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PositiveTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CurvatureTerm

/-!
# Positive curvature terms over orbifolds

The solutions of the adjoint of the linearised equation of anti-self-duality over a cylinder are
parallel if the curvature term in the formula of Weitzenböck is not negative and the solution grows
slowly.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.sum_inner_values_le_neg`: the curvature term.
* `FurtherProofs.Orbifold.MetricBundle.gradient_eq_zero_of_sum_adjoint_eq_zero`: solutions are
  parallel.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (isDiracSymbol_valueSymbol valueSymbol valueSymbol_zero)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The curvature term for a bundle with anti-self-dual curvature.** -/
theorem MetricBundle.sum_inner_values_le_neg {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    {T : MetricFrame I M 4} {c : ℝ} (hT : T.cover.HasPositiveTerm c) (F : MetricBundle T ℍ[ℝ])
    {x : M} (hF : ∀ m, PropertyP.selfDual (F.curvatureMap · · x) m = 0) (w : FormSpace) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (F.values.curvatureMap j i x w)⟫ ≤
    -(c * ∑ m : Fin 3, ‖w m.succ‖ ^ 2) := by
  have h (i j : Fin 4) : F.values.curvatureMap i j x =
    F.cover.values.curvatureMap i j (OrbifoldSpace.lift x) := rfl
  simp only [h]
  exact hT.sum_inner_values_le F.cover hF w

omit [I.Boundaryless] in
/-- The adjoint operator on the product of a solution with a function of the time. -/
private theorem sum_adjoint_deriv_smul {G : MetricBundle T.cylinder V}
    {ψ : ℝ × N → PiLp 2 fun _ : Fin 4 => V} (hψ : G.values.IsSmooth ψ) {p : ℝ × N}
    (h0 : ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol V i)) (G.values.deriv i ψ p) = 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol V i))
      (G.values.deriv i (fun q => χ q.1 • ψ q) p) = -(deriv χ p.1 • ψ p) := by
  have hχ' : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => χ p.1 :=
    hχ.contMDiff.comp contMDiff_fst
  have hd := hχ'.isDiffFunctionAt p
  have h3 (i : Fin 4) := MetricBundle.deriv_smul (i := i) hd (hψ.isDiffAt (F := G.values) p)
  have h4 : T.cylinder.frameDeriv 0 (fun p => χ p.1) p = deriv χ p.1 :=
    T.frameDeriv_cylinder_zero hd
  have h5 (i : Fin 3) : T.cylinder.frameDeriv i.succ (fun p => χ p.1) p = 0 :=
    (T.frameDeriv_cylinder_succ i hd).trans (T.frameDeriv_fun_const i (χ p.1) p.2)
  simp only [h3, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h0, smul_zero]
  rw [Fin.sum_univ_succ, h4]
  simp only [h5, zero_smul, neg_zero, Finset.sum_const_zero, add_zero, valueSymbol_zero,
    ContinuousLinearMap.adjoint_id, neg_apply, ContinuousLinearMap.id_apply, smul_neg]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N]

/-- **Solutions of the adjoint equation are parallel** if the curvature term is not negative and if
their squares grow at most linearly. -/
theorem MetricBundle.gradient_eq_zero_of_sum_adjoint_eq_zero {G : MetricBundle T.cylinder V}
    (hK : ∀ p w, ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol V j)) w,
      (-ContinuousLinearMap.adjoint (valueSymbol V i)) (G.values.curvatureMap j i p w)⟫ ≤ 0)
    {ψ : ℝ × N → PiLp 2 fun _ : Fin 4 => V} (hψ : G.values.IsSmooth ψ)
    (h0 : ∀ p, ∑ i, (-ContinuousLinearMap.adjoint (valueSymbol V i)) (G.values.deriv i ψ p) = 0)
    {C : ℝ} (hC : ∀ L : ℝ, 1 ≤ L →
      ∫ p in Icc (-(2 * L)) (2 * L) ×ˢ univ, ‖ψ p‖ ^ 2 ∂T.cylinder.volume ≤ C * L) :
    G.values.gradient ψ = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := ((f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  set μ := T.cylinder.volume
  have hχ (L : ℝ) : ContDiff ℝ ∞ fun t : ℝ => f (t / L) :=
    f.contDiff.comp (contDiff_id.div_const L)
  have hχ' (L : ℝ) : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => f (p.1 / L) :=
    (hχ L).contMDiff.comp contMDiff_fst
  have hf1 {L t : ℝ} (hL : 0 < L) (ht : |t| ≤ L) : f (t / L) = 1 := f.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hL]
    exact (div_le_one hL).2 ht)
  have hf0 {L t : ℝ} (hL : 0 < L) (ht : 2 * L ≤ |t|) : f (t / L) = 0 := f.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hL]
    exact (le_div_iff₀ hL).2 ht)
  have hd {L : ℝ} (hL : 0 < L) (t : ℝ) : _root_.deriv (fun t => f (t / L)) t ^ 2 ≤ (D / L) ^ 2 := by
    have h1 := ((f.contDiff.differentiable (n := 1) one_ne_zero (t / L)).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const L)).deriv
    rw [show _root_.deriv (fun t => f (t / L)) t = _ from h1, mul_one_div, sq_le_sq, abs_div,
      abs_div]
    exact div_le_div_of_nonneg_right ((hD _).trans (le_abs_self D)) (abs_nonneg L)
  have hc {W : Type _} [NormedAddCommGroup W] {v : ℝ × N → W} {L : ℝ}
      (h0 : ∀ p : ℝ × N, 2 * L ≤ |p.1| → v p = 0) : HasCompactSupport v :=
    HasCompactSupport.intro ((isCompact_Icc (a := -(2 * L)) (b := 2 * L)).prod isCompact_univ)
      fun p hp => h0 p (le_of_not_ge fun h => hp ⟨abs_le.1 h, mem_univ _⟩)
  -- the cut-offs with long times
  have h1 {L : ℝ} (hL : 1 ≤ L) :
      ∫ p, ‖G.values.gradient (fun q => f (q.1 / L) • ψ q) p‖ ^ 2 ∂μ ≤ D ^ 2 * C / L := by
    have hL0 : 0 < L := one_pos.trans_le hL
    have hu : G.values.IsSmooth fun q => f (q.1 / L) • ψ q := hψ.smul (hχ' L)
    have hcu : HasCompactSupport fun q : ℝ × N => f (q.1 / L) • ψ q :=
      hc fun p hp => by rw [hf0 hL0 hp, zero_smul]
    have h2 := G.isParallelSymbol_valueSymbol.adjoint.integral_norm_gradient_sq_le
      isDiracSymbol_valueSymbol.adjoint hu hcu (c := fun _ => 0) continuous_const
      fun p => (hK p _).trans_eq (by ring)
    simp only [zero_mul, integral_zero, add_zero] at h2
    have hm : MeasurableSet (Icc (-(2 * L)) (2 * L) ×ˢ (univ : Set N)) :=
      measurableSet_Icc.prod .univ
    have hi : IntegrableOn (fun p => ‖ψ p‖ ^ 2) (Icc (-(2 * L)) (2 * L) ×ˢ univ) μ :=
      hψ.contMDiff_norm_sq.continuous.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)
    have hi' := ((integrable_indicator_iff hm).2 hi).const_mul ((D / L) ^ 2)
    refine h2.trans ((integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hi'
      (ae_of_all _ fun p => ?_)).trans ?_)
    · simp only [sum_adjoint_deriv_smul hψ (h0 p) (hχ L), norm_neg, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      by_cases hp : p ∈ Icc (-(2 * L)) (2 * L) ×ˢ (univ : Set N)
      · rw [indicator_of_mem hp]
        exact mul_le_mul_of_nonneg_right (hd hL0 _) (sq_nonneg _)
      · have h7 : f (p.1 / L) = 0 := hf0 hL0 (le_of_not_ge fun h => hp ⟨abs_le.1 h, mem_univ _⟩)
        have h8 : _root_.deriv (fun t => f (t / L)) p.1 = 0 :=
          IsLocalMin.deriv_eq_zero (.of_forall fun s => h7.trans_le f.nonneg)
        simp [h8, hp]
    · rw [integral_const_mul, integral_indicator hm]
      refine (mul_le_mul_of_nonneg_left (hC L hL) (sq_nonneg _)).trans_eq ?_
      field_simp
  -- the derivatives at bounded times
  have hg : G.values.forms.IsSmooth (G.values.gradient ψ) := MetricBundle.isSmooth_gradient hψ
  funext q
  set R := |q.1| + 1
  have hR : 0 < R := by positivity
  have hs : G.values.forms.IsSmooth fun p => f (p.1 / R) • G.values.gradient ψ p := hg.smul (hχ' R)
  have hsc : HasCompactSupport fun p : ℝ × N => f (p.1 / R) • G.values.gradient ψ p :=
    hc fun p hp => by rw [hf0 hR hp, zero_smul]
  have h2 {L : ℝ} (hL : 2 * R + 1 ≤ L) :
      ∫ p, ‖f (p.1 / R) • G.values.gradient ψ p‖ ^ 2 ∂μ ≤ D ^ 2 * C / L := by
    have hL0 : 0 < L := by linarith
    have hu : G.values.IsSmooth fun q => f (q.1 / L) • ψ q := hψ.smul (hχ' L)
    refine le_trans (integral_mono ((hs.memLp 2 hsc).integrable_norm_pow two_ne_zero)
      (((MetricBundle.isSmooth_gradient hu).memLp 2 (MetricBundle.hasCompactSupport_gradient
        (hc fun p hp => by rw [hf0 hL0 hp, zero_smul]))).integrable_norm_pow two_ne_zero)
      fun p => ?_) (h1 (by linarith))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rcases le_or_gt (2 * R) |p.1| with hp | hp
    · rw [hf0 hR hp, zero_smul, norm_zero]
      exact norm_nonneg _
    · have h3 : (fun q : ℝ × N => f (q.1 / L) • ψ q) =ᶠ[𝓝 p] ψ := by
        filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
          (show |p.1| < L by linarith)] with q hq
        rw [hf1 hL0 (le_of_lt hq), one_smul]
      have h4 : G.values.gradient (fun q => f (q.1 / L) • ψ q) p = G.values.gradient ψ p :=
        PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq h3 i
      rw [h4, norm_smul, Real.norm_of_nonneg f.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) f.le_one
  have h3 : ∫ p, ‖f (p.1 / R) • G.values.gradient ψ p‖ ^ 2 ∂μ = 0 :=
    le_antisymm (ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id)
      ((eventually_ge_atTop (2 * R + 1)).mono fun L => h2)) (integral_nonneg fun _ => sq_nonneg _)
  have h4 := congrFun ((hs.contMDiff_norm_sq.continuous.ae_eq_iff_eq μ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((hs.memLp 2 hsc).integrable_norm_pow two_ne_zero)).1 h3)) q
  rw [hf1 hR (le_add_of_nonneg_right zero_le_one), one_smul] at h4
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)

end FurtherProofs.Orbifold
