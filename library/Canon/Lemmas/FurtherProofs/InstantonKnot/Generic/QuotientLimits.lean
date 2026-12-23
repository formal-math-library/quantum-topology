/-
Limits of quotients of differences of critical connections.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CriticalLimits

/-!
# Limits of quotients

Let connections of a marked bundle differ from `B` by `δ` times forms that are bounded with all
derivatives, with `δ` tending to zero.  After automorphisms a subsequence of the quotients tends to
a coclosed form.  If the connections are critical for sums of given cylinder functions, the limit
solves the linearised equation, with the limit of the quotients of the coefficients.

## Main results

* `FurtherProofs.InstantonKnot.exists_coclosed_quotient`: the coclosed limit.
* `FurtherProofs.InstantonKnot.linearised_combination`: the linearised equation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb GaugeAnalysis SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Coclosed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}
  {U w : Set M} {s : Finset (Patch A)}

omit [T2Space M] in
/-- **Coclosed limits.**  Let connections differ from `B` by `δ` times forms bounded with all
derivatives, with `δ` tending to zero, and let the one-forms split off the covariant derivative of a
section from a coclosed part.  Then after automorphisms a subsequence of the quotients tends to a
coclosed form. -/
theorem exists_coclosed_quotient (g : BifoldMetric A) (L : SpinLift P (U \ (∅ ∪ w)))
    (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) {B : FrameOneForm A}
    (hB : P.IsConnection B)
    (hsplit : ∀ b, P.IsOneForm b → ∃ γ, P.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i,
      covAdjoint g B (fun i x μ => b i x μ - covDeriv B γ i x μ) i x = 0)
    {B' : ℕ → FrameOneForm A} (hB' : ∀ n, P.IsConnection (B' n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hbd : ∀ a ∈ s, ∀ μ k, IsBoundedFamily k
      (fun n x => (δ n)⁻¹ • (a.pullForm (B' n) μ x - a.pullForm B μ x)) (cube 3 (3 / 4))) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → FrameZeroForm A) (b : FrameOneForm A), StrictMono φ ∧
      (∀ n, P.IsBundleIso P (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n)) ∧ P.IsOneForm b ∧
      (∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0) ∧ ∀ i μ, ∀ x ∈ A.domain i,
        TendstoNear atTop (fun n y => ((δ (φ n))⁻¹ •
          (Marking.carriedForm (τ n) (B' (φ n)) - B)) i y μ) (fun y => b i y μ) x := by
  set b : ℕ → FrameOneForm A := fun n => (δ n)⁻¹ • (B' n - B) with hbdef
  have hb : ∀ n, P.IsOneForm (b n) := fun n => isOneForm_smul _ (isOneForm_sub (hB' n) hB)
  obtain ⟨φ, α, hφ, hα⟩ := exists_subseq_tendstoNear_finite (σ := s × Fin 3)
    (U := fun _ => cube 3 (3 / 4)) (fun _ => isOpen_cube _)
    (fun e n => e.1.1.pullForm (b n) e.2) fun e x hx k => by
      refine ⟨_, (isOpen_cube _).mem_nhds hx, (hbd e.1.1 e.1.2 e.2 k).congr fun n y _ => ?_⟩
      rw [Patch.pullForm_smul, Patch.pullForm_sub]
  have hC : ∀ n, P.IsConnection (B + b (φ n)) := fun n => isConnection_add hB (hb _)
  have hpatch : ∀ a ∈ s, ∃ G : Fin 3 → Coord 3 → End3, ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => a.pullForm (B + b (φ n)) μ) (G μ) x := fun a ha => by
    refine ⟨fun μ y => a.pullForm B μ y + α (⟨a, ha⟩, μ) y, fun μ x hx =>
      (tendstoNear_add (tendstoNear_const a.isOpen_source (a.cube_subset (by norm_num) hx)
        (a.contDiffOn_pullForm hB μ)) (hα (⟨a, ha⟩, μ) x hx)).congr univ_mem
          (Eventually.of_forall fun n y _ => a.pullForm_add _ _ μ y) fun _ _ => rfl⟩
  obtain ⟨B₁, hB₁, hnear⟩ := exists_connection_limit hC fun i μ x hx =>
    exists_tendstoNear_component hs hC hpatch i μ hx
  obtain ⟨γ, hγ, hγc⟩ := hsplit (B₁ - B) (isOneForm_sub hB₁ hB)
  -- the limit made coclosed
  set c₀ : FrameOneForm A :=
    B₁ - B + (-1 : ℝ) • fun i => (A.domain i).indicator (covDeriv B γ i)
  have hc₀ : P.IsOneForm c₀ := isOneForm_add (isOneForm_sub hB₁ hB)
    (isOneForm_smul _ (isOneForm_covDeriv hB hγ))
  have hc₀x : ∀ i, ∀ y ∈ A.domain i,
      c₀ i y = fun μ => (B₁ - B) i y μ - covDeriv B γ i y μ := fun i y hy => by
    funext μ
    simp [c₀, indicator_of_mem hy, sub_eq_add_neg]
  have ht0 : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := hδ0.comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_norm_gaugeTurn_sub_one_lt
    (s := s) (fun p _ => hs p) hγ ht0)
  set σ : ℕ → ℕ := fun n => φ (N + n)
  set τ : ℕ → FrameZeroForm A := fun n => gaugeTurn γ (δ (σ n))
  refine ⟨σ, τ, c₀, fun m n h => hφ (Nat.add_lt_add_left h N), fun n =>
    ⟨isBundleIso_gaugeTurn hγ _, isCompatible_of_near_one (isBundleIso_gaugeTurn hγ _)
      (hN _ (Nat.le_add_right _ _)) L _⟩, hc₀, fun i x hx => ?_, fun i μ x hx => ?_⟩
  · rw [covAdjoint_congr g B (b' := fun i x μ => (B₁ - B) i x μ - covDeriv B γ i x μ)
      (eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (hc₀x i)), hγc i x hx]
  · have hlim : ∀ ν, TendstoNear atTop
        (fun n y => (δ (σ n))⁻¹ • (B' (σ n) i y ν - B i y ν))
        (fun y => (B₁ - B) i y ν) x := fun ν => by
      refine (tendstoNear_sub ((hnear i ν x hx).comp_tendsto
        (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
        (Eventually.of_forall fun _ => rfl))
        (tendstoNear_const (A.isOpen_domain i) hx (hB.1 i ν))).congr univ_mem
        (Eventually.of_forall fun n y _ => ?_) fun y _ => rfl
      simp [b, σ, smul_sub]
    exact (tendstoNear_carried_quotient (b₀ := B₁ - B) hB hγ (fun n => (hδ (σ n)).ne')
      (ht0.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)) hx hlim μ).congr
        ((A.isOpen_domain i).mem_nhds hx) (Eventually.of_forall fun n y _ => rfl)
        fun y hy => congrFun (hc₀x i y hy) μ

end Coclosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {s : Finset (Patch A)}
  {U w : Set M} (g : BifoldMetric A) (L : SpinLift P (U \ (∅ ∪ w)))
  (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) {ι : Type*} {l : Filter ι}
  {B b₀ : FrameOneForm A} {b : ι → FrameOneForm A} (hb₀ : P.IsOneForm b₀)
  (hb : ∀ n, P.IsOneForm (b n)) {δ : ι → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ l (𝓝 0))
  (hnear : ∀ i μ, ∀ x ∈ A.domain i, TendstoNear l (fun n y => b n i y μ) (fun y => b₀ i y μ) x)
  {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3)

include hs hb₀ hb hδ hδ0 hnear hx

/-- **Difference quotients of the gradient** along converging directions. -/
theorem tendsto_gradient_slope (π : Perturbation A U w) (hB : P.IsConnection B) :
    Tendsto (fun n => (δ n)⁻¹ • (π.gradient g L (B + δ n • b n) i x μ - π.gradient g L B i x μ)) l
      (𝓝 (π.gradientDeriv g L B b₀ i x μ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_isFrameBound_gradient_sub (g := g) hs π L
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le hs P hx
  have hline : ∀ {b : FrameOneForm A} (t : ℝ), P.IsOneForm b → P.IsConnection (B + t • b) :=
    fun t hb => isConnection_add hB (isOneForm_smul t hb)
  have h1 : Tendsto (fun n => (δ n)⁻¹ • (π.gradient g L (B + δ n • b n) i x μ -
      π.gradient g L (B + δ n • b₀) i x μ)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set η := ε / (C * K + 1)
    have hη : 0 < η := by positivity
    filter_upwards [eventually_isFrameBound_of_tendstoNear (s := s) hnear hη] with n hn
    have h2 := hC _ _ (isOneForm_sub_of_isOneForm (isOneForm_gradient π g L (hline (δ n) (hb n)))
      (isOneForm_gradient π g L (hline (δ n) hb₀))) (by have := hδ n; positivity)
        (hK _ _ (δ n * η) (hline (δ n) hb₀) (hline (δ n) (hb n)) (by have := hδ n; positivity)
          fun a ha y hy ν => by
            rw [add_sub_add_left_eq_sub, ← smul_sub]
            simpa [norm_smul, abs_of_pos (hδ n)] using
              mul_le_mul_of_nonneg_left (hn a ha y hy ν) (hδ n).le) μ
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (hδ n).le,
      inv_mul_lt_iff₀ (hδ n)]
    refine h2.trans_lt ?_
    have h3 : (C * K + 1) * η = ε := mul_div_cancel₀ _ (by positivity)
    have h4 := mul_pos (hδ n) hη
    nlinarith [hδ n]
  set f : ℝ → End3 := fun r => π.gradient g L (B + r • b₀) i x μ
  have hf : HasDerivAt f (π.gradientDeriv g L B b₀ i x μ) 0 :=
    (differentiableAt_gradient_line g π P L B b₀ hB hb₀ i x hx μ).hasDerivAt
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 hf).comp
    (tendsto_nhdsWithin_iff.2 ⟨hδ0, Eventually.of_forall fun n => (hδ n).ne'⟩)
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, f, zero_add, zero_smul, add_zero]
  rw [← smul_add, sub_add_sub_cancel]

/-- **The linearised equation at a limit** of critical connections of combinations. -/
theorem linearised_combination [NeBot l] {N : ℕ} (D : Fin N → CylinderDatum A U w)
    {c : ι → Fin N → ℝ} {c₀ m : Fin N → ℝ} (hc : Tendsto c l (𝓝 c₀))
    (hm : Tendsto (fun n => (δ n)⁻¹ • (c n - c₀)) l (𝓝 m))
    (hB : B ∈ criticalForms g (combination D c₀) L)
    (hcrit : ∀ n, B + δ n • b n ∈ criticalForms g (combination D (c n)) L) :
    starTwo g (covCurl B b₀) i x μ + (combination D c₀).gradientDeriv g L B b₀ i x μ +
      ∑ j, m j • Perturbation.gradient [(1, D j)] g L B i x μ = 0 := by
  set V : Fin N → FrameOneForm A → End3 := fun j B =>
    Perturbation.gradient [(1, D j)] g L B i x μ with hV
  have hdiff : ∀ {b : FrameOneForm A}, (∀ i μ, ContDiffOn ℝ ∞ (fun y => b i y μ) (A.domain i)) →
      ∀ d, DifferentiableAt ℝ (fun y => b i y d) x := fun hb d =>
    ((hb i d).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have key : ∀ {B : FrameOneForm A} (c : Fin N → ℝ), B ∈ criticalForms g (combination D c) L →
      starTwo g (curvature B) i x μ + ∑ j, c j • V j B = 0 := fun {B} c hB => by
    have h := congrFun (hB.2 i x hx) μ
    simpa [vectorField, gradient_combination g L D c hB.1, Finset.sum_apply, V] using h
  set q : ι → FrameTwoForm A := fun n j y d e => b n j y d * b n j y e - b n j y e * b n j y d
  have hF : ∀ n, starTwo g (curvature (B + δ n • b n)) i x μ = starTwo g (curvature B) i x μ +
      δ n • (starTwo g (covCurl B (b n)) i x μ + δ n • starTwo g (q n) i x μ) := fun n => by
    simp only [starTwo, curvature_line (hdiff hB.1.1) (hdiff (hb n).1), q, Finset.smul_sum,
      ← Finset.sum_add_distrib, smul_add, smul_smul, pow_two]
    refine Finset.sum_congr rfl fun d _ => ?_
    match_scalars <;> ring
  have hq : Tendsto (fun n => δ n • starTwo g (q n) i x μ) l (𝓝 0) := by
    have hv := fun ν => (hnear i ν x hx).tendsto_apply
    have := hδ0.smul ((tendsto_finsetSum Finset.univ fun d _ =>
      (((hv (d + 1)).mul (hv (d + 2))).sub ((hv (d + 2)).mul (hv (d + 1)))).const_smul
        (g.gram i x μ d)).const_smul (Real.sqrt (g.gram i x).det)⁻¹)
    simpa only [zero_smul, q, starTwo] using this
  have hcurl := (tendsto_starTwo_covCurl g B (fun d => hnear i d x hx) μ).add hq
  have hslope := tendsto_finsetSum Finset.univ fun j _ => (tendsto_pi_nhds.1 hc j).smul
    (tendsto_gradient_slope g L hs hb₀ hb hδ hδ0 hnear hx μ [(1, D j)] hB.1)
  have hcoef := tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_pi_nhds.1 hm j).smul_const (V j B)
  rw [gradientDeriv_combination g L D c₀ hB.1 hb₀ hx]
  have hlim := (hcurl.add hslope).add hcoef
  rw [add_zero] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ?_)
  have h1 := key _ (hcrit n)
  have h0 := key _ hB
  rw [hF] at h1
  have h2 : δ n • (starTwo g (covCurl B (b n)) i x μ + δ n • starTwo g (q n) i x μ) +
      (∑ j, c n j • V j (B + δ n • b n) - ∑ j, c₀ j • V j B) = 0 := by
    rw [← sub_eq_zero.2 (h1.trans h0.symm)]
    abel
  have h3 : ∑ j, c n j • V j (B + δ n • b n) - ∑ j, c₀ j • V j B =
      δ n • (∑ j, c n j • (δ n)⁻¹ • (V j (B + δ n • b n) - V j B) +
        ∑ j, ((δ n)⁻¹ • (c n - c₀)) j • V j B) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_add, smul_comm (c n j),
      smul_smul, mul_inv_cancel_left₀ (hδ n).ne', sub_smul, smul_sub]
    abel
  rw [h3, ← smul_add, ← add_assoc] at h2
  exact ((smul_eq_zero.1 h2).resolve_left (hδ n).ne').symm

end FurtherProofs.InstantonKnot

end
