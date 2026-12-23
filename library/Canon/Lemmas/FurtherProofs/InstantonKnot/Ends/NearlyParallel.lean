/-
Sections of small eigenvalue of the Laplacian on a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ClosedBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.MeanValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Kato

/-!
# Nearly parallel sections

An eigensection of the covariant Laplacian with small eigenvalue has no zeros, and its derivative is
small compared with its length.  How small the eigenvalue must be depends only on a bound for the
curvature.  This uses that one-forms are bounded by their divergence and their exterior derivative.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasFormBound`: the bound for one-forms.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_hasFormBound`: closed three-manifolds.
* `FurtherProofs.InstantonKnot.MetricBundle.integral_norm_sq_gradient`: the Dirichlet integral of
  an eigensection.
* `FurtherProofs.InstantonKnot.MetricFrame.HasFormBound.exists_norm_gradient_le`: small
  eigenvalues.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ}

/-- **Bounds for one-forms.**  One-forms with values in a bundle are bounded by their norms in `L²`,
up to a small multiple of a bound for them, for their divergence and for their exterior derivative.
Apart from the constant `C` this only depends on a bound `K` for the curvature of the bundle. -/
def MetricFrame.HasFormBound (T : MetricFrame I N n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (C : ℝ) : Prop :=
  ∀ (F : MetricBundle T V) (a : N → PiLp 2 fun _ : Fin n => V) (r K m : ℝ), F.forms.IsSmooth a →
    0 < r → r ≤ 1 → (∀ i j x, ‖F.curvatureMap i j x‖ ≤ K) →
    (∀ x, ‖a x‖ ≤ m ∧ ‖F.divergence a x‖ ≤ m ∧ ∀ i j, ‖F.extDeriv a i j x‖ ≤ m) →
      ∀ x, ‖a x‖ ≤ C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ * √(∫ x, ‖a x‖ ^ 2 ∂T.volume))

variable [I.Boundaryless] [T2Space N] [CompactSpace N]

section Three

variable {V : Type*} [NormedAddCommGroup V]

private theorem norm_le_of_forall {v : PiLp 2 fun _ : Fin 3 => V} {m : ℝ} (h : ∀ i, ‖v i‖ ≤ m) :
    ‖v‖ ≤ 2 * m := by
  have h0 := (norm_nonneg _).trans (h 0)
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h 0) 2, pow_le_pow_left₀ (norm_nonneg _) (h 1) 2,
    pow_le_pow_left₀ (norm_nonneg _) (h 2) 2]

private theorem norm_toLp_le {W : Type*} [NormedAddCommGroup W] (v : V) (w : W) :
    ‖(WithLp.toLp 2 (v, w) : WithLp 2 (V × W))‖ ≤ ‖v‖ + ‖w‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]⟩

/-- **Closed three-manifolds** have bounds for one-forms. -/
theorem MetricFrame.exists_hasFormBound (T : MetricFrame I N 3) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ∃ C, 0 < C ∧ T.HasFormBound V C := by
  obtain ⟨C, hC, h⟩ := MetricBundle.exists_norm_le_of_hessianSymbol T V
  refine ⟨3 * C, by positivity, fun F a r K m ha hr hr1 hK hm x => ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x).1
  have h1 := h F (fun x => WithLp.toLp 2 ((0 : N → V) x, a x)) r K (3 * m)
    (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha⟩) hr hr1 hK (fun x => ⟨?_, ?_⟩) x
  · simp only [Pi.zero_apply, WithLp.norm_toLp_snd] at h1
    have h2 : 0 ≤ (r ^ 2)⁻¹ * √(∫ x, ‖a x‖ ^ 2 ∂T.volume) := by positivity
    refine h1.trans ?_
    rw [mul_comm 3 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  · rw [Pi.zero_apply, WithLp.norm_toLp_snd]
    linarith [(hm x).1]
  · rw [MetricBundle.sum_hessianSymbol_deriv (MetricBundle.isSmooth_zero.isDiffAt x)
      (ha.isDiffAt x), MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp), sub_zero]
    refine (norm_toLp_le _ _).trans ?_
    linarith [(hm x).2.1, norm_le_of_forall (v := F.curl a x) fun i => (hm x).2.2 (i + 1) (i + 2)]

end Three

/-- Small positive numbers with a small image. -/
private theorem exists_pos_lt {g : ℝ → ℝ} (hg : ContinuousAt g 0) (h0 : g 0 = 0) {δ b : ℝ}
    (hδ : 0 < δ) (hb : 0 < b) : ∃ t, 0 < t ∧ t ≤ b ∧ g t < δ := by
  have h1 : ∀ᶠ t in 𝓝[>] 0, g t < δ :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (h0.trans_lt hδ)
  obtain ⟨t, ht, ht1⟩ := (h1.and (Ioc_mem_nhdsGT hb)).exists
  exact ⟨t, ht1.1, ht1.2, ht⟩

variable {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The Dirichlet integral of an eigensection of the Laplacian. -/
theorem MetricBundle.integral_norm_sq_gradient {F : MetricBundle T V} {f : N → V} {μ : ℝ}
    (hf : F.IsSmooth f) (h1 : ∫ x, ‖f x‖ ^ 2 ∂T.volume = 1)
    (hμ : ∀ x, F.divergence (F.gradient f) x = -(μ • f x)) :
    ∫ x, ‖F.gradient f x‖ ^ 2 ∂T.volume = μ := by
  have h2 := F.integral_inner_divergence hf (isSmooth_gradient hf)
    (.inl (HasCompactSupport.of_compactSpace f))
  simp only [hμ, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    integral_neg, integral_const_mul, h1, mul_one, neg_inj] at h2
  exact h2.symm

/-- **Eigensections with small eigenvalue are nearly parallel.** -/
theorem MetricFrame.HasFormBound.exists_norm_gradient_le [ConnectedSpace N] {C : ℝ} (hC : 0 < C)
    (hT : T.HasFormBound V C) (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ε > 0,
      ∀ (F : MetricBundle T V) (f : N → V) (μ : ℝ), F.IsSmooth f →
        (∀ i j x, ‖F.curvatureMap i j x‖ ≤ K) → ∫ x, ‖f x‖ ^ 2 ∂T.volume = 1 →
          (∀ x, F.divergence (F.gradient f) x = -(μ • f x)) → μ ≤ ε →
            ∀ x, f x ≠ 0 ∧ ‖F.gradient f x‖ ≤ η * ‖f x‖ := by
  obtain ⟨D, hD, hmv⟩ := T.exists_abs_sub_le
  -- the derivative is at most `β` times the supremum of the section
  set β := min (η / 2) (4 * (D + 1))⁻¹
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  obtain ⟨r, hr, hr1, hrK⟩ := exists_pos_lt (g := fun r => C * ((r + r ^ 2 * |K|) * (1 + |K|)))
    (δ := min 1 β / 4) (by fun_prop) (by simp) (by positivity) one_pos
  have hvol : 0 < T.volume.real univ := measureReal_univ_pos
  set w := √(T.volume.real univ)⁻¹
  have hw : 0 < w := by positivity
  obtain ⟨ε, hε, hε1, hεr⟩ := exists_pos_lt (g := fun t => C * ((r ^ 2)⁻¹ * √t)) (δ := β / 4 * w)
    (by fun_prop) (by simp) (by positivity) one_pos
  refine ⟨ε, hε, fun F f μ hf hK h1 hμ hμε => ?_⟩
  have hg := MetricBundle.isSmooth_gradient hf
  have hint := MetricBundle.integral_norm_sq_gradient hf h1 hμ
  have hμ0 : 0 ≤ μ := hint ▸ integral_nonneg fun x => by positivity
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous_norm.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuous_norm.continuousOn
  set S := ‖f x₀‖
  set G := ‖F.gradient f x₁‖
  have hS (x : N) : ‖f x‖ ≤ S := hx₀ (mem_univ x)
  have hG (x : N) : ‖F.gradient f x‖ ≤ G := hx₁ (mem_univ x)
  have hS0 : 0 ≤ S := norm_nonneg _
  have hG0 : 0 ≤ G := norm_nonneg _
  have hwS : w ≤ S := by
    refine Real.sqrt_le_iff.2 ⟨hS0, (inv_le_iff_one_le_mul₀' hvol).2 ?_⟩
    have h2 : Integrable (fun x => ‖f x‖ ^ 2) T.volume :=
      (hf.continuous_norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h3 := integral_mono h2 (integrable_const (S ^ 2))
      fun x => pow_le_pow_left₀ (norm_nonneg _) (hS x) 2
    rwa [h1, integral_const, smul_eq_mul] at h3
  have hGS : G ≤ β * S := by
    have hKS : 0 ≤ |K| * S := by positivity
    have h2 := hT F _ r |K| (G + (1 + |K|) * S) hg hr hr1
      (fun i j x => (hK i j x).trans (le_abs_self K)) (fun x => ⟨?_, ?_, fun i j => ?_⟩) x₁
    · rw [hint] at h2
      have h3 : C * ((r ^ 2)⁻¹ * √μ) ≤ C * ((r ^ 2)⁻¹ * √ε) := by gcongr
      have h4 : C * (r + r ^ 2 * |K|) ≤ C * ((r + r ^ 2 * |K|) * (1 + |K|)) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg K])
      have h5 := min_le_left 1 β
      have h6 := min_le_right 1 β
      nlinarith
    · linarith [hG x]
    · rw [hμ, norm_neg, norm_smul, Real.norm_of_nonneg hμ0]
      linarith [mul_le_of_le_one_left (norm_nonneg (f x)) (hμε.trans hε1), hS x]
    · rw [F.extDeriv_gradient (hf.isSmoothAt x)]
      have h3 := (F.curvatureMap i j x).le_of_opNorm_le ((hK i j x).trans (le_abs_self K)) (f x)
      linarith [mul_le_mul_of_nonneg_left (hS x) (abs_nonneg K)]
  have hφ (x : N) : |‖f x₀‖ ^ 2 - ‖f x‖ ^ 2| ≤ D * (2 * S * G) := by
    refine hmv _ _ (hf.contMDiff_norm_sq.mdifferentiable (by simp)) (fun x => ?_) x₀ x
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (hS x) zero_le_two) (hG x)
      (norm_nonneg _) (by positivity))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((hf.abs_frameDeriv_norm_sq_le
      (g := fun i x => ‖F.deriv i f x‖) (fun i x => ?_) i x).trans_eq (by rw [abs_norm]; rfl)) 2
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [abs_norm])
  intro x
  have hx : S / 2 ≤ ‖f x‖ := by
    have h2 : D * (2 * S * G) ≤ S ^ 2 / 2 := by
      have h3 : 4 * (D + 1) * β ≤ 1 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity))
      have h4 := mul_le_mul_of_nonneg_left hGS (by positivity : 0 ≤ D * (2 * S))
      nlinarith [mul_nonneg hS0 hS0, mul_nonneg (mul_nonneg hS0 hS0) hβ.le]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    nlinarith [(abs_le.1 (hφ x)).2]
  have hS1 : 0 < S := hw.trans_le hwS
  refine ⟨norm_pos_iff.1 (by linarith), (hG x).trans (hGS.trans ?_)⟩
  have h2 := min_le_left (η / 2) (4 * (D + 1))⁻¹
  nlinarith

end FurtherProofs.InstantonKnot
