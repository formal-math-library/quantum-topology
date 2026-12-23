/-
Near a non-degenerate critical connection the critical ones differ, after gauge, by little.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimit
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationGauge
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationRegular
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation

/-!
# The linearised equation at a limit of critical connections

If critical connections differ from the critical connection `B` by `δ c_n` with `δ → 0` and `c_n`
converging to `c` with all derivatives, then `c` solves the linearised equation
`*d_B c + DV(c) = 0`.  For a limit of quotients that are bounded with all derivatives, automorphisms
along a section make `c` coclosed as well, so it vanishes at a non-degenerate `B`: after gauge the
connections differ from `B` by `o(δ)`.

## Main results

* `GaugeAnalysis.linearised_eq_zero_of_tendsto`: the linearised equation.
* `GaugeAnalysis.exists_patchBound_le_of_quotient`: after gauge the differences are `o(δ)`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {Q : BifoldBundle A}

/-- The formal adjoint of the covariant derivative depends on the germ of the form. -/
theorem covAdjoint_congr (g : BifoldMetric A) (B : FrameOneForm A) {b b' : FrameOneForm A}
    {i : A.Index} {x : Coord 3} (h : ∀ᶠ y in 𝓝 x, b i y = b' i y) :
    covAdjoint g B b i x = covAdjoint g B b' i x := by
  have he : ∀ μ, raised g b i μ =ᶠ[𝓝 x] raised g b' i μ := fun μ =>
    h.mono fun y hy => by simp only [raised, hy]
  simp only [covAdjoint, pderiv]
  congr 2
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [(he μ).fderiv_eq, (he μ).eq_of_nhds]

/-- The Hodge star of the covariant curl is continuous in one derivative of the form. -/
theorem tendsto_starTwo_covCurl (g : BifoldMetric A) (B : FrameOneForm A) {ι : Type*}
    {l : Filter ι} {c : ι → FrameOneForm A} {c₀ : FrameOneForm A} {i : A.Index} {x : Coord 3}
    (h : ∀ μ, TendstoNear l (fun n y => c n i y μ) (fun y => c₀ i y μ) x) (μ : Fin 3) :
    Tendsto (fun n => starTwo g (covCurl B (c n)) i x μ) l
      (𝓝 (starTwo g (covCurl B c₀) i x μ)) := by
  have hv := fun ν => (h ν).tendsto_apply
  have hd : ∀ ν d, Tendsto (fun n => pderiv d (fun y => c n i y ν) x) l
      (𝓝 (pderiv d (fun y => c₀ i y ν) x)) := fun ν d =>
    (tendstoNear_fderiv_apply (h ν) (EuclideanSpace.single d (1 : ℝ))).tendsto_apply
  exact (tendsto_finsetSum _ fun d _ => ((((hd _ _).sub (hd _ _)).add
    (((hv _).const_mul _).sub ((hv _).mul_const _))).sub
      (((hv _).const_mul _).sub ((hv _).mul_const _))).const_smul (g.gram i x μ d)).const_smul _

/-- **The linearised equation at a limit.**  If `B + δ_n c_n` are critical, `δ_n` tends to zero
and `c_n` tends to `c₀` with all derivatives, then `*d_B c₀ + DV(c₀)` vanishes. -/
theorem linearised_eq_zero_of_tendsto {g : BifoldMetric A} {π : Perturbation A U w}
    {s : Set (Patch A)} (hs : s.Finite)
    (hcov : ∀ p, p ∉ S → ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation g π s) {L : SpinLift Q (U \ (S ∪ w))} {B c₀ : FrameOneForm A}
    (hB : B ∈ criticalForms g π L) (hc₀ : Q.IsOneForm c₀) {c : ℕ → FrameOneForm A}
    (hc : ∀ n, Q.IsOneForm (c n)) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hcrit : ∀ n, B + δ n • c n ∈ criticalForms g π L)
    (hnear : ∀ i μ, ∀ x ∈ A.domain i,
      TendstoNear atTop (fun n y => c n i y μ) (fun y => c₀ i y μ) x)
    {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) (μ : Fin 3) :
    starTwo g (covCurl B c₀) i x μ + π.gradientDeriv g L B c₀ i x μ = 0 := by
  -- a subsequence along which the forms on the patches converge at the rate `1 / (t + 1)`
  obtain ⟨σ, hσ, hrate⟩ := extraction_forall_of_eventually
    (P := fun t n => ∀ a ∈ s, ∀ ν, ∀ y ∈ cube 3 1,
      dist (a.pullForm c₀ ν y) (a.pullForm (c n) ν y) < 1 / ((t : ℝ) + 1)) fun t =>
    (hs.eventually_all).2 fun a ha => eventually_all.2 fun ν =>
      Metric.tendstoUniformlyOn_iff.1
        (a.tendstoUniformlyOn_pullForm (fun d y hy => hnear a.index d y hy) ν) _ (by positivity)
  set k : ℕ → ℝ := fun t => ((t : ℝ) + 1) * (δ (σ t))⁻¹
  have hk : ∀ t, 0 < k t := fun t => mul_pos (by positivity) (inv_pos.2 (hδ _))
  have hC : ∀ t, Q.IsConnection (B + δ (σ t) • c₀) := fun t =>
    isConnection_add hB.1 (isOneForm_smul _ hc₀)
  have hlip := h.lipschitz (fun _ => Q) (fun _ => L) (fun t => B + δ (σ t) • c₀)
    (fun t => B + δ (σ t) • c (σ t)) k hC (fun t => (hcrit _).1) fun a ha ν r hr =>
      IsBoundedFamily.of_norm_le (isOpen_cube r)
        (fun t => ((((a.contDiffOn_pullForm (hcrit (σ t)).1 ν).sub
          (a.contDiffOn_pullForm (hC t) ν)).const_smul (k t)).mono (a.cube_subset hr.le)))
        (C := 1) fun t y hy => by
          rw [← a.pullForm_sub, add_sub_add_left_eq_sub, ← smul_sub, a.pullForm_smul,
            a.pullForm_sub, smul_smul, norm_smul, Real.norm_eq_abs,
            show k t * δ (σ t) = (t : ℝ) + 1 from inv_mul_cancel_right₀ (hδ _).ne' _,
            abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1), ← dist_eq_norm, dist_comm]
          have := hrate t a ha ν y (cube_mono hr.le hy)
          rw [mul_comm, ← le_div_iff₀ (by positivity)]
          exact this.le
  -- the gradients at the two sequences differ by `o(δ)` at the point
  obtain ⟨a, ha, z, hz, hzp⟩ := hcov (A.chart i x) fun e => (A.chart_mem_iff i x hx.1).1 e hx.2
  have hzs : z ∈ a.source := a.cube_subset (by norm_num) hz
  obtain ⟨V, ψ, hψ, hxV, hψx, -⟩ := exists_lift_regular hx (a.mapsTo hzs).1 hzp.symm
  set D : ℕ → FrameOneForm A := fun t => (δ (σ t))⁻¹ •
    (π.gradient g L (B + δ (σ t) • c (σ t)) + (-1 : ℝ) • π.gradient g L (B + δ (σ t) • c₀))
  have hD : ∀ t, Q.IsOneForm (D t) := fun t => isOneForm_smul _ (isOneForm_add
    (h.isGradient Q L _ (hcrit _).1).1 (isOneForm_smul _ (h.isGradient Q L _ (hC t)).1))
  have hDa : ∀ d, Tendsto (fun t => D t a.index (a.toFun z) d) atTop (𝓝 0) := fun d => by
    obtain ⟨C, -, hCb⟩ := (hlip a ha d (1 / 2) (by norm_num)).exists_norm_le
    refine squeeze_zero_norm (fun t => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    have := hCb t z hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hk t), mul_assoc] at this
    simp only [D, Pi.smul_apply, neg_smul, one_smul, ← sub_eq_add_neg]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ _).le, ← div_eq_mul_inv C,
      le_div_iff₀ (by positivity), mul_comm]
    exact this
  have hDx : Tendsto (fun t => D t i x μ) atTop (𝓝 0) := by
    rw [← hψx] at hDa
    have hlim := (((tendsto_finsetSum Finset.univ fun ν _ =>
      (hDa ν).const_smul (jacobian ψ x ν μ)).const_mul
        (star (Q.transition i a.index x (ψ x)))).mul_const (Q.transition i a.index x (ψ x)))
    simp only [smul_zero, Finset.sum_const_zero, mul_zero, zero_mul] at hlim
    exact hlim.congr fun t => (oneForm_lift_eq (hD t) hψ hxV hx μ).symm
  -- the difference quotients of the gradient tend to its derivative
  set f : ℝ → End3 := fun r => π.gradient g L (B + r • c₀) i x μ
  have hf : HasDerivAt f (π.gradientDeriv g L B c₀ i x μ) 0 :=
    (h.differentiableAt Q L B c₀ hB.1 hc₀ i x hx.1 μ).hasDerivAt
  have hf0 : f 0 = π.gradient g L B i x μ := by simp [f]
  have hslope : Tendsto (fun t => (δ (σ t))⁻¹ • (f (δ (σ t)) - π.gradient g L B i x μ)) atTop
      (𝓝 (π.gradientDeriv g L B c₀ i x μ)) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hf).comp
      (tendsto_nhdsWithin_iff.2 ⟨hδ0.comp hσ.tendsto_atTop,
        Eventually.of_forall fun t => (hδ (σ t)).ne'⟩)
    simpa only [Function.comp_def, zero_add, hf0] using this
  have hgrad : Tendsto (fun t => (δ (σ t))⁻¹ •
      (π.gradient g L (B + δ (σ t) • c (σ t)) i x μ - π.gradient g L B i x μ)) atTop
      (𝓝 (π.gradientDeriv g L B c₀ i x μ)) := by
    have := hDx.add hslope
    rw [zero_add] at this
    refine this.congr fun t => ?_
    simp only [D, f, Pi.smul_apply, Pi.sub_apply, neg_smul, one_smul, ← sub_eq_add_neg]
    rw [← smul_add, sub_add_sub_cancel]
  -- the Hodge stars of the curvatures
  have hdiff : ∀ {b : FrameOneForm A}, (∀ i μ, ContDiffOn ℝ ∞ (fun y => b i y μ) (A.domain i)) →
      ∀ d, DifferentiableAt ℝ (fun y => b i y d) x := fun hb d =>
    ((hb i d).contDiffAt ((A.isOpen_domain i).mem_nhds hx.1)).differentiableAt (by simp)
  set q : ℕ → FrameTwoForm A := fun n j y d e => c n j y d * c n j y e - c n j y e * c n j y d
  have hexp : ∀ n, π.gradient g L (B + δ n • c n) i x μ - π.gradient g L B i x μ =
      -(δ n • (starTwo g (covCurl B (c n)) i x μ + δ n • starTwo g (q n) i x μ)) := fun n => by
    have h1 := congrFun ((hcrit n).2 i x hx.1) μ
    have h0 := congrFun (hB.2 i x hx.1) μ
    simp only [vectorField, Pi.add_apply, Pi.zero_apply] at h1 h0
    have h2 : starTwo g (curvature (B + δ n • c n)) i x μ = starTwo g (curvature B) i x μ +
        δ n • (starTwo g (covCurl B (c n)) i x μ + δ n • starTwo g (q n) i x μ) := by
      simp only [starTwo, curvature_line (hdiff hB.1.1) (hdiff (hc n).1), q, Finset.smul_sum,
        ← Finset.sum_add_distrib, smul_add, smul_smul, pow_two]
      refine Finset.sum_congr rfl fun d _ => ?_
      match_scalars <;> ring
    rw [eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h0, h2]
    abel
  have hq : Tendsto (fun n => δ n • starTwo g (q n) i x μ) atTop (𝓝 0) := by
    have hv := fun ν => (hnear i ν x hx.1).tendsto_apply
    have := hδ0.smul ((tendsto_finsetSum Finset.univ fun d _ =>
      (((hv (d + 1)).mul (hv (d + 2))).sub ((hv (d + 2)).mul (hv (d + 1)))).const_smul
        (g.gram i x μ d)).const_smul (Real.sqrt (g.gram i x).det)⁻¹)
    simpa only [zero_smul, q, starTwo] using this
  have hcurl : Tendsto (fun t => (δ (σ t))⁻¹ •
      (π.gradient g L (B + δ (σ t) • c (σ t)) i x μ - π.gradient g L B i x μ)) atTop
      (𝓝 (-starTwo g (covCurl B c₀) i x μ)) := by
    have := ((tendsto_starTwo_covCurl g B (fun d => hnear i d x hx.1) μ).add hq).neg
    rw [add_zero] at this
    refine (this.comp hσ.tendsto_atTop).congr fun t => ?_
    rw [hexp, smul_neg, inv_smul_smul₀ (hδ _).ne']
    rfl
  rw [tendsto_nhds_unique hgrad hcurl, add_neg_cancel]

variable [T2Space M] [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)} {Q : BifoldBundle A}

/-- **After gauge the differences are `o(δ)`.**  Let critical connections differ from the
non-degenerate critical connection `B` by `δ` times forms bounded with all derivatives, with `δ`
tending to zero, and let the one-forms split off the covariant derivative of a section from a
coclosed part.  Then some of them are carried by compatible automorphisms to connections that
differ from `B` by at most `ε δ` on the patches. -/
theorem exists_patchBound_le_of_quotient {g : BifoldMetric A} {π : Perturbation A U w}
    {s : Set (Patch A)} (hs : s.Finite)
    (hcov : ∀ p, p ∉ (∅ : Set M) → ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (h : IsTamePerturbation g π s) {L : SpinLift Q (U \ (∅ ∪ w))} {B : FrameOneForm A}
    (hB : B ∈ criticalForms g π L) (hnd : IsNondegenerate g π L B)
    (hsplit : ∀ b, Q.IsOneForm b → ∃ γ, Q.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i,
      covAdjoint g B (fun i x μ => b i x μ - covDeriv B γ i x μ) i x = 0)
    {B' : ℕ → FrameOneForm A} (hB' : ∀ n, B' n ∈ criticalForms g π L) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hbd : ∀ a ∈ s, ∀ μ k, IsBoundedFamily k
      (fun n x => (δ n)⁻¹ • (a.pullForm (B' n) μ x - a.pullForm B μ x)) (cube 3 (3 / 4)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ τ, Q.IsBundleIso Q τ ∧ L.IsCompatible L (U \ (∅ ∪ w)) τ ∧
      IsPatchBound s (Marking.carriedForm τ (B' n) - B) (ε * δ n) := by
  classical
  set b : ℕ → FrameOneForm A := fun n => (δ n)⁻¹ • (B' n - B) with hbdef
  have hb : ∀ n, Q.IsOneForm (b n) := fun n => isOneForm_smul _ (isOneForm_sub (hB' n).1 hB.1)
  have := hs.to_subtype
  obtain ⟨φ, α, hφ, hα⟩ := exists_subseq_tendstoNear_finite (σ := s × Fin 3)
    (U := fun _ => cube 3 (3 / 4)) (fun _ => isOpen_cube _)
    (fun e n => e.1.1.pullForm (b n) e.2) fun e x hx k => by
      refine ⟨_, (isOpen_cube _).mem_nhds hx, (hbd e.1.1 e.1.2 e.2 k).congr fun n y _ => ?_⟩
      rw [Patch.pullForm_smul, Patch.pullForm_sub]
  have hC : ∀ n, Q.IsConnection (B + b (φ n)) := fun n => isConnection_add hB.1 (hb _)
  have hpatch : ∀ a ∈ hs.toFinset, ∃ G : Fin 3 → Coord 3 → End3, ∀ μ, ∀ x ∈ cube 3 (3 / 4),
      TendstoNear atTop (fun n => a.pullForm (B + b (φ n)) μ) (G μ) x := fun a ha => by
    refine ⟨fun μ y => a.pullForm B μ y + α (⟨a, hs.mem_toFinset.1 ha⟩, μ) y, fun μ x hx =>
      (tendstoNear_add (tendstoNear_const a.isOpen_source (a.cube_subset (by norm_num) hx)
        (a.contDiffOn_pullForm hB.1 μ)) (hα (⟨a, hs.mem_toFinset.1 ha⟩, μ) x hx)).congr univ_mem
          (Eventually.of_forall fun n y _ => a.pullForm_add _ _ μ y) fun _ _ => rfl⟩
  obtain ⟨B₁, hB₁, hnear⟩ := exists_connection_limit hC fun i μ x hx =>
    exists_tendstoNear_component
      (fun p => by simpa using hcov p (notMem_empty p)) hC hpatch i μ hx
  obtain ⟨γ, hγ, hγc⟩ := hsplit (B₁ - B) (isOneForm_sub hB₁ hB.1)
  -- the limit made coclosed
  set c₀ : FrameOneForm A :=
    B₁ - B + (-1 : ℝ) • fun i => (A.domain i).indicator (covDeriv B γ i)
  have hc₀ : Q.IsOneForm c₀ := isOneForm_add (isOneForm_sub hB₁ hB.1)
    (isOneForm_smul _ (isOneForm_covDeriv hB.1 hγ))
  have hc₀x : ∀ i, ∀ y ∈ A.domain i,
      c₀ i y = fun μ => (B₁ - B) i y μ - covDeriv B γ i y μ := fun i y hy => by
    funext μ
    simp [c₀, indicator_of_mem hy, sub_eq_add_neg]
  have ht0 : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := hδ0.comp hφ.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_norm_gaugeTurn_sub_one_lt
    (s := hs.toFinset) (fun p hp => by simpa using hcov p hp) hγ ht0)
  set σ : ℕ → ℕ := fun n => φ (N + n)
  set τ : ℕ → FrameZeroForm A := fun n => gaugeTurn γ (δ (σ n))
  have hτ : ∀ n, Q.IsBundleIso Q (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n) := fun n =>
    ⟨isBundleIso_gaugeTurn hγ _, isCompatible_of_near_one (isBundleIso_gaugeTurn hγ _)
      (hN _ (Nat.le_add_right _ _)) L _⟩
  set c : ℕ → FrameOneForm A := fun n =>
    (δ (σ n))⁻¹ • (Marking.carriedForm (τ n) (B' (σ n)) - B)
  have hcrit : ∀ n, B + δ (σ n) • c n ∈ criticalForms g π L := fun n => by
    rw [smul_inv_smul₀ (hδ _).ne', add_sub_cancel]
    exact mem_criticalSet_carriedForm (hB' _) (hτ n).1 (hτ n).2
  have hcn : ∀ n, Q.IsOneForm (c n) := fun n => isOneForm_smul _
    (isOneForm_sub (mem_criticalSet_carriedForm (hB' _) (hτ n).1 (hτ n).2).1 hB.1)
  have hcnear : ∀ i μ, ∀ x ∈ A.domain i,
      TendstoNear atTop (fun n y => c n i y μ) (fun y => c₀ i y μ) x := fun i μ x hx => by
    have hlim : ∀ ν, TendstoNear atTop
        (fun n y => (δ (σ n))⁻¹ • (B' (σ n) i y ν - B i y ν))
        (fun y => (B₁ - B) i y ν) x := fun ν => by
      refine (tendstoNear_sub ((hnear i ν x hx).comp_tendsto
        (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
        (Eventually.of_forall fun _ => rfl))
        (tendstoNear_const (A.isOpen_domain i) hx (hB.1.1 i ν))).congr univ_mem
        (Eventually.of_forall fun n y _ => ?_) fun y _ => rfl
      simp [b, σ, smul_sub]
    exact (tendstoNear_carried_quotient (b₀ := B₁ - B) hB.1 hγ (fun n => (hδ (σ n)).ne')
      (ht0.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)) hx hlim μ).congr
        ((A.isOpen_domain i).mem_nhds hx) (Eventually.of_forall fun n y _ => rfl)
        fun y hy => congrFun (hc₀x i y hy) μ
  -- it is in the kernel of the extended Hessian
  have hzero : c₀ = 0 := by
    refine congrArg Prod.snd (hnd (0, c₀) ?_ hc₀ fun i x hx => ⟨?_, ?_⟩)
    · refine ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => by simp, ?_⟩
      intro i j V ψ hψ r hr hf
      simp
    · show -covAdjoint g B c₀ i x = 0
      rw [covAdjoint_congr g B (b' := fun i x μ => (B₁ - B) i x μ - covDeriv B γ i x μ)
        (eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (hc₀x i)), hγc i x hx, neg_zero]
    · funext μ
      have h1 := linearised_eq_zero_of_tendsto hs hcov h hB hc₀ hcn (fun n => hδ (σ n))
        (ht0.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)) hcrit hcnear
        (Marking.isRegularPoint_of_mem_domain hx) μ
      show starTwo g (covCurl B c₀) i x μ + π.gradientDeriv g L B c₀ i x μ -
        covDeriv B 0 i x μ = 0
      rw [h1, show covDeriv B (0 : FrameZeroForm A) i x μ = 0 by simp [covDeriv, pderiv], sub_zero]
  -- so the carried connections differ from `B` by little
  have hsmall : ∀ᶠ n in atTop, ∀ a ∈ s, ∀ ν, ∀ y ∈ cube 3 1, ‖a.pullForm (c n) ν y‖ ≤ ε :=
    hs.eventually_all.2 fun a _ => eventually_all.2 fun ν => by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1
        (a.tendstoUniformlyOn_pullForm (fun d y hy => hcnear a.index d y hy) ν) ε hε] with n hn y hy
      have := hn y hy
      rw [hzero, dist_comm, dist_eq_norm] at this
      simpa [Patch.pullForm, formPotential_apply] using this.le
  obtain ⟨n, hn⟩ := hsmall.exists
  refine ⟨σ n, τ n, (hτ n).1, (hτ n).2, fun a ha y hy ν => ?_⟩
  have h1 := hn a ha ν y (cube_mono (by norm_num) hy)
  rw [Patch.pullForm_smul, norm_smul, norm_inv, Real.norm_of_nonneg (hδ _).le,
    inv_mul_le_iff₀ (hδ _)] at h1
  rwa [mul_comm]

end GaugeAnalysis

end
