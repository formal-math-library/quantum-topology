/-
Sections of the bundle of a connection along small circles around a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FrameCoordinates
import Canon.Lemmas.FurtherProofs.SingularCobordism.Derivatives
import Canon.Lemmas.FurtherProofs.SingularCobordism.LocalFrames
import Canon.Lemmas.FurtherProofs.SingularCobordism.NearlyParallel

/-!
# Sections along small circles

Along a small circle around a surface in `ℝ × S³` the smooth sections of the adjoint bundle of a
connection are nearly conjugated by its parallel transport.  This also holds on a double cover which
is branched along the surface.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.exists_hasDerivAt`: covariant derivatives along
  curves.
* `FurtherProofs.InstantonKnot.IsDiscChart.exists_circle`: sections along circles.
-/

open scoped Quaternion ContDiff Manifold Topology Real
open Filter Set SingularInstanton
open FurtherProofs.PropertyP (IsConnectionOn IsImaginaryPath transport)

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A : PairPath}
  {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]}

/-- **Covariant derivatives along curves.** -/
theorem IsCobordismReading.exists_hasDerivAt (h : IsCobordismReading W G A R F p) {γ : ℝ → N}
    {τ : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ τ) (hy : (p (γ τ)).2 ∈ W (p (γ τ)).1) {c : Fin 4 → ℝ}
    (hc : mfderiv 𝓘(ℝ) I γ τ (1 : ℝ) = ∑ i, c i • T.frame i (γ τ)) {s : N → ℍ[ℝ]}
    (hs : F.IsDiffAt s (γ τ)) : ∃ s', HasDerivAt (fun τ => s (γ τ)) s' τ ∧
      s' + ⁅cylinderForm A (p (γ τ)) (deriv (fun τ => p (γ τ)) τ), s (γ τ)⁆ =
        ∑ i, c i • F.deriv i s (γ τ) := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : F.read k s =ᶠ[𝓝 (γ τ)] s := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) s (γ τ) :=
    ((MetricBundle.isDiffAt_iff hk).1 hs).congr_of_eventuallyEq h2.symm
  have h4 (i : Fin 4) : cylinderForm A (p (γ τ)) (Manifold.frameDeriv T.frame i p (γ τ)) =
      readPath R p A (γ τ) i :=
    (congrArg _ (h.mfderiv_frame i hy)).trans (cylinderForm_frame A (h.norm_eq_one _) _)
  have hd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : N → X}
      (hf : MDifferentiableAt I 𝓘(ℝ, X) f (γ τ)) : HasDerivAt (fun τ => f (γ τ))
        (∑ i, c i • Manifold.frameDeriv T.frame i f (γ τ)) τ := by
    have h5 : HasFDerivAt (fun τ => f (γ τ)) (_ : ℝ →L[ℝ] X) τ :=
      (hf.hasMFDerivAt.comp τ hγ.hasMFDerivAt).hasFDerivAt
    refine h5.hasDerivAt.congr_deriv ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, X) f (γ τ)) hc).trans ((map_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  refine ⟨_, hd h3, ?_⟩
  rw [(hd (h.contMDiff.mdifferentiable (by simp) (γ τ))).deriv, map_sum]
  simp only [map_smul, h4]
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.isDiffAt_and_deriv_eq hy h3).2 i, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_add,
    Ring.lie_def]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℝ X] {D : Set N} {y : N} {e : OpenPartialHomeomorph N (X × ℂ)}
  {f : X → ℂ → ℝ × ℍ[ℝ]} {m : ℕ} {l : Filter ℍ[ℝ]}

/-- **Sections along small circles** near the point `y` are nearly conjugated by the parallel
transport `u`. -/
theorem IsDiscChart.exists_circle (he : IsDiscChart A p D m l e f y)
    (hes : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ e.symm e.target) (h : IsCobordismReading W G A R F p)
    (hA : IsConnectionOn (cylinderForm A) {q | ‖q.2‖⁻¹ • q.2 ∈ W q.1})
    (hD : ∀ z ∈ D, (p z).2 ∈ W (p z).1) {ι : Type*} [Finite ι] {s : ι → N → ℍ[ℝ]}
    (hs : ∀ i, F.IsSmoothAt (s i) y) {U : Set N} (hU : U ∈ 𝓝 y) {K : Set ℍ[ℝ]} (hK : K ∈ l) {ε : ℝ}
    (hε : 0 < ε) : ∃ (γ : ℝ → N) (u : ℝ → ℍ[ℝ]), Continuous γ ∧ Continuous u ∧ u 0 = 1 ∧
      p (γ (2 * π)) = p (γ 0) ∧ u (2 * π) ∈ K ∧ ∀ τ, γ τ ∈ U ∩ D ∧ ‖u τ‖ = 1 ∧
        (τ ∈ Icc 0 (2 * π) → ∀ i, ‖s i (γ τ) - u τ * s i (γ 0) * star (u τ)‖ < ε) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne_zero
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 he.ne_zero)
  have hey := e.map_source he.mem_source
  have h0 : e.symm (e y) = y := e.left_inv he.mem_source
  -- bounds near the point
  obtain ⟨C, hC⟩ := exists_mfderiv_eq_sum_nhds T (q := e.symm) (p₀ := e y)
    ((e.open_target.eventually_mem hey).mono fun w hw =>
      hes.contMDiffAt (e.open_target.mem_nhds hw))
  let B (i : ι) : ℝ := ‖F.gradient (s i) y‖ + 1
  have h1 (i : ι) : ∀ᶠ z in 𝓝 y, F.IsDiffAt (s i) z ∧ ‖F.gradient (s i) z‖ < B i :=
    (hs i).eventually_isDiffAt.and ((hs i).gradient.continuousAt_norm.eventually_lt_const
      (lt_add_one _))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and
    ((e.continuousAt_symm hey).eventually
      (h0.symm ▸ (eventually_mem_set.2 hU).and (eventually_all.2 h1))))
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 fun i : ι =>
    (Continuous.tendsto' (f := fun σ : ℝ => 4 * (|C| * σ * B i) * (2 * π)) (by fun_prop) 0 0
      (by simp)).eventually_lt_const hε)
  obtain ⟨t, σ, ht, hσ, hc, hv⟩ := he.exists_isDiscCircle (lt_min hδ hη) hK
  rw [lt_min_iff] at ht hσ
  have hσ0 : 0 ≤ σ := hc.pos.le
  -- the circle
  let w (τ : ℝ) : X × ℂ := (t, σ * Complex.exp ((τ / m : ℝ) * Complex.I))
  have hn (τ : ℝ) : ‖(σ * Complex.exp ((τ / m : ℝ) * Complex.I) : ℂ)‖ = σ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hσ0]
  have hw (τ : ℝ) : w τ ∈ e.target ∧ e.symm (w τ) ∈ D := hc.mem (hn τ)
  have hwb (τ : ℝ) : w τ ∈ Metric.ball (e y) δ := by
    rw [← ball_prod_same, he.apply_snd]
    exact ⟨mem_ball_iff_norm.2 ht.1, mem_ball_zero_iff.2 ((hn τ).trans_lt hσ.1)⟩
  have hwd (τ : ℝ) : ∃ v, HasDerivAt w v τ ∧ ‖v‖ ≤ σ := by
    have h4 : HasDerivAt (fun τ : ℝ => (τ / m : ℝ)) ((m : ℝ)⁻¹) τ := by
      simpa using (hasDerivAt_id τ).div_const (m : ℝ)
    have h5 := ((h4.ofReal_comp.mul_const Complex.I).cexp.const_mul (σ : ℂ))
    refine ⟨_, (hasDerivAt_const τ t).prodMk h5, ?_⟩
    have h6 : ‖((m⁻¹ : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_inv, Real.norm_natCast]
      exact inv_le_one_of_one_le₀ hm1
    rw [Prod.norm_mk, norm_zero, ← mul_assoc, norm_mul, hn]
    exact max_le hσ0 (mul_le_of_le_one_right hσ0 h6)
  have hws : ContDiff ℝ ∞ w := contDiff_const.prodMk (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const (m : ℝ))).mul contDiff_const).cexp)
  let γ (τ : ℝ) : N := e.symm (w τ)
  have hγ : ContMDiff 𝓘(ℝ) I ∞ γ := fun τ =>
    (hes.contMDiffAt (e.open_target.mem_nhds (hw τ).1)).comp τ hws.contMDiff.contMDiffAt
  have hpγ : (fun τ => p (γ τ)) = fun τ : ℝ => f t ((σ ^ m : ℝ) * Complex.exp (τ * Complex.I)) := by
    funext τ
    refine (he.apply_symm (hw τ).1).trans (congrArg (f t) ?_)
    rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hm, Complex.ofReal_pow]
  have hps : ContDiff ℝ ∞ fun τ => p (γ τ) := (h.contMDiff.comp hγ).contDiff
  have hpW (τ : ℝ) : p (γ τ) ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1} := by
    simpa [h.norm_eq_one] using hD _ (hw τ).2
  have hi : IsImaginaryPath fun τ => cylinderForm A (p (γ τ)) (deriv (fun τ => p (γ τ)) τ) :=
    ⟨(hA.contDiffOn.continuousOn.comp_continuous hps.continuous hpW).clm_apply
      (hps.continuous_deriv (by simp)), fun τ => hA.re _ _ (hpW τ)⟩
  refine ⟨γ, transport _, hγ.continuous, PropertyP.continuous_transport hi.continuous,
    PropertyP.transport_zero hi.continuous, ?_, ?_, fun τ => ⟨⟨(h2 _ (hwb τ)).2.1, (hw τ).2⟩,
      hi.norm_transport τ, fun hτ i => ?_⟩⟩
  · exact (congrFun hpγ _).trans ((congrArg (f t) (by simp [Complex.exp_two_pi_mul_I])).trans
      (congrFun hpγ 0).symm)
  · rw [← holonomyCylinder_eq (hps.differentiable (by simp)) (fun τ => h.norm_eq_one _) hi, hpγ]
    exact hv
  · have h4 := norm_sub_conj_transport_le hi (f := fun τ => s i (γ τ)) (C := 4 * (|C| * σ * B i))
      (fun τ => ?_) hτ.1
    · refine (h4.trans (mul_le_mul_of_nonneg_left hτ.2 ?_)).trans_lt
        (h3 σ (by simpa [abs_of_pos hc.pos] using hσ.2) i)
      positivity
    · obtain ⟨v, hv, hvσ⟩ := hwd τ
      obtain ⟨c, hc, hcC⟩ := (h2 _ (hwb τ)).1 v
      have h5 := (h2 _ (hwb τ)).2.2 i
      have h6 : mfderiv 𝓘(ℝ) I γ τ (1 : ℝ) = ∑ i, c i • T.frame i (γ τ) := by
        have h7 := ((hes.contMDiffAt (e.open_target.mem_nhds (hw τ).1)).mdifferentiableAt
          (by simp)).hasMFDerivAt.comp τ hv.hasFDerivAt.hasMFDerivAt
        refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace I (γ τ) => L 1) h7.mfderiv).trans ?_
        exact (congrArg (mfderiv 𝓘(ℝ, X × ℂ) I e.symm (w τ)) (one_smul ℝ v)).trans hc
      obtain ⟨s', hs', h7⟩ := h.exists_hasDerivAt (hγ.mdifferentiableAt (by simp))
        (hD _ (hw τ).2) h6 h5.1
      refine ⟨s', hs', h7 ▸ (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (|C| * σ * B i)
        fun k _ => ?_).trans_eq (by simp))⟩
      rw [norm_smul]
      have h8 : ‖F.deriv k (s i) (γ τ)‖ ≤ B i :=
        (PiLp.norm_apply_le (F.gradient (s i) (γ τ)) k).trans h5.2.le
      exact mul_le_mul ((hcC k).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (norm_nonneg v)).trans (mul_le_mul_of_nonneg_left hvσ (abs_nonneg C)))) h8 (norm_nonneg _)
          (by positivity)

end FurtherProofs.InstantonKnot
