/-
Isomorphisms of spin-c structures on cylinders.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Forms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Ratio

/-!
# Spin-c structures on cylinders

Two spin-c structures on a piece `O × N` of a cylinder which are isomorphic for some times are
isomorphic.  Near each point there are isomorphisms which respect the covariant derivatives in the
direction of the line.  Their ratios do not depend on the time.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isIso_cylinder`: the isomorphism.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

/-- A smooth function near a point is the derivative in time of a smooth function. -/
private theorem exists_primitive [BoundarylessManifold I N] {a : ℝ × N → ℝ} {p : ℝ × N}
    (ha : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ a q) : ∃ b : ℝ × N → ℝ,
      ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ b q ∧
        HasDerivAt (fun t => b (t, q.2)) (a q) q.1 := by
  set φ := extChartAt I p.2
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless p.2
  have hp : φ.symm (φ p.2) = p.2 := extChartAt_to_inv p.2
  have hs : ∀ᶠ q : ℝ × N in 𝓝 p, q.2 ∈ (chartAt H p.2).source :=
    continuous_snd.continuousAt.eventually ((chartAt H p.2).open_source.mem_nhds
      (mem_chart_source H p.2))
  have hφ {q : ℝ × N} (hq : q.2 ∈ (chartAt H p.2).source) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun q : ℝ × N => (q.1, φ q.2)) q :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt' hq).comp q contMDiffAt_snd)
  have hφs {x : ℝ × E} (hx : x.2 ∈ φ.target) : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
      (fun x : ℝ × E => (x.1, φ.symm x.2)) x :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm p.2).contMDiffAt
      (hT.mem_nhds hx)).comp x contDiff_snd.contMDiff.contMDiffAt)
  have h1 : ∀ᶠ x : ℝ × E in 𝓝 (p.1, φ p.2), ContDiffAt ℝ ∞ (fun x => a (x.1, φ.symm x.2)) x := by
    have h2 : φ p.2 ∈ φ.target := mem_extChartAt_target p.2
    have h3 : ContinuousAt (fun x : ℝ × E => (x.1, φ.symm x.2)) (p.1, φ p.2) :=
      (hφs (x := (p.1, φ p.2)) h2).continuousAt
    rw [ContinuousAt, hp] at h3
    filter_upwards [h3.eventually ha, continuous_snd.continuousAt.eventually (hT.mem_nhds h2)]
      with x hx hx'
    exact (hx.comp x (hφs hx')).contDiffAt
  obtain ⟨A, hA, hAa⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt h1
  have h2 : ContDiff ℝ ∞ fun x : ℝ × E => x.1 • ∫ s in (0 : ℝ)..1, A (x.1 * s, x.2) :=
    contDiff_fst.smul (contDiff_intervalIntegral_of_contDiff
      (ψ := fun (x : ℝ × E) s => A (x.1 * s, x.2)) (hA.comp (by fun_prop)))
  have h3 (x : ℝ × E) : x.1 • ∫ s in (0 : ℝ)..1, A (x.1 * s, x.2) =
      ∫ s in (0 : ℝ)..x.1, A (s, x.2) := by
    rw [intervalIntegral.smul_integral_comp_mul_left (f := fun s => A (s, x.2)), mul_zero, mul_one]
  simp only [h3] at h2
  refine ⟨fun q => ∫ s in (0 : ℝ)..q.1, A (s, φ q.2), ?_⟩
  filter_upwards [hs, (hφ (mem_chart_source H p.2)).continuousAt.eventually hAa] with q hq hq'
  refine ⟨h2.contDiffAt.comp_contMDiffAt (hφ hq), ?_⟩
  have h4 : A (q.1, φ q.2) = a q := by
    rw [hq', φ.left_inv (by rwa [extChartAt_source])]
  exact h4 ▸ ((hA.continuous.comp (Continuous.prodMk_left (φ q.2))).integral_hasStrictDerivAt 0
    q.1).hasDerivAt

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M] {T : MetricFrame I N 3}
  {T₁ : MetricFrame I₁ M 4} {S' : SpincBundle T.cylinder} {S : SpincBundle T₁}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The derivative in the direction of the line of a product with a complex function. -/
private theorem deriv_zero_phase {a : ℝ × N → ℂ} {u : ℝ × N → ℍ[ℝ]} {q : ℝ × N}
    (ha : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ a q) (hu : S'.plus.IsSmoothAt u q) :
    S'.plus.deriv 0 (fun y => phase (a y) (u y)) q =
      phase (deriv (fun t => a (t, q.2)) q.1) (u q) + phase (a q) (S'.plus.deriv 0 u q) := by
  have h1 := ha.mdifferentiableAt (by simp)
  rw [S'.isParallelPairing_phase.deriv (MetricBundle.isDiffAt_trivial.2 h1) hu.isDiffAt,
    MetricBundle.deriv_trivial]
  exact congrArg (phase · (u q) + _) (frameDeriv_cylinderFrame_zero h1)

/-- The function `f` is an isomorphism near `p` which respects the derivatives in the direction of
the line. -/
private def IsParallelAt (S' : SpincBundle T.cylinder) (S : SpincBundle T₁)
    (j : OpenPartialHomeomorph (ℝ × N) M) (f : ℝ × N → ℂ) (p : ℝ × N) : Prop :=
  ∀ᶠ q in 𝓝 p, q ∈ j.source ∧ ‖f q‖ = 1 ∧ ∀ φ, S.plus.IsSmoothAt φ (j q) →
    S'.plus.IsSmoothAt (fun y => phase (f y) (φ (j y))) q ∧
      S'.plus.deriv 0 (fun y => phase (f y) (φ (j y))) q = phase (f q) (S.plus.deriv 0 φ (j q))

private theorem exists_isParallelAt [BoundarylessManifold I N]
    (h : T.cylinder.IsIdentification T₁ j) (S' : SpincBundle T.cylinder) (S : SpincBundle T₁)
    {p : ℝ × N} (hp : p ∈ j.source) : ∃ f, IsParallelAt S' S j f p := by
  obtain ⟨s, hs, g, hps, hg⟩ := SpincBundle.IsIso.exists_isIso_nhds h S' S hp
  obtain ⟨θ, hθ, hθp, -⟩ := hg.exists_isSmoothAt_form
  have h1 : ∀ x ∈ (j.restrOpen s hs).source,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun q => θ q 0) x := fun x hx =>
    ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : _ →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x
      (hθ x hx)).congr_of_eventuallyEq (.of_forall fun q => by
        refine Eq.symm ((Fin.sum_univ_succ fun i =>
          T.cylinder.turn (T.cylinder.index x) q 0 i • θ q i).trans ?_)
        simp [MetricFrame.cylinder])
  have hn := (j.restrOpen s hs).open_source.mem_nhds (x := p) ⟨hp, hps⟩
  obtain ⟨b, hb⟩ := exists_primitive (mem_of_superset hn h1)
  refine ⟨fun q => Complex.exp (-(b q * Complex.I)) * g q, ?_⟩
  filter_upwards [hn, hb] with q hq ⟨hbq, hbq'⟩
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      (fun q => Complex.exp (-(b q * Complex.I))) q :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp).contDiffAt.comp_contMDiffAt hbq
  have h3 : deriv (fun t => Complex.exp (-(b (t, q.2) * Complex.I))) q.1 =
      Complex.exp (-(b q * Complex.I)) * (-θ q 0) • Complex.I := by
    rw [Complex.real_smul, Complex.ofReal_neg, neg_mul]
    exact ((hbq'.ofReal_comp.mul_const Complex.I).neg.cexp).deriv
  refine ⟨hq.1, ?_, fun φ hφ => ?_⟩
  · rw [norm_mul, hg.norm_eq_one q hq, mul_one, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I]
  · have h4 : S'.plus.IsSmoothAt (fun y => phase (g y) (φ (j y))) q :=
      (hg.isSmoothAt_iff φ q hq).2 hφ
    have h5 : S'.plus.deriv 0 (fun y => phase (g y) (φ (j y))) q =
        phase (g q) (S.plus.deriv 0 φ (j q) + θ q 0 • phase Complex.I (φ (j q))) :=
      hθp φ q hq hφ.isDiffAt 0
    simp only [phase_mul]
    refine ⟨S'.isParallelPairing_phase.isSmoothAt h2 h4, ?_⟩
    rw [deriv_zero_phase h2 h4, h3, h5, phase_mul, map_smul, LinearMap.smul_apply,
      phase_comm Complex.I]
    simp only [map_add, map_smul, neg_smul, map_neg]
    abel

/-- The ratio of two such isomorphisms does not depend on the time. -/
private theorem IsParallelAt.eventually_div_eq {f f' : ℝ × N → ℂ} {p : ℝ × N}
    (hf : IsParallelAt S' S j f p) (hf' : IsParallelAt S' S j f' p) :
    ∀ᶠ t in 𝓝 p.1, f (t, p.2) / f' (t, p.2) = f p / f' p := by
  have h1 : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => f (t, q.2) / f' (t, q.2)) 0 q.1 := by
    filter_upwards [eventually_eventually_nhds.2 hf, eventually_eventually_nhds.2 hf']
      with q hq hq'
    obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T₁.index (j q)) (z := j q) 1
    rw [norm_one] at hψ1
    obtain ⟨h2, h3⟩ := hq.self_of_nhds.2.2 ψ (hψ _ (T₁.mem_source_index _))
    obtain ⟨h2', h3'⟩ := hq'.self_of_nhds.2.2 ψ (hψ _ (T₁.mem_source_index _))
    have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (fun q => f q / f' q) q :=
      SpincBundle.contMDiffAt_div h2 h2' (.of_forall fun y => hψ1 _) (hq'.mono fun y hy => hy.2.1)
    have h5 := deriv_zero_phase h4 h2'
    have h6 {y : ℝ × N} (hy : ‖f' y‖ = 1) (r : ℍ[ℝ]) :
        phase (f y / f' y) (phase (f' y) r) = phase (f y) r := by
      rw [← phase_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.1 (hy ▸ one_ne_zero))]
    rw [MetricBundle.deriv_congr_of_eventuallyEq (hq'.mono fun y hy => h6 hy.2.1 (ψ (j y))), h3,
      h3', h6 hq'.self_of_nhds.2.1, right_eq_add] at h5
    have h7 := congrArg norm h5
    rw [norm_phase, norm_phase, hψ1, hq'.self_of_nhds.2.1, one_mul, one_mul, norm_zero,
      norm_eq_zero] at h7
    rw [← h7]
    exact (MDifferentiableAt.comp q.1 (h4.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt.hasDerivAt
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have h8 (t : ℝ) (ht : t ∈ Metric.ball p.1 ε) :
      HasDerivAt (fun t => f (t, p.2) / f' (t, p.2)) 0 t :=
    hUV (a := (t, p.2)) ⟨hεU ht, mem_of_mem_nhds hV⟩
  filter_upwards [Metric.ball_mem_nhds p.1 hε] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p.1 ε).isPreconnected
    (fun t ht => (h8 t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h8 t ht).deriv) ht
    (Metric.mem_ball_self hε)

/-- On a slice the ratio of two isomorphisms is smooth. -/
private theorem eventually_contMDiffAt_div {f f' : ℝ × N → ℂ} {t : ℝ} {y : N}
    (hf : ∀ᶠ q in 𝓝 (t, y), ‖f q‖ = 1 ∧ ∀ φ, S.plus.IsSmoothAt φ (j q) →
      S'.plus.IsSmoothAt (fun y => phase (f y) (φ (j y))) q)
    (hf' : IsParallelAt S' S j f' (t, y)) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => f (t, z) / f' (t, z)) z ∧
      ‖f (t, z) / f' (t, z)‖ = 1 := by
  filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually (eventually_eventually_nhds.2
    (hf.and hf'))] with z hz
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T₁.index (j (t, z))) (z := j (t, z)) 1
  have hψ := hψ _ (T₁.mem_source_index _)
  obtain ⟨⟨h1, h2⟩, -, h3, h4⟩ := hz.self_of_nhds
  refine ⟨(SpincBundle.contMDiffAt_div (h2 ψ hψ) (h4 ψ hψ).1 (.of_forall fun y => (hψ1 _).trans
    norm_one) (hz.mono fun y hy => hy.2.2.1)).comp z
      (contMDiffAt_const.prodMk contMDiffAt_id), by rw [norm_div, h1, h3, div_one]⟩

/-- **Two structures on a piece of a cylinder** isomorphic for some times are isomorphic. -/
theorem SpincBundle.exists_isIso_cylinder [BoundarylessManifold I N]
    (hj : T.cylinder.IsIdentification T₁ j) {O : Set ℝ} (hO : O.OrdConnected)
    (hjO : j.source = O ×ˢ univ) {s : Set ℝ} (hs : IsOpen s) (hsO : (s ∩ O).Nonempty)
    {g : ℝ × N → ℂ}
    (h : S'.IsIso S (j.restrOpen (Prod.fst ⁻¹' s) (hs.preimage continuous_fst)) g) :
    ∃ f, S'.IsIso S j f := by
  obtain ⟨c, hcs, hcO⟩ := hsO
  have hO' (y : N) : O = (fun t => (t, y)) ⁻¹' j.source := by
    rw [hjO]
    ext t
    simp
  have hP : ∃ f, ∀ t ∈ O, ∀ y, IsParallelAt S' S j f (t, y) := by
    cases isEmpty_or_nonempty N
    · exact ⟨1, fun t _ y => isEmptyElim y⟩
    refine exists_forall_of_line (Q := fun a y => ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a z ∧
      ‖a z‖ = 1) (hO' (Classical.arbitrary N) ▸ j.open_source.preimage (Continuous.prodMk_left _))
      hO (fun f p hf => ?_) (fun f p => eventually_eventually_nhds.2) (fun f f' p hf hf' => ?_)
      (fun t ht y => exists_isParallelAt hj S' S (hjO ▸ ⟨ht, trivial⟩))
      (fun f f' p hf hf' => hf.eventually_div_eq hf') (fun a f p ha hf => ?_)
      (fun f f' t y hf hf' => eventually_contMDiffAt_div
        (hf.mono fun q hq => ⟨hq.2.1, fun φ hφ => (hq.2.2 φ hφ).1⟩) hf')
      hcO (g := fun z => g (c, z)) fun f y hf => eventually_contMDiffAt_div (f := g) ?_ hf
    · exact norm_ne_zero_iff.1 (hf.self_of_nhds.2.1 ▸ one_ne_zero)
    · filter_upwards [eventually_eventually_nhds.2 hf, eventually_eventually_nhds.2 hf']
        with q hq he
      obtain ⟨h1, h2, h3⟩ := hq.self_of_nhds
      refine ⟨h1, by rw [he.self_of_nhds, h2], fun φ hφ => ?_⟩
      have h4 : (fun y => phase (f' y) (φ (j y))) =ᶠ[𝓝 q] fun y => phase (f y) (φ (j y)) :=
        he.mono fun y hy => congrArg (phase · (φ (j y))) hy
      exact ⟨(h3 φ hφ).1.congr_of_eventuallyEq h4, by
        rw [MetricBundle.deriv_congr_of_eventuallyEq h4, (h3 φ hφ).2, he.self_of_nhds]⟩
    · filter_upwards [hf, continuous_snd.continuousAt.eventually ha] with q ⟨h1, h2, h3⟩ hq
      refine ⟨h1, by rw [norm_mul, hq.2, h2, one_mul], fun φ hφ => ?_⟩
      have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × N => a q.2) q :=
        hq.1.comp q contMDiffAt_snd
      simp only [phase_mul]
      refine ⟨S'.isParallelPairing_phase.isSmoothAt h4 (h3 φ hφ).1, ?_⟩
      rw [deriv_zero_phase h4 (h3 φ hφ).1, (h3 φ hφ).2, (deriv_const q.1 (a q.2) :), map_zero,
        LinearMap.zero_apply, zero_add]
    · filter_upwards [(j.restrOpen (Prod.fst ⁻¹' s)
        (hs.preimage continuous_fst)).open_source.mem_nhds (x := (c, y))
          ⟨hjO ▸ ⟨hcO, trivial⟩, hcs⟩] with q hq
      exact ⟨h.norm_eq_one q hq, fun φ hφ => (h.isSmoothAt_iff φ q hq).2 hφ⟩
  obtain ⟨f, hf⟩ := hP
  have hf (q : ℝ × N) (hq : q ∈ j.source) := (hf q.1 (hjO ▸ hq).1 q.2).self_of_nhds
  refine ⟨f, isIso_of_forall hj (fun q hq => (hf q hq).2.1) fun q hq => ?_⟩
  obtain ⟨ψ, hψ, hψ1, -⟩ := S.plus.exists_isSmoothAt_eq (k := T₁.index (j q)) (z := j q) 1
  have hψ := hψ _ (T₁.mem_source_index _)
  exact ⟨ψ, hψ, .of_forall fun y => (hψ1 y).trans norm_one, ((hf q hq).2.2 ψ hψ).1⟩

end FurtherProofs.MonopoleKnot
