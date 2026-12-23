/-
The norm of the weighted Sobolev spaces with one derivative is closed.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SquareIntegrable
import Canon.Lemmas.MeasureTheory.ClosedDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces

/-!
# The norm with one derivative is closed

Smooth sections over the cylinder with compact support that form a Cauchy sequence in
`exp (-ε t) L²₁` and tend to zero almost everywhere tend to zero in this norm.  If they tend to a
smooth section, then their derivatives tend to its derivative.

## Main results

* `InstantonFloer.Admissible.TendsToIn.tendsto_normSq_zero`: the norm is closed.
* `InstantonFloer.Admissible.TendsToIn.exists_tendsto_fderiv`: limits of derivatives.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ} {φ : ℕ → ℝ → FramePair A}

/-- The square integral of a function is the square of its norm in `L²`. -/
private theorem eLpNorm_two_sq {α F : Type*} [NormedAddCommGroup F] {_ : MeasurableSpace α}
    {μ : Measure α} (f : α → F) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := μ) two_ne_zero

private theorem memLp_two {α F : Type*} [NormedAddCommGroup F] {_ : MeasurableSpace α}
    {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) :
    MemLp f 2 μ :=
  ⟨hf, (ENNReal.pow_lt_top_iff.1 ((eLpNorm_two_sq f).trans_lt h)).resolve_right two_ne_zero⟩

theorem enorm_iteratedFDeriv_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × Coord 3 → F} (p : ℝ × Coord 3) : ‖iteratedFDeriv ℝ 1 f p‖ₑ = ‖fderiv ℝ f p‖ₑ := by
  rw [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm]

private theorem tendsto_zero_of_sq {ι : Type*} {l : Filter ι} {x : ι → ENNReal}
    (h : Tendsto (fun n => x n ^ 2) l (𝓝 0)) : Tendsto x l (𝓝 0) := by
  have h1 := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
  exact h1.congr fun n => ENNReal.pow_rpow_inv_natCast two_ne_zero _

/-- **The norm of order one is closed**: smooth sections that tend to zero almost everywhere and are
a Cauchy sequence in it tend to zero in it. -/
theorem TendsToIn.tendsto_normSq_zero (h : TendsToIn ε 1 φ 0) (hφ : ∀ n, φ n ∈ testSections P)
    {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C) (hCi : C ⊆ A.domain i) :
    Tendsto (fun n => normSq ε 1 i C (φ n)) atTop (𝓝 0) := by
  have : (volume : Measure (ℝ × Coord 3)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨C', hC', hCC', hCi'⟩ := exists_compact_between hC (A.isOpen_domain i) hCi
  have hU : IsOpen ((univ : Set ℝ) ×ˢ interior C') := isOpen_univ.prod isOpen_interior
  have hUi : (univ : Set ℝ) ×ˢ interior C' ⊆ univ ×ˢ A.domain i :=
    prod_mono_right (interior_subset.trans hCi')
  let f (n : ℕ) (q : ℝ × Coord 3) := Real.exp (ε * q.1) • valueAt (φ n) i q
  have ho := isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)
  have hs (n : ℕ) : ContDiffOn ℝ ∞ (f n) (univ ×ˢ A.domain i) := contDiffOn_weighted ((hφ n).2.1 i)
  have hsub : (univ : Set ℝ) ×ˢ interior C' ⊆ univ ×ˢ C' := prod_mono_right interior_subset
  have hm (n : ℕ) : MemLp (f n) 2 (volume.restrict (univ ×ˢ interior C')) := by
    refine memLp_two (((hs n).continuousOn.mono hUi).aestronglyMeasurable hU.measurableSet) ?_
    refine (lintegral_mono_set hsub).trans_lt ?_
    simpa only [enorm_iteratedFDeriv_zero] using
      lintegral_iteratedFDeriv_lt_top (hφ n) ε hC' hCi' 0
  have hm' (n : ℕ) : MemLp (fderiv ℝ (f n)) 2 (volume.restrict (univ ×ˢ interior C')) := by
    refine memLp_two ((((hs n).continuousOn_fderiv_of_isOpen ho (by simp)).mono
      hUi).aestronglyMeasurable hU.measurableSet) ?_
    refine (lintegral_mono_set hsub).trans_lt ?_
    simpa only [enorm_iteratedFDeriv_one] using
      lintegral_iteratedFDeriv_lt_top (hφ n) ε hC' hCi' 1
  have h2 := h.tendsto_normSq hC' hCi'
  have h3 (n : ℕ × ℕ) : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (φ n.1 - φ n.2) i q) =
      f n.1 - f n.2 := funext fun q => smul_sub _ (valueAt (φ n.1) i q) (valueAt (φ n.2) i q)
  have h4 : Tendsto (fun n : ℕ × ℕ => eLpNorm (f n.1 - f n.2) 2
      (volume.restrict (univ ×ˢ interior C'))) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => ?_)
    rw [eLpNorm_two_sq]
    refine (lintegral_mono_set hsub).trans ?_
    simpa only [enorm_iteratedFDeriv_zero, h3] using
      lintegral_iteratedFDeriv_le_normSq ε (Nat.zero_le 1) i C' (φ n.1 - φ n.2)
  have h5 : Tendsto (fun n : ℕ × ℕ => eLpNorm (fderiv ℝ (f n.1) - fderiv ℝ (f n.2)) 2
      (volume.restrict (univ ×ˢ interior C'))) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => ?_)
    rw [eLpNorm_two_sq]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hU.measurableSet fun p hp => ?_))
      ((lintegral_mono_set hsub).trans
        (lintegral_iteratedFDeriv_le_normSq ε le_rfl i C' (φ n.1 - φ n.2)))
    have hd (n : ℕ) : DifferentiableAt ℝ (f n) p :=
      ((hs n).contDiffAt (ho.mem_nhds (hUi hp))).differentiableAt (by simp)
    rw [h3, enorm_iteratedFDeriv_one, fderiv_sub (hd _) (hd _), Pi.sub_apply]
  have h6 : ∀ᵐ p ∂volume.restrict ((univ : Set ℝ) ×ˢ interior C'),
      Tendsto (fun n => f n p) atTop (𝓝 0) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h.1 i] with p hp
    have := hp.const_smul (Real.exp (ε * p.1))
    rwa [show valueAt (0 : ℝ → FramePair A) i p = 0 from rfl, smul_zero] at this
  obtain ⟨h7, h8⟩ := tendsto_eLpNorm_fderiv_of_ae_tendsto hU
    (fun n => ((hs n).mono hUi).differentiableOn (by simp)) hm hm' h4 h5 h6
  have h9 := (ENNReal.Tendsto.pow (n := 2) h7).add (ENNReal.Tendsto.pow (n := 2) h8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h9)
    (fun _ => zero_le) fun n => ?_
  simp only [eLpNorm_two_sq, normSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    enorm_iteratedFDeriv_zero, enorm_iteratedFDeriv_one]
  exact add_le_add (lintegral_mono_set (prod_mono_right hCC'))
    (lintegral_mono_set (prod_mono_right hCC'))

/-- Sections that tend to zero in the norm have the limit zero. -/
theorem TendsToIn.ae_eq_zero {k : ℕ} {v : ℝ → FramePair A} (h : TendsToIn ε k φ v)
    (hφ : ∀ n, φ n ∈ testSections P) (i : A.Index)
    (h0 : ∀ C, IsCompact C → C ⊆ A.domain i →
      Tendsto (fun n => normSq ε k i C (φ n)) atTop (𝓝 0)) : ∀ᵐ p, valueAt v i p = 0 := by
  have h1 : ∀ᵐ p, p.2 ∉ A.domain i → valueAt v i p = 0 := by
    filter_upwards [h.1 i] with p hp hpi
    refine tendsto_nhds_unique hp (tendsto_const_nhds.congr fun n => ?_)
    exact (Prod.ext (((hφ n).1 p.1).1.2.1 i p.2 hpi) (((hφ n).1 p.1).2.2.1 i p.2 hpi)).symm
  suffices h2 : ∀ᵐ p : ℝ × Coord 3, p.2 ∈ A.domain i → valueAt v i p = 0 by
    filter_upwards [h1, h2] with p h1 h2 using by_cases h2 h1
  refine measure_null_of_locally_null _ fun p hp => ?_
  have hpi : p.2 ∈ A.domain i := by_contra fun h => hp fun h' => (h h').elim
  obtain ⟨r, hr, hri⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((A.isOpen_domain i).mem_nhds hpi)
  have hC := isCompact_closedBall p.2 r
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Metric.closedBall p.2 r) :=
    MeasurableSet.univ.prod hC.measurableSet
  have hm (n : ℕ) := aemeasurable_derivs (ε := ε) ((hφ n).2.1 i) hC hri 0
  have hl : ∀ᵐ q ∂volume.restrict ((univ : Set ℝ) ×ˢ Metric.closedBall p.2 r), Tendsto
      (fun n => ‖iteratedFDeriv ℝ 0 (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (φ n) i q)
        q‖ₑ ^ 2) atTop (𝓝 (‖Real.exp (ε * q.1) • valueAt v i q‖ₑ ^ 2)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h.1 i] with q hq
    simp only [enorm_iteratedFDeriv_zero]
    exact ENNReal.Tendsto.pow (hq.const_smul (Real.exp (ε * q.1))).enorm
  have h2 : ∫⁻ q in univ ×ˢ Metric.closedBall p.2 r,
      ‖Real.exp (ε * q.1) • valueAt v i q‖ₑ ^ 2 = 0 := by
    refine le_antisymm ?_ zero_le
    refine le_trans (le_of_eq (lintegral_congr_ae (hl.mono fun q hq => hq.liminf_eq.symm)))
      ((lintegral_liminf_le' hm).trans ((liminf_le_liminf (.of_forall fun n =>
        lintegral_iteratedFDeriv_le_normSq ε (Nat.zero_le k) i _ (φ n))).trans_eq
          (h0 _ hC hri).liminf_eq))
  rw [lintegral_eq_zero_iff' (aemeasurable_of_tendsto_metrizable_ae atTop hm hl)] at h2
  refine ⟨_, inter_mem_nhdsWithin _ (prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds p.2 hr)),
    measure_mono_null (fun q hq => ?_) (ae_iff.1 ((ae_restrict_iff' hS).1 h2))⟩
  refine fun h => hq.1 fun _ => ?_
  simpa using h hq.2

/-- The differences of two sequences. -/
theorem TendsToIn.sub {k : ℕ} {φ' : ℕ → ℝ → FramePair A} {v v' : ℝ → FramePair A}
    (h : TendsToIn ε k φ v) (h' : TendsToIn ε k φ' v') (hφ : ∀ n, φ n ∈ testSections P)
    (hφ' : ∀ n, φ' n ∈ testSections P) : TendsToIn ε k (fun n => φ n - φ' n) (v - v') := by
  have : CompactSpace M := (compactCovers_nonempty_iff A).1 h.2.1
  have hsw : Tendsto (Prod.swap : ℕ × ℕ → ℕ × ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_prod_swap
  refine tendsToIn_iff.2 ⟨fun i => ?_, fun i C hC hCi => ?_⟩
  · filter_upwards [h.1 i, h'.1 i] with p h h' using h.sub h'
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n =>
      2 * (normSq ε k i C (φ n.1 - φ n.2) + normSq ε k i C (φ' n.2 - φ' n.1))) ?_
        (fun _ => zero_le) fun n => ?_
    · have := ENNReal.Tendsto.const_mul (a := 2) ((h.tendsto_normSq hC hCi).add
        ((h'.tendsto_normSq hC hCi).comp hsw)) (.inr (by simp))
      simpa using this
    · have := normSq_add_le (ε := ε) (k := k)
        (((testSubmodule P).sub_mem (hφ n.1) (hφ n.2)).2.1 i)
        (((testSubmodule P).sub_mem (hφ' n.2) (hφ' n.1)).2.1 i) hC hCi
      refine le_of_eq_of_le (congrArg (normSq ε k i C) ?_) this
      abel

/-- **The derivatives** of smooth sections that tend to a smooth section tend to its derivative
almost everywhere near each point, after the choice of a subsequence. -/
theorem TendsToIn.exists_tendsto_fderiv {v : ℝ → FramePair A} (h : TendsToIn ε 1 φ v)
    (hφ : ∀ n, φ n ∈ testSections P) {i : A.Index}
    (hv : ContDiffOn ℝ 1 (valueAt v i) (univ ×ˢ A.domain i)) {p₀ : ℝ × Coord 3}
    (hp₀ : p₀.2 ∈ A.domain i) : ∃ U, IsOpen U ∧ p₀ ∈ U ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ p ∂volume.restrict U, Tendsto (fun n => fderiv ℝ (valueAt (φ (ns n)) i) p) atTop
        (𝓝 (fderiv ℝ (valueAt v i) p)) := by
  have : (volume : Measure (ℝ × Coord 3)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have ho := isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)
  obtain ⟨r, hr, hri⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (ho.mem_nhds (⟨trivial, hp₀⟩ : p₀ ∈ (univ : Set ℝ) ×ˢ A.domain i))
  set C := Prod.snd '' Metric.closedBall p₀ r
  have hC : IsCompact C := (isCompact_closedBall p₀ r).image continuous_snd
  have hCi : C ⊆ A.domain i := image_subset_iff.2 fun p hp => (hri hp).2
  have hUi : Metric.ball p₀ r ⊆ univ ×ˢ A.domain i := Metric.ball_subset_closedBall.trans hri
  have hUC : Metric.ball p₀ r ⊆ univ ×ˢ C := fun p hp =>
    ⟨trivial, p, Metric.ball_subset_closedBall hp, rfl⟩
  let e (q : ℝ × Coord 3) : ℝ := Real.exp (ε * q.1)
  have he : ContDiff ℝ ∞ e := (contDiff_const.mul contDiff_fst).exp
  let g (n : ℕ) (q : ℝ × Coord 3) := valueAt (φ n) i q - valueAt v i q
  have hg (n : ℕ) : ContDiffOn ℝ 1 (g n) (univ ×ˢ A.domain i) :=
    (((hφ n).2.1 i).of_le (by simp)).sub hv
  let f (n : ℕ) (q : ℝ × Coord 3) := e q • g n q
  have hf (n : ℕ) : ContDiffOn ℝ 1 (f n) (univ ×ˢ A.domain i) :=
    (he.of_le (by simp)).contDiffOn.smul (hg n)
  have hm {F : Type} [NormedAddCommGroup F] {f : ℝ × Coord 3 → F}
      (hf : ContinuousOn f (univ ×ˢ A.domain i)) :
      MemLp f 2 (volume.restrict (Metric.ball p₀ r)) := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball p₀ r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    obtain ⟨c, hc⟩ := (isCompact_closedBall p₀ r).exists_bound_of_continuousOn (hf.mono hri)
    exact MemLp.of_bound ((hf.mono hUi).aestronglyMeasurable measurableSet_ball) c
      ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun p hp =>
        hc p (Metric.ball_subset_closedBall hp)))
  have hd (n : ℕ) {p} (hp : p ∈ Metric.ball p₀ r) : DifferentiableAt ℝ (f n) p :=
    ((hf n).contDiffAt (ho.mem_nhds (hUi hp))).differentiableAt (by simp)
  have h2 := h.tendsto_normSq hC hCi
  have h3 (n : ℕ × ℕ) : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (φ n.1 - φ n.2) i q) =
      f n.1 - f n.2 := funext fun q => by
    change _ = e q • (valueAt (φ n.1) i q - valueAt v i q) -
      e q • (valueAt (φ n.2) i q - valueAt v i q)
    rw [← smul_sub, sub_sub_sub_cancel_right]
    rfl
  have h4 : Tendsto (fun n : ℕ × ℕ => eLpNorm (f n.1 - f n.2) 2
      (volume.restrict (Metric.ball p₀ r))) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => ?_)
    rw [eLpNorm_two_sq]
    refine (lintegral_mono_set hUC).trans ?_
    simpa only [enorm_iteratedFDeriv_zero, h3] using
      lintegral_iteratedFDeriv_le_normSq ε (Nat.zero_le 1) i C (φ n.1 - φ n.2)
  have h5 : Tendsto (fun n : ℕ × ℕ => eLpNorm (fderiv ℝ (f n.1) - fderiv ℝ (f n.2)) 2
      (volume.restrict (Metric.ball p₀ r))) atTop (𝓝 0) := by
    refine tendsto_zero_of_sq (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) fun n => ?_)
    rw [eLpNorm_two_sq]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun p hp => ?_))
      ((lintegral_mono_set hUC).trans
        (lintegral_iteratedFDeriv_le_normSq ε le_rfl i C (φ n.1 - φ n.2)))
    rw [h3, enorm_iteratedFDeriv_one, fderiv_sub (hd _ hp) (hd _ hp), Pi.sub_apply]
  have hg0 : ∀ᵐ p, Tendsto (fun n => g n p) atTop (𝓝 0) := by
    filter_upwards [h.1 i] with p hp
    simpa using hp.sub_const (valueAt v i p)
  have h6 : ∀ᵐ p ∂volume.restrict (Metric.ball p₀ r), Tendsto (fun n => f n p) atTop (𝓝 0) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hg0] with p hp
    simpa using hp.const_smul (e p)
  have hm' (n : ℕ) := hm ((hf n).continuousOn_fderiv_of_isOpen ho le_rfl)
  obtain ⟨-, h7⟩ := tendsto_eLpNorm_fderiv_of_ae_tendsto Metric.isOpen_ball
    (fun n => ((hf n).mono hUi).differentiableOn (by simp)) (fun n => hm (hf n).continuousOn) hm'
      h4 h5 h6
  obtain ⟨ns, hns, h8⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (g := 0) two_ne_zero
    (fun n => (hm' n).1) aestronglyMeasurable_zero (by simpa using h7)).exists_seq_tendsto_ae
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hr, ns, hns, ?_⟩
  filter_upwards [h8, ae_restrict_of_ae hg0, ae_restrict_mem measurableSet_ball] with p h8 h9 hp
  have h10 (n : ℕ) : fderiv ℝ (valueAt (φ n) i) p = fderiv ℝ (valueAt v i) p +
      (e p)⁻¹ • (fderiv ℝ (f n) p - (fderiv ℝ e p).smulRight (g n p)) := by
    have h11 (u : ℝ → FramePair A) (hu : ContDiffOn ℝ 1 (valueAt u i) (univ ×ˢ A.domain i)) :
        DifferentiableAt ℝ (valueAt u i) p :=
      (hu.contDiffAt (ho.mem_nhds (hUi hp))).differentiableAt (by simp)
    have h12 := h11 _ (((hφ n).2.1 i).of_le (by simp))
    have h13 : fderiv ℝ (f n) p = e p • fderiv ℝ (g n) p + (fderiv ℝ e p).smulRight (g n p) :=
      fderiv_fun_smul (he.differentiable (by simp) p) (h12.sub (h11 v hv))
    rw [h13, add_sub_cancel_right, inv_smul_smul₀ (Real.exp_pos _).ne']
    exact (add_sub_cancel _ _).symm.trans (congrArg _ (fderiv_sub h12 (h11 v hv)).symm)
  simp only [h10]
  have h14 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × Coord 3) (End3 × (Fin 3 → End3))
    (fderiv ℝ e p)).continuous.tendsto 0).comp (h9.comp hns.tendsto_atTop)
  simpa using ((h8.sub h14).const_smul (e p)⁻¹).const_add (fderiv ℝ (valueAt v i) p)

end InstantonFloer.Admissible
