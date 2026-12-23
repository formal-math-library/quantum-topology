/-
Smooth limits of functions on framed manifolds, in charts and along the frame.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.Gauge.Patching.GaugeLimit
import Canon.Lemmas.Gauge.Patching.ManifoldConvergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupLimits

/-!
# Limits in charts and along frames

Functions on a manifold with a smooth frame converge near a point in a chart, with all partial
derivatives, if and only if they converge uniformly near the point with all derivatives along the
frame.

## Main results

* `SmoothConvergence.TendstoNearM.comp_right`: composition with smooth maps of manifolds.
* `FurtherProofs.MonopoleKnot.isSupClose_of_tendstoNearM`: from charts to frames.
* `FurtherProofs.MonopoleKnot.tendstoNearM_of_isSupClose`: from frames to charts.
* `FurtherProofs.MonopoleKnot.exists_tendstoNearM`: Cauchy sequences.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Module Filter SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {α : Type*} {l : Filter α} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : α → M → V} {g : M → V} {x : M}

omit [I.Boundaryless] in
/-- Convergence near a point is preserved by smooth maps of manifolds. -/
theorem _root_.SmoothConvergence.TendstoNearM.comp_right {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {φ : N → M} {O : Set N} {x : N} (hO : IsOpen O)
    (hx : x ∈ O) (hφ : ContMDiffOn I' I ∞ φ O) (h : TendstoNearM I l f g (φ x)) :
    TendstoNearM I' l (fun a => f a ∘ φ) (g ∘ φ) x := by
  set c := extChartAt I (φ x)
  set c' := extChartAt I' x
  have hO' : IsOpen (O ∩ φ ⁻¹' c.source) :=
    hφ.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source _)
  have hW : IsOpen (c'.target ∩ c'.symm ⁻¹' (O ∩ φ ⁻¹' c.source)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO'
  have hxW : c' x ∈ c'.target ∩ c'.symm ⁻¹' (O ∩ φ ⁻¹' c.source) :=
    ⟨mem_extChartAt_target x, by
      rw [mem_preimage, extChartAt_to_inv]
      exact ⟨hx, mem_extChartAt_source _⟩⟩
  have hc : ContDiffOn ℝ ∞ (c ∘ φ ∘ c'.symm) (c'.target ∩ c'.symm ⁻¹' (O ∩ φ ⁻¹' c.source)) := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := φ x)).comp
      (hφ.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun y hy => hy.2.1)
        fun y hy => ?_)
    rw [← extChartAt_source I]
    exact hy.2.2
  have h1 : TendstoNear l (fun a => f a ∘ c.symm) (g ∘ c.symm) ((c ∘ φ ∘ c'.symm) (c' x)) := by
    rw [Function.comp_apply, Function.comp_apply, extChartAt_to_inv]
    exact h
  refine (h1.comp_right hW hxW hc).congr (hW.mem_nhds hxW)
    (Eventually.of_forall fun a y hy => ?_) fun y hy => ?_
  · exact congrArg (f a) (c.left_inv hy.2.2).symm
  · exact congrArg g (c.left_inv hy.2.2).symm

variable {ι : Type} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
include he

omit [Fintype ι] in
/-- Derivatives along a frame converge. -/
theorem _root_.SmoothConvergence.TendstoNearM.frameDeriv (h : TendstoNearM I l f g x) (i : ι) :
    TendstoNearM I l (fun a => Manifold.frameDeriv e i (f a)) (Manifold.frameDeriv e i g) x := by
  obtain ⟨O, hO, hxO, hf, hg⟩ := h.exists_contMDiffOn
  set c := extChartAt I x
  have h1 : TendstoNear l (fun _ => chartVectorField (e i) x) (chartVectorField (e i) x) (c x) :=
    tendstoNear_const (isOpen_extChartAt_target x) (mem_extChartAt_target x)
      (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x)
  have hd (w : M → V) (hw : ContMDiffOn I 𝓘(ℝ, V) ∞ w O) {y : E}
      (hy : y ∈ c.target ∩ c.symm ⁻¹' O) : Manifold.frameDeriv e i w (c.symm y) =
        fderiv ℝ (w ∘ c.symm) y (chartVectorField (e i) x y) :=
    (fderiv_comp_extChartAt_symm_chartVectorField (e i) x hy.1
      ((hw.contMDiffAt (hO.mem_nhds hy.2)).mdifferentiableAt (by simp))).symm
  refine (((TendstoNear.fderiv h).prodMk h1).comp (Φ := fun p : (E →L[ℝ] V) × E => p.1 p.2)
    isOpen_univ (contDiff_fst.clm_apply contDiff_snd).contDiffOn (mem_univ _)).congr
      (W := c.target ∩ c.symm ⁻¹' O) ?_ (hf.mono fun a ha y hy => hd _ ha hy) fun y hy => hd _ hg hy
  refine inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    ((continuousAt_extChartAt_symm x).preimage_mem_nhds (hO.mem_nhds ?_))
  rwa [extChartAt_to_inv]

/-- **From charts to frames**: functions which converge near the points of a compact set converge
uniformly with all derivatives along the frame. -/
theorem isSupClose_of_tendstoNearM {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ K, TendstoNearM I l f g x) (k : ℕ) : IsSupClose e K k l f fun _ => g := by
  induction k generalizing f g with
  | zero =>
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [eventually_norm_sub_lt_of_isCompact hK h (ε := r) (by exact_mod_cast hr)]
      with a ha
    refine iSup₂_le fun x hx => le_trans ?_ hrε.le
    exact enorm_le_coe.2 (ha x hx).le
  | succ k ih =>
    have h1 := Tendsto.add (ih h) (tendsto_finsetSum Finset.univ fun i _ =>
      ih fun x hx => (h x hx).frameDeriv he i)
    rw [Finset.sum_const_zero, add_zero] at h1
    refine h1.congr' ?_
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    have hs {u : M → V} {y : M} (hu : ContMDiffAt I 𝓘(ℝ, V) ∞ u y) :
        ∀ᶠ z in 𝓝 y, MDifferentiableAt I 𝓘(ℝ, V) u z :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hu.of_le (m := 1) (by simp))).mono
        fun z hz => hz.mdifferentiableAt one_ne_zero
    filter_upwards [eventually_contMDiffAt_of_isCompact hK h] with a ha
    rw [supSize_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    refine supSize_congr (U := interior {y | MDifferentiableAt I 𝓘(ℝ, V) (f a) y ∧
      MDifferentiableAt I 𝓘(ℝ, V) g y}) isOpen_interior (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨O, hO, hyO, -, hg⟩ := (h y hy).exists_contMDiffOn
      exact mem_interior_iff_mem_nhds.2
        ((hs (ha y hy)).and (hs (hg.contMDiffAt (hO.mem_nhds hyO))))
    · have h2 := interior_subset hy
      exact (congrArg (fun L : TangentSpace I y →L[ℝ] V => L (e i y)) (mfderiv_sub h2.1 h2.2)).symm

set_option maxSynthPendingDepth 3 in
/-- **From frames to charts**: functions which converge uniformly near a point with all derivatives
along the frame converge in the chart. -/
theorem tendstoNearM_of_isSupClose (hf : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (f a))
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) {K : Set M} (hK : K ∈ 𝓝 x)
    (h : ∀ k, IsSupClose e K k l f fun _ => g) : TendstoNearM I l f g x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  set c := extChartAt I x
  have hc : c x ∈ c.target ∩ c.symm ⁻¹' interior K :=
    ⟨mem_extChartAt_target x, by
      rw [mem_preimage, extChartAt_to_inv]
      exact mem_interior_iff_mem_nhds.2 hK⟩
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      isOpen_interior).mem_nhds hc)
  have hsub := Metric.ball_subset_closedBall.trans hrK
  have hs {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : M → W}
      (hu : ContMDiff I 𝓘(ℝ, W) ∞ u) : ContDiffOn ℝ ∞ (u ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hB : Metric.ball (c x) r ⊆ c.target := hsub.trans inter_subset_left
  refine ⟨Metric.ball (c x) r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    Eventually.of_forall fun a => (hs (hf a)).mono hB, (hs hg).mono hB, fun j => ?_⟩
  induction j generalizing V with
  | zero =>
    refine derivsTendsto_zero_iff.2 fun ε hε => ?_
    filter_upwards [(h 0).eventually_lt_const (ENNReal.ofReal_pos.2 hε)] with a ha y hy
    have h1 := (enorm_le_supSize (f := f a - g) (k := 0) (e := e)
      (interior_subset (hsub hy).2)).trans_lt ha
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at h1
  | succ j ih =>
    obtain ⟨A, hA, hAL⟩ := exists_ofFrameValues (V := V) he x
    have hd {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
        ContMDiff I 𝓘(ℝ, ι → V) ∞ fun y i => frameDeriv e i u y :=
      contMDiff_pi_space.2 fun i =>
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have hd' {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {y : E} (hy : y ∈ c.target) :
        fderiv ℝ (u ∘ c.symm) y = A y fun i => frameDeriv e i u (c.symm y) := by
      rw [← hAL y hy (fderiv ℝ _ y)]
      exact congrArg (A y) (funext fun i => fderiv_comp_extChartAt_symm_chartVectorField (e i) x hy
        (hu.mdifferentiableAt (by simp)))
    have h1 := ih (fun a => hd (hf a)) (hd hg) fun k => isSupClose_pi he (fun a => hd (hf a))
      (fun _ => hd hg) fun i => (h (k + 1)).frameDeriv he hf (fun _ => hg) i
    have h2 : DerivsTendsto l j (fun _ => A) A (Metric.ball (c x) r) := fun _ _ ε hε =>
      Eventually.of_forall fun _ y _ => by
        rw [sub_self, show (0 : E → (ι → V) →L[ℝ] E →L[ℝ] V) = fun _ => 0 from rfl,
          iteratedFDeriv_fun_zero]
        simpa using hε
    have h3 := h2.prodMk h1 Metric.isOpen_ball (Eventually.of_forall fun _ => hA.mono hB)
      (hA.mono hB) (Eventually.of_forall fun a => (hs (hd (hf a))).mono hB) ((hs (hd hg)).mono hB)
    refine (derivsTendsto_succ_iff Metric.isOpen_ball (Eventually.of_forall fun a =>
      (hs (hf a)).mono hB) ((hs hg).mono hB)).2 ⟨(ih hf hg h).of_le j.zero_le, ?_⟩
    exact (DerivsTendsto.comp j (Φ := fun p : ((ι → V) →L[ℝ] E →L[ℝ] V) × (ι → V) => p.1 p.2)
      Metric.isOpen_ball (isCompact_closedBall (c x) r) Metric.ball_subset_closedBall
      (isOpen_extChartAt_target x) (hrK.trans inter_subset_left) (hA.prodMk (hs (hd hg)))
      isOpen_univ (contDiff_fst.clm_apply contDiff_snd).contDiffOn (mapsTo_univ _ _)
      (Eventually.of_forall fun a => (hA.prodMk (hs (hd (hf a)))).mono hB) h3).2.congr
        Metric.isOpen_ball (Eventually.of_forall fun a y hy => hd' (hf a) (hB hy))
        fun y hy => hd' hg (hB hy)

/-- **Cauchy sequences.**  Functions which are a Cauchy sequence in square mean, with all
derivatives along the frame, on the compact subsets of an open set converge there. -/
theorem exists_tendstoNearM [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [SigmaCompactSpace M] {U : Set M} (hU : IsOpen U) {f : ℕ → M → V}
    (hf : ∀ n, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, V) ∞ (f n) x) (h : ∀ k, ∀ K ⊆ U, IsCompact K →
      Tendsto (fun p : ℕ × ℕ => sobolevSize e K k (f p.1 - f p.2)) atTop (𝓝 0)) :
    ∃ g : M → V, ∀ x ∈ U, TendstoNearM I atTop f g x := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := FiniteDimensional.complete ℝ V
  refine ⟨fun x => limUnder atTop fun n => f n x, fun x hx => ?_⟩
  obtain ⟨θ, -, hθU⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨O, hO1, hO, hxO⟩ := eventually_nhds_iff.1 θ.eventuallyEq_one
  have hOU : O ⊆ U := fun y hy => hθU (subset_tsupport _ (by simp [hO1 y hy]))
  have hs (n : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ fun y => θ y • f n y := by
    refine contMDiff_of_tsupport fun y hy => θ.contMDiffAt.smul (hf n y (hθU ?_))
    exact closure_mono (Function.support_smul_subset_left _ _) hy
  have heq (n : ℕ) : EqOn (f n) (fun y => θ y • f n y) O := fun y hy => by simp [hO1 y hy]
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO hxO
  have h1 (k : ℕ) (K' : Set M) (hK'O : K' ⊆ O) (hK' : IsCompact K') :
      IsSupCauchy e K' k fun n y => θ y • f n y := by
    obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK' hO hK'O
    refine isSupCauchy_of_sobolevSize he hs hK' hKL
      ((h (k + finrank ℝ E) L (hLO.trans hOU) hL).congr fun p => ?_)
    exact sobolevSize_congr_of_subset hL.measurableSet hO hLO
      (fun y hy => congrArg₂ (· - ·) (heq p.1 hy) (heq p.2 hy)) _
  obtain ⟨g, hg, hlim⟩ := exists_limit_of_isSupCauchy he hs hO hK.isClosed hKO h1
  have hxK' := mem_interior_iff_mem_nhds.1 hxK
  refine (tendstoNearM_of_isSupClose he hs hg hxK' fun k => hlim k K subset_rfl hK).congr
    (inter_mem hxK' (hO.mem_nhds hxO)) (Eventually.of_forall fun n y hy => heq n hy.2)
      fun y hy => ?_
  exact (((hlim 0 K subset_rfl hK).tendsto_apply hy.1).congr fun n => (heq n hy.2).symm).limUnder_eq

end FurtherProofs.MonopoleKnot
