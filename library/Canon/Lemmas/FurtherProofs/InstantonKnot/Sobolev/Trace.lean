/-
Restrictions of sections of class `L²_1` over a cylinder to the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.ParallelMap
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Restrictions to the slices of a cylinder

A section of class `L²_1` over the cylinder of a closed manifold is a continuous path of square
integrable sections over the slice.

## Main definition

* `FurtherProofs.InstantonKnot.SmoothSection.toLp`: smooth sections as elements of `L²`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_trace`: the restriction to the slices.
* `FurtherProofs.InstantonKnot.IsParallel.exists_trace`: its form for bundles over the cylinder
  with a parallel linear map to a bundle which comes from the slice.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The values of a path are bounded by the square integrals of the path and its derivative. -/
theorem norm_sq_le_integral_add {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {p p' : ℝ → W} (h : ∀ t, HasDerivAt p (p' t) t) (hc : Continuous p')
    (hp : Integrable fun t => ‖p t‖ ^ 2) (hp' : Integrable fun t => ‖p' t‖ ^ 2) (t : ℝ) :
    ‖p t‖ ^ 2 ≤ 2 * ∫ s, (‖p s‖ ^ 2 + ‖p' s‖ ^ 2) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  have hpi (a b : ℝ) : IntervalIntegrable (fun s => ‖p s‖ ^ 2) volume a b :=
    (hpc.norm.pow 2).intervalIntegrable a b
  have h1 : ∀ s ∈ Icc t (t + 1), ‖p t‖ ^ 2 ≤ ‖p s‖ ^ 2 + ∫ s, (‖p s‖ ^ 2 + ‖p' s‖ ^ 2) := by
    intro s hs
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (h r).norm_sq)
      ((continuous_const.mul (hpc.inner hc)).intervalIntegrable t s)
    have h3 : -∫ r in t..s, 2 * ⟪p r, p' r⟫ ≤ ∫ s, (‖p s‖ ^ 2 + ‖p' s‖ ^ 2) := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hs.1]
      refine (setIntegral_mono_on ?_ (hp.add hp').integrableOn measurableSet_Ioc
        fun r _ => ?_).trans (setIntegral_le_integral (hp.add hp') (ae_of_all _ fun r =>
          add_nonneg (sq_nonneg _) (sq_nonneg _)))
      · exact (continuous_const.mul (hpc.inner hc)).neg.integrableOn_Ioc
      · have h4 := abs_real_inner_le_norm (p r) (p' r)
        dsimp only [Pi.add_apply]
        nlinarith [neg_abs_le ⟪p r, p' r⟫, sq_nonneg (‖p r‖ - ‖p' r‖)]
    linarith
  have h2 : ∫ _ in t..t + 1, ‖p t‖ ^ 2 ≤
      ∫ s in t..t + 1, (‖p s‖ ^ 2 + ∫ s, (‖p s‖ ^ 2 + ‖p' s‖ ^ 2)) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hpi _ _).add intervalIntegrable_const) h1
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hpi _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left, one_smul,
    one_smul, intervalIntegral.integral_of_le (by linarith)] at h2
  have h3 := setIntegral_le_integral (s := Ioc t (t + 1)) hp (ae_of_all _ fun r => sq_nonneg ‖p r‖)
  have h4 : ∫ s, ‖p s‖ ^ 2 ≤ ∫ s, (‖p s‖ ^ 2 + ‖p' s‖ ^ 2) :=
    integral_mono hp (hp.add hp') fun r => le_add_of_nonneg_right (sq_nonneg ‖p' r‖)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

variable (F) in
/-- Smooth sections as elements of `L²`. -/
def SmoothSection.toLp : SmoothSection F →ₗᵢ[ℝ] Lp V 2 T.volume where
  toFun u := (u.isSmooth.memLp 2 (.of_compactSpace _)).toLp u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      L2.inner_def]
    refine integral_congr_ae ((u.isSmooth.memLp 2 (.of_compactSpace _)).coeFn_toLp.mono
      fun y hy => ?_)
    exact congrArg (fun v => ⟪v, v⟫) hy

theorem SmoothSection.coeFn_toLp (u : SmoothSection F) :
    SmoothSection.toLp F u =ᵐ[T.volume] u :=
  (u.isSmooth.memLp 2 (.of_compactSpace _)).coeFn_toLp

namespace MetricBundle

variable {u : ℝ × N → V}

/-- The square of the norm of a slice. -/
theorem IsSmooth.norm_path_sq (hu : F.cylinder.IsSmooth u) (t : ℝ) :
    ‖hu.path t‖ ^ 2 = ∫ y, ‖u (t, y)‖ ^ 2 ∂T.volume := by
  simp only [← real_inner_self_eq_norm_sq, SmoothSection.inner_def, path_apply]

/-- **The slices of a section of class `L²_1`** are bounded in `L²`. -/
theorem IsJet.norm_path_le {J : JetSpace T.cylinder V} (hJ : F.cylinder.IsJet J u) (t : ℝ) :
    ‖hJ.isSmooth.path t‖ ≤ 2 * ‖J‖ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have hu := hJ.isSmooth
  have h1 : MemLp u 2 T.cylinder.volume := (Lp.memLp J.fst).ae_eq hJ.fst_ae_eq
  have h2 : MemLp (F.cylinder.gradient u) 2 T.cylinder.volume := (Lp.memLp J.snd).ae_eq hJ.snd_ae_eq
  have h3 : MemLp (F.cylinder.deriv 0 u) 2 T.cylinder.volume :=
    (PiLp.proj 2 (fun _ : Fin (n + 1) => V) 0 : _ →L[ℝ] V).comp_memLp' h2
  have hi {f : ℝ × N → V} (hf : MemLp f 2 T.cylinder.volume) :
      Integrable (fun p => ‖f p‖ ^ 2) (Measure.prod MeasureTheory.volume T.volume) :=
    T.volume_cylinder ▸ hf.norm.integrable_sq
  have hn {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (f : Lp W 2 T.cylinder.volume) : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂T.cylinder.volume := by
    simp only [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h4 := norm_sq_le_integral_add hu.hasDerivAt_path
    (continuous_iff_continuousAt.2 fun t => (hu.cylinder_deriv_zero.hasDerivAt_path t).continuousAt)
    (by simpa only [IsSmooth.norm_path_sq] using (hi h1).integral_prod_left)
    (by simpa only [IsSmooth.norm_path_sq] using (hi h3).integral_prod_left) t
  simp only [IsSmooth.norm_path_sq] at h4
  rw [integral_add (hi h1).integral_prod_left (hi h3).integral_prod_left, ← integral_prod _ (hi h1),
    ← integral_prod _ (hi h3), ← T.volume_cylinder] at h4
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h5 : ∫ p, ‖F.cylinder.deriv 0 u p‖ ^ 2 ∂T.cylinder.volume ≤ ‖J.snd‖ ^ 2 := by
    rw [hn]
    refine integral_mono_ae h3.norm.integrable_sq (Lp.memLp J.snd).norm.integrable_sq
      (hJ.snd_ae_eq.mono fun p hp => ?_)
    simp only [hp]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (F.cylinder.gradient u p) 0) 2
  have h6 : ∫ p, ‖u p‖ ^ 2 ∂T.cylinder.volume = ‖J.fst‖ ^ 2 := by
    rw [hn]
    exact integral_congr_ae (hJ.fst_ae_eq.mono fun p hp => by simp only [hp])
  rw [hu.norm_path_sq, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  have h7 := sq_nonneg ‖J.fst‖
  have h8 := sq_nonneg ‖J.snd‖
  change _ ≤ 2 ^ 2 * (‖J.fst‖ ^ 2 + ‖J.snd‖ ^ 2)
  linarith

omit [MeasurableSpace N] [BorelSpace N] in
/-- The path of a smooth section is continuous. -/
private theorem IsSmooth.continuous_path (hu : F.cylinder.IsSmooth u) : Continuous hu.path :=
  continuous_iff_continuousAt.2 fun t => (hu.hasDerivAt_path t).continuousAt

variable (F) in
/-- The path of a smooth section as a continuous function with values in `L²`. -/
private def smoothTrace (K : Set ℝ) :
    F.cylinder.smoothSections →ₗ[ℝ] C(K, Lp V 2 T.volume) where
  toFun w := ⟨fun t => SmoothSection.toLp F ((isJet_smoothJet w).isSmooth.path t),
    (SmoothSection.toLp F).continuous.comp
      ((isJet_smoothJet w).isSmooth.continuous_path.comp continuous_subtype_val)⟩
  map_add' w v := ContinuousMap.ext fun t => map_add (SmoothSection.toLp F)
    ((isJet_smoothJet w).isSmooth.path t) ((isJet_smoothJet v).isSmooth.path t)
  map_smul' c w := ContinuousMap.ext fun t => map_smul (SmoothSection.toLp F) c
    ((isJet_smoothJet w).isSmooth.path t)

private theorem norm_smoothTrace_le {K : Set ℝ} [CompactSpace K] (w : F.cylinder.smoothSections) :
    ‖F.smoothTrace K w‖ ≤ 2 * ‖F.cylinder.smoothJet w‖ :=
  (ContinuousMap.norm_le _ (by positivity)).2 fun t =>
    ((SmoothSection.toLp F).norm_map _).trans_le ((isJet_smoothJet w).norm_path_le t)

variable (F) in
/-- **Sections of class `L²_1` over a cylinder** are continuous paths in `L²` of the slice. -/
theorem exists_trace (K : Set ℝ) [CompactSpace K] :
    ∃ τ : F.cylinder.jets →L[ℝ] C(K, Lp V 2 T.volume), ∀ (J : F.cylinder.jets) (u : ℝ × N → V),
      F.cylinder.IsJet J.1 u → ∀ t : K, τ J t =ᵐ[T.volume] fun y => u (t, y) := by
  refine ⟨(F.smoothTrace K).extendOfNorm F.cylinder.smoothJet, fun J u hJ t => ?_⟩
  have h1 : F.cylinder.smoothJet ⟨u, J, hJ⟩ = J :=
    Subtype.ext ((isJet_smoothJet ⟨u, J, hJ⟩).eq hJ)
  have h2 := LinearMap.extendOfNorm_eq (denseRange_smoothJet (F := F.cylinder))
    ⟨2, norm_smoothTrace_le (K := K)⟩ ⟨u, J, hJ⟩
  rw [h1] at h2
  rw [h2]
  exact SmoothSection.coeFn_toLp _

end MetricBundle

/-- **Restriction to the slices** for a bundle over the cylinder, after linear maps of which the
first is parallel. -/
theorem IsParallel.exists_trace {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {G : MetricBundle T.cylinder W} {L : W →L[ℝ] V}
    (hL : IsParallel G F.cylinder L) {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (p : V →L[ℝ] V') (K : Set ℝ) [CompactSpace K] :
    ∃ τ : G.jets →L[ℝ] C(K, Lp V' 2 T.volume), ∀ (J : G.jets) (u : ℝ × N → W),
      G.IsJet J.1 u → ∀ t : K, τ J t =ᵐ[T.volume] fun y => p (L (u (t, y))) := by
  obtain ⟨Φ, -, hΦ, -⟩ := hL.isJetField.exists_jetMap
  obtain ⟨τ, hτ⟩ := F.exists_trace K
  refine ⟨(p.compLpL 2 T.volume).compLeftContinuous ℝ K ∘L τ ∘L Φ, fun J u hJ t => ?_⟩
  filter_upwards [hτ _ _ (hΦ J u hJ) t, p.coeFn_compLp (τ (Φ J) t)] with y h1 h2
  exact h2.trans (congrArg p h1)

end FurtherProofs.InstantonKnot
