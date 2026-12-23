/-
Functions which depend smoothly on a parameter, as maps to the space of bounded functions.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Smooth dependence on a parameter

Let a function of a point of a manifold depend smoothly on a parameter, together with the point.  On
a compact set it is then a smooth map of the parameter to the space of bounded functions.

## Main result

* `FurtherProofs.InstantonKnot.exists_contDiff_indicator`: the smooth map.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : P → M → Y} {s : P} {x : M}

/-- The derivative with respect to the parameter is smooth in the parameter and the point. -/
private theorem contMDiffAt_fderiv
    (hf : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞ (fun z : P × M => f z.1 z.2) (s, x)) :
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P →L[ℝ] Y) ∞
      (fun z : P × M => fderiv ℝ (fun s => f s z.2) z.1) (s, x) := by
  have h1 : ContMDiffAt ((𝓘(ℝ, P).prod I).prod 𝓘(ℝ, P)) 𝓘(ℝ, Y) ∞
      (Function.uncurry fun (z : P × M) (s : P) => f s z.2) ((s, x), s) :=
    ContMDiffAt.comp (g := fun z : P × M => f z.1 z.2) ((s, x), s) hf
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
  have h2 := ContMDiffAt.mfderiv (m := ∞) (fun (z : P × M) (s : P) => f s z.2) Prod.fst h1
    contMDiffAt_fst le_rfl
  simpa [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using h2

omit [IsManifold I ∞ M] in
private theorem contMDiffAt_apply
    (hf : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞ (fun z : P × M => f z.1 z.2) (s, x)) :
    ContDiffAt ℝ ∞ (fun s => f s x) s :=
  (hf.comp s (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {K : Set M} {μ : Measure M}

omit [IsManifold I ∞ M] in
private theorem memLp_indicator (hK : IsCompact K)
    (hf : ∀ s, ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞ (fun z : P × M => f z.1 z.2) (s, x))
    (s : P) : MemLp (K.indicator (f s)) ∞ μ := by
  have h1 : ContinuousOn (f s) K := fun x hx => ContinuousAt.continuousWithinAt
    ((hf s x hx).continuousAt.comp (f := fun x => (s, x)) (by fun_prop))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h1
  refine memLp_top_of_bound ((aestronglyMeasurable_indicator_iff hK.measurableSet).2
    (h1.aestronglyMeasurable_of_isCompact hK hK.measurableSet)) (max C 0) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (hC x hx).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

/-- The derivative of the map to the space of bounded functions. -/
private theorem hasFDerivAt_toLp [FiniteDimensional ℝ P] (hK : IsCompact K)
    (hf : ∀ s, ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞ (fun z : P × M => f z.1 z.2) (s, x))
    (s : P) (hf' : ∀ v s, ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞
      (fun z : P × M => fderiv ℝ (fun s => f s z.2) z.1 v) (s, x)) :
    ∃ L : P →L[ℝ] Lp Y ∞ μ, HasFDerivAt (fun s => (memLp_indicator (μ := μ) hK hf s).toLp _) L s ∧
      ∀ v, L v = (memLp_indicator (μ := μ) (f := fun s x => fderiv ℝ (fun s => f s x) s v) hK
        (hf' v) s).toLp _ := by
  let L : P →ₗ[ℝ] Lp Y ∞ μ :=
    { toFun := fun v => (memLp_indicator (μ := μ) (f := fun s x => fderiv ℝ (fun s => f s x) s v) hK
        (hf' v) s).toLp _
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ K <;> simp [hx]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ K <;> simp [hx] }
  refine ⟨LinearMap.toContinuousLinearMap L, ?_, fun v => rfl⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ x ∈ K,
      ‖fderiv ℝ (fun s => f s x) s' - fderiv ℝ (fun s => f s x) s‖ ≤ ε := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 := (contMDiffAt_fderiv (hf s x hx)).continuousAt
    have h3 : ContinuousAt (fun z : P × M => fderiv ℝ (fun s => f s z.2) s) (s, x) :=
      ContinuousAt.comp (g := fun z : P × M => fderiv ℝ (fun s => f s z.2) z.1)
        (f := fun z : P × M => (s, z.2)) h2 (by fun_prop)
    exact ((h2.sub h3).norm.eventually_lt_const (by simpa using hε)).mono fun z hz => hz.le
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds s hδ] with s' hs'
  have h3 (x) (hx : x ∈ K) :
      ‖f s' x - f s x - fderiv ℝ (fun s => f s x) s (s' - s)‖ ≤ ε * ‖s' - s‖ :=
    (convex_ball s δ).norm_image_sub_le_of_norm_fderiv_le' (f := fun s => f s x)
      (fun s hs => (contMDiffAt_apply (hf s x hx)).differentiableAt (by simp))
      (fun s hs => h2 s hs x hx) (Metric.mem_ball_self hδ) hs'
  show ‖(memLp_indicator (μ := μ) hK hf s').toLp _ - (memLp_indicator (μ := μ) hK hf s).toLp _ -
    (memLp_indicator (μ := μ) (f := fun r x => fderiv ℝ (fun s => f s x) r (s' - s)) hK
      (hf' (s' - s)) s).toLp _‖ ≤ _
  rw [← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_exponent_top]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x => ?_))
  by_cases hx : x ∈ K
  · simpa [hx] using h3 x hx
  · simpa [hx] using by positivity

/-- **Smooth dependence on a parameter** gives a smooth map to the space of bounded functions on a
compact set. -/
theorem exists_contDiff_indicator [FiniteDimensional ℝ P] (hK : IsCompact K)
    (hf : ∀ s, ∀ x ∈ K,
      ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞ (fun z : P × M => f z.1 z.2) (s, x)) :
    ∃ g : P → Lp Y ∞ μ, ContDiff ℝ ∞ g ∧ ∀ s, g s =ᵐ[μ] K.indicator (f s) := by
  refine ⟨fun s => (memLp_indicator (μ := μ) hK hf s).toLp _, contDiff_infty.2 fun m => ?_,
    fun s => MemLp.coeFn_toLp _⟩
  have h (f : P → M → Y) (hf : ∀ s, ∀ x ∈ K,
      ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞ (fun z : P × M => f z.1 z.2) (s, x)) (v s) :
      ∀ x ∈ K, ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, Y) ∞
        (fun z : P × M => fderiv ℝ (fun s => f s z.2) z.1 v) (s, x) := fun x hx =>
    (contMDiffAt_fderiv (hf s x hx)).clm_apply contMDiffAt_const
  induction m generalizing f with
  | zero =>
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => ?_)
    obtain ⟨L, hL, -⟩ := hasFDerivAt_toLp (μ := μ) hK hf s (h f hf)
    exact hL.continuousAt
  | succ m ih =>
    choose L hL hL' using fun s => hasFDerivAt_toLp (μ := μ) hK hf s (h f hf)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun s => (hL s).differentiableAt,
      fun h => absurd h (by simp), fun v => ?_⟩
    simp only [(hL _).fderiv, hL']
    exact ih (h f hf v)

end FurtherProofs.InstantonKnot
