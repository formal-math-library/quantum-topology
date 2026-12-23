/-
Covariant derivatives and curvatures for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyBundle

/-!
# Sections for a family of metrics

The covariant derivatives of the sections of a smooth family, each taken in the bundle for another
metric of a smooth family, form a smooth family.  The curvatures of a smooth family of bundles are
smooth in the gauges.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.isSmoothFamily_gradient`: covariant
  derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.contMDiffOn_gaugeCurvature`: curvatures.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle.IsFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : ∀ s, MetricBundle (T.stretch (G s)) V} (hB : IsFamily B)
  (hG : MetricFrame.IsSmoothFamily G)
include hB hG

/-- **The covariant derivatives for the metrics of a smooth family** form a smooth family. -/
theorem isSmoothFamily_gradient {F : MetricBundle T V}
    (h : ∀ s (k : T.Index) x, (B s).turn k x = F.turn k x) {f : P → M → V}
    (hf : F.IsSmoothFamily univ f) :
    F.forms.IsSmoothFamily univ fun s => (B s).gradient (f s) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro k
  have hO := (isOpen_univ (X := P)).prod (T.isOpen_source k)
  have h1 (i : Fin n) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
      (fun z : P × M => (B z.1).gaugeForm k i z.2 (F.read k (f z.1) z.2)) (univ ×ˢ T.source k) :=
    fun z hz => ((contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p =>
      (hB k i p).contMDiffAt (hO.mem_nhds hz)).clm_apply
        ((hf k).contMDiffAt (hO.mem_nhds hz))).contMDiffWithinAt
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2 fun i =>
    (hG.contMDiffOn_frameDeriv (hf k) i).add (h1 i))).congr fun z hz => PiLp.ext fun i => ?_
  let k' : (T.stretch (G z.1)).Index := k
  have h2 : (B z.1).read k' (f z.1) = F.read k (f z.1) := funext fun y =>
    congrArg (fun L : V ≃ₗᵢ[ℝ] V => L (f z.1 y)) (h z.1 k y)
  have h3 : (B z.1).IsDiffAt (f z.1) z.2 := by
    refine (isDiffAt_iff (k := k') hz.2).2 ?_
    rw [h2]
    exact (isDiffAt_iff hz.2).1 ((hf.isSmooth (mem_univ z.1)).isDiffAt z.2)
  have h4 := forms_read_gradient (k := k') hz.2 h3 i
  rw [h2] at h4
  refine Eq.trans ((F.forms_turn_apply k z.2 _ i).trans (Eq.trans ?_
    ((B z.1).forms_turn_apply k' z.2 _ i).symm)) h4
  rw [h]
  rfl

/-- The curvature of a smooth family of bundles in a gauge. -/
theorem contMDiffOn_gaugeCurvature (k : T.Index) (i j : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun z : P × M => (B z.1).gaugeCurvature k i j z.2) (univ ×ˢ T.source k) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro z hz
  have hO := ((isOpen_univ (X := P)).prod (T.isOpen_source k)).mem_nhds hz
  have h1 (i : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun z : P × M => (B z.1).gaugeForm k i z.2) z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => (hB k i p).contMDiffAt hO
  have h2 (i j : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z : P × M =>
      (frameDeriv ((T.stretch (G z.1)).gauge k) i ((B z.1).gaugeForm k j) z.2 : V →L[ℝ] V)) z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => by
      refine ((hG.contMDiffOn_frameDeriv (hB k j p) i).contMDiffAt hO).congr_of_eventuallyEq ?_
      filter_upwards [hO] with y hy
      exact (frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ V p)
        (((B y.1).contMDiffAt_gaugeForm hy.2 j).mdifferentiableAt (by simp))).symm
  exact ((((h2 i j).sub (h2 j i)).add (((h1 i).clm_comp (h1 j)).sub ((h1 j).clm_comp (h1 i)))).sub
    (contMDiffAt_finsetSum fun m _ => ((hG.contMDiffOn_bracket k i j m).contMDiffAt hO).smul
      (h1 m))).contMDiffWithinAt

end FurtherProofs.InstantonKnot.MetricBundle.IsFamily
