/-
Identifications of sums of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod

/-!
# Identifications of sums

A partial diffeomorphism which identifies two pairs of bundles identifies their sums.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.prod`: the sums are identified.
-/

open scoped Manifold ContDiff
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F' : MetricBundle T' V} {F : MetricBundle T V} {G' : MetricBundle T' V'} {G : MetricBundle T V'}

omit [IsManifold I' ∞ N] in
private theorem frameDeriv_apply {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : N → B →L[ℝ] W} {x : N}
    (hf : ContMDiffAt I' 𝓘(ℝ, B →L[ℝ] W) ∞ f x) {ι : Type*} {e : ι → (x : N) → TangentSpace I' x}
    (i : ι) (p : B) : frameDeriv e i f x p = frameDeriv e i (fun y => f y p) x :=
  (frameDeriv_clm_apply e i (.apply ℝ W p) (hf.mdifferentiableAt (by simp))).symm

/-- **Identified bundles have identified sums.** -/
theorem IsIdentification.prod (h : F'.IsIdentification F j) (h' : G'.IsIdentification G j) :
    (F'.prod G').IsIdentification (F.prod G) j := by
  have hs {k : T.Index} {l : T'.Index} {x : N} (hx : x ∈ j.source) (hk : j x ∈ T.source k)
      (hl : x ∈ T'.source l) :
      ContMDiffAt I' 𝓘(ℝ, WithLp 2 (V × V') →L[ℝ] WithLp 2 (V × V')) ∞
        ((F'.prod G').transition (F.prod G) j k l) x :=
    contMDiffAt_clm_of_apply fun p =>
      (prodContinuousLinearEquiv 2 ℝ V V').symm.contDiff.contMDiff.contMDiffAt.comp x
        (((h.contMDiffAt_transition hx hk hl).clm_apply contMDiffAt_const).prodMk_space
          ((h'.contMDiffAt_transition hx hk hl).clm_apply contMDiffAt_const))
  refine ⟨h.toIsIdentification, hs, fun {k l x} i p hx hk hl => ?_⟩
  have h2 := ((hs hx hk hl).clm_apply (contMDiffAt_const (c := p))).mdifferentiableAt
    (I' := 𝓘(ℝ, WithLp 2 (V × V'))) (by simp)
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · refine (h.transition_form i p.fst hx hk hl).trans (congrArg (· + _) ?_)
    rw [frameDeriv_apply (h.contMDiffAt_transition hx hk hl), frameDeriv_apply (hs hx hk hl)]
    exact frameDeriv_clm_apply T'.frame i (fstL 2 ℝ V V') h2
  · refine (h'.transition_form i p.snd hx hk hl).trans (congrArg (· + _) ?_)
    rw [frameDeriv_apply (h'.contMDiffAt_transition hx hk hl), frameDeriv_apply (hs hx hk hl)]
    exact frameDeriv_clm_apply T'.frame i (sndL 2 ℝ V V') h2

end FurtherProofs.InstantonKnot.MetricBundle
