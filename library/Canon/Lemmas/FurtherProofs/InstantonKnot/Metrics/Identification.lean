/-
Identifications of manifolds with other metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# Identifications and change of the metric

If parts of two manifolds with bundles are identified and the metrics are changed in the same way,
the parts are still identified.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.stretch`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {G : T.Stretch} {G' : T'.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F' : MetricBundle T' V}
  {F : MetricBundle T V}

/-- Manifolds are identified after the metrics are changed in the same way. -/
theorem MetricFrame.IsIdentification.stretch (h : T'.IsIdentification T j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) :
    (T'.stretch G').IsIdentification (T.stretch G) j where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame i x hx := by
    show mfderiv I' I j x (∑ l, G'.toFun x i l • T'.frame l x) =
      ∑ l, G.toFun (j x) i l • T.frame l (j x)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, h.mfderiv_frame l x hx, hG x hx]

/-- **Bundles are identified** after the metrics are changed in the same way. -/
theorem MetricBundle.IsIdentification.stretch (h : F'.IsIdentification F j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = G'.toFun x) :
    (F'.stretch G').IsIdentification (F.stretch G) j where
  toIsIdentification := h.toIsIdentification.stretch hG
  contMDiffAt_transition := h.contMDiffAt_transition
  transition_form {k l x} i p hx hk hl := by
    change F'.transition F j k l x ((∑ m, G'.toFun x i m • F'.form l m x) p) =
      frameDeriv (T'.stretch G').frame i (F'.transition F j k l) x p +
        (∑ m, G.toFun (j x) i m • F.form k m (j x)) (F'.transition F j k l x p)
    have h1 : frameDeriv (T'.stretch G').frame i (F'.transition F j k l) x =
        ∑ m, G'.toFun x i m • frameDeriv T'.frame m (F'.transition F j k l) x :=
      (map_sum (mfderiv I' 𝓘(ℝ, V →L[ℝ] V) (F'.transition F j k l) x)
        (fun m => G'.toFun x i m • T'.frame m x) Finset.univ).trans
          (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
    simp only [h1, hG x hx, LinearMap.sum_apply, LinearMap.smul_apply, sum_apply, smul_apply,
      map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, h.transition_form _ p hx hk hl]

end FurtherProofs.InstantonKnot
