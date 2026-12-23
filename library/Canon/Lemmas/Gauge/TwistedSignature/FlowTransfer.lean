/-
Spectral flows modulo four on closed three-manifolds.
-/
import Canon.Lemmas.Gauge.TwistedSignature.FlowExistence
import Canon.Lemmas.Gauge.TwistedSignature.SectionRealisation

/-!
# Spectral flows modulo four on closed three-manifolds

On a closed oriented Riemannian three-manifold the twisted operators with quaternion and with real
values have regular realisations, so every `SU(2)` connection has a class of spectral flow, and
its class modulo four depends on the gauge class only, for every metric.

## Main results

* `Gauge.exists_isSpectralFlow_closed`: existence of the class of spectral flow.
* `Gauge.IsSpectralFlow.castHom_eq_of_gaugeEquivalent_closed`: gauge invariance modulo four.
-/

open MeasureTheory
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {A A' : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

variable (g o) in
/-- **Existence of the spectral flow** on a closed three-manifold, for every metric. -/
theorem exists_isSpectralFlow_closed
    (A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ i : ZMod 8, IsSpectralFlow g o A i :=
  letI := (pairCharts g o ℍ[ℝ]).normedAddCommGroup volume
  letI := (pairCharts g o ℍ[ℝ]).innerProductSpace volume
  exists_isSpectralFlow (pairRealisation g o ℍ[ℝ]) A

/-- **Gauge invariance modulo four** on a closed three-manifold. -/
theorem IsSpectralFlow.castHom_eq_of_gaugeEquivalent_closed (h : GaugeEquivalent A A')
    {i i' : ZMod 8} (hi : IsSpectralFlow g o A i) (hi' : IsSpectralFlow g o A' i') :
    ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) i' =
      ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) i :=
  letI := (pairCharts g o ℍ[ℝ]).normedAddCommGroup volume
  letI := (pairCharts g o ℍ[ℝ]).innerProductSpace volume
  letI := (pairCharts g o ℝ).normedAddCommGroup volume
  letI := (pairCharts g o ℝ).innerProductSpace volume
  castHom_eq_of_gaugeEquivalent (pairRealisation g o ℍ[ℝ]) (pairRealisation g o ℝ) h hi hi'

/-- Classes that agree modulo four have representatives congruent modulo four. -/
theorem val_modEq_of_castHom_eq {i i' : ZMod 8}
    (h : ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) i' =
      ZMod.castHom (show 4 ∣ 8 by norm_num) (ZMod 4) i) :
    (i'.val : ℤ) ≡ i.val [ZMOD 4] := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← ZMod.natCast_val] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).1 (by exact_mod_cast h)

end Gauge

end
