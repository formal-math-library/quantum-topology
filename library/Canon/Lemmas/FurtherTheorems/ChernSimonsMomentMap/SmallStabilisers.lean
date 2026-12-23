/-
Connections whose stabiliser is as small as possible.
-/
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected
import Canon.Lemmas.ChernSimons.SurfaceGauge

/-!
# Connections with the smallest stabiliser

The transforms of a connection with the smallest stabiliser have it too, and two gauge
transformations with the same effect on such a connection differ by a locally constant central one.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.hasSmallestStabiliser_of_isPullback`
* `FurtherTheorems.ChernSimonsMomentMap.exists_central_of_isPullback`
-/

open Bundle MulOpposite Set ChernSimons ChernSimons.SurfaceBundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {φ ψ : P.Gauge} {A' A : P.Connection}

/-- The transforms of a connection with the smallest stabiliser have it too. -/
theorem hasSmallestStabiliser_of_isPullback (h : P.IsPullback φ A' A)
    (hA : P.HasSmallestStabiliser A) : P.HasSmallestStabiliser A' := by
  refine fun ψ => ⟨fun hψ => ?_, fun hψ => hψ.isPullback A'⟩
  obtain ⟨c, hc, he⟩ := (hA (gaugeTrans (gaugeSymm φ) (gaugeTrans ψ φ))).1
    (IsPullback.trans (φ := gaugeTrans ψ φ) (ψ := gaugeSymm φ) (fun _ => rfl)
      (IsPullback.trans (fun _ => rfl) h hψ) h.symm)
  refine ⟨c, hc, fun q => φ.toDiffeomorph.injective ?_⟩
  have e := he (φ.toDiffeomorph q)
  rw [φ.proj_apply] at e
  exact (congrArg (fun p => φ.toDiffeomorph (ψ.toDiffeomorph p))
    (φ.toDiffeomorph.symm_apply_apply q).symm).trans (e.trans (φ.map_smul _ q).symm)

/-- Gauge transformations with the same effect on a connection with the smallest stabiliser differ
by a locally constant central one. -/
theorem exists_central_of_isPullback (hA : P.HasSmallestStabiliser A) (hφ : P.IsPullback φ A' A)
    (hψ : P.IsPullback ψ A' A) : ∃ c : LocallyConstant P.surface.carrier G,
      (∀ x, c x ∈ Subgroup.center G) ∧
        ∀ q, φ.toDiffeomorph q = op (c (P.bundle.proj q)) • ψ.toDiffeomorph q := by
  obtain ⟨c, hc, he⟩ := (hA (gaugeTrans (gaugeSymm ψ) φ)).1
    (IsPullback.trans (φ := φ) (ψ := gaugeSymm ψ) (fun _ => rfl) hφ hψ.symm)
  refine ⟨c, hc, fun q => ?_⟩
  have e := he (ψ.toDiffeomorph q)
  rw [ψ.proj_apply] at e
  exact (congrArg φ.toDiffeomorph (ψ.toDiffeomorph.symm_apply_apply q).symm).trans e

end FurtherTheorems.ChernSimonsMomentMap
