/-
The stable and unstable manifolds of a vector field and its flow.
-/
import Canon.Lemmas.Links2.Morse.LinearField
import Canon.Lemmas.Links2.Morse.Trajectory
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Stable manifolds and the flow

If every point has an orbit of the vector field `X` for all times, then the stable manifold of `p`
consists of the points whose orbits tend to `p`, and the unstable manifold of those whose orbits
come from `p`.

## Main results

* `Published2.Links.Morse.mem_stableManifold_iff_tendsto`: the stable manifold.
* `Published2.Links.Morse.mem_unstableManifold_iff_tendsto`: the unstable manifold.
-/

open Set Filter Published2.Morse
open scoped Manifold Topology

namespace Published2.Links.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] [T2Space M]
  {X : ∀ x : M, TangentSpace I x}
  (hX : ContMDiff I I.tangent 1 fun x => (⟨x, X x⟩ : TangentBundle I M)) {φ : ℝ → M → M}
  (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) {p x : M}
include hX h0 hφ

/-- A point lies in the stable manifold of `p` exactly if its orbit tends to `p`. -/
theorem mem_stableManifold_iff_tendsto :
    x ∈ stableManifold X p ↔ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  refine ⟨?_, fun h => ⟨fun t => φ t x, h0 x, (hφ x).isMIntegralCurveOn _, h⟩⟩
  rintro ⟨γ, hγ0, hγ, hlim⟩
  have h := eqOn_Ici_of_isMIntegralCurveOn hX hγ ((hφ x).isMIntegralCurveOn _)
    (hγ0.trans (h0 x).symm)
  exact hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => h ht)

/-- A point lies in the unstable manifold of `p` exactly if its orbit comes from `p`. -/
theorem mem_unstableManifold_iff_tendsto :
    x ∈ unstableManifold X p ↔ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  -- time is reversed
  rw [← stableManifold_neg, mem_stableManifold_iff_tendsto hX.neg_section (φ := fun t => φ (-t))
    (fun x => by rw [neg_zero, h0]) fun x => ?_]
  · exact ⟨fun h => by simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop,
      fun h => h.comp tendsto_neg_atTop_atBot⟩
  · have h := (hφ x).comp_mul (-1)
    rw [neg_smul, one_smul] at h
    simpa [Function.comp_def] using h

end Published2.Links.Morse
