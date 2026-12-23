import Canon.Lemmas.Links2.Metric.Geodesic
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Line
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Busemann functions of rays

A proof on the geometrisation of 3-manifolds takes for the Busemann function of a ray the infimum of
`d(x, γ n) - n` over the natural numbers.  The official function is the limit for all times.  For a
geodesic ray the two agree.

## Main results

* `Published3.Links.BusemannFunction.isGeodesicRay_iff`: the rays of the proof.
* `Published3.Links.BusemannFunction.busemann_eq`: the two functions agree on geodesic rays.
-/

open Filter
open scoped NNReal

namespace Published3.Links.BusemannFunction

open Published2.Metric

variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- The rays of the proof are parametrised by the real line, and their values at negative times do
not matter. -/
theorem isGeodesicRay_iff : IsGeodesicRay (fun t : ℝ≥0 => γ t) ↔
    ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s - t| :=
  isometry_iff_dist_eq.trans
    ⟨fun h s t hs ht => h ⟨s, hs⟩ ⟨t, ht⟩, fun h s t => h s t s.2 t.2⟩

/-- The Busemann function of a geodesic ray in the proof is the official one. -/
theorem busemann_eq (hγ : IsGeodesicRay fun t : ℝ≥0 => γ t) (x : X) :
    LocalModels.busemann γ x = busemann (fun t : ℝ≥0 => γ t) x := by
  refine tendsto_nhds_unique (tendsto_atTop_ciInf
    (fun m n h => hγ.antitone_dist_sub x (Nat.cast_le.2 h)) ((hγ.bddBelow_dist_sub x).mono ?_))
    ((hγ.tendsto_busemann x).comp tendsto_natCast_atTop_atTop)
  rintro _ ⟨n, rfl⟩
  exact ⟨n, rfl⟩

end Published3.Links.BusemannFunction
