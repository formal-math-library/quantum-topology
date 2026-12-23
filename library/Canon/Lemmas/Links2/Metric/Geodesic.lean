/-
Geodesic paths as maps of the line, and Busemann functions as limits and as infima.
-/
import Canon.Published2.Metric.Geodesic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Real

/-!
# Geodesic paths and Busemann functions

* A geodesic path is given by the values on `[0, 1]` of a map of the real line.
* The limit that defines the Busemann function of a geodesic ray exists and is an infimum.
-/

namespace Published2.Metric

open Filter Topology
open scoped NNReal

section Path

variable {X : Type*} [PseudoMetricSpace X] {x y : X}

/-- The values on `[0, 1]` of a map `c` of the real line are those of a geodesic path from `x` to
`y` exactly when `c` has the ends and the distances of such a path. -/
theorem exists_isGeodesicPath_iff {c : ℝ → X} :
    (∃ γ : Path x y, (∀ t, γ t = c t) ∧ IsGeodesicPath γ) ↔ c 0 = x ∧ c 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (c s) (c t) = |s - t| * dist x y := by
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨(hγ 0).symm.trans γ.source, (hγ 1).symm.trans γ.target, fun s hs t ht =>
      (congrArg₂ dist (hγ ⟨s, hs⟩) (hγ ⟨t, ht⟩)).symm.trans (h _ _)⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨⟨fun t => c t, ?_⟩, h0, h1⟩, fun _ => rfl, fun s t => h s s.2 t t.2⟩
    exact (LipschitzWith.of_dist_le_mul (K := nndist x y) fun s t : unitInterval =>
      ((h s s.2 t t.2).trans (mul_comm _ _)).le).continuous

end Path

variable {X : Type*} [PseudoMetricSpace X] {c : ℝ≥0 → X}

/-- Along a geodesic ray the distance to a point grows at most as fast as the time. -/
theorem IsGeodesicRay.antitone_dist_sub (hc : IsGeodesicRay c) (x : X) :
    Antitone fun t : ℝ≥0 => dist x (c t) - t := by
  intro s t hst
  have h := dist_triangle x (c s) (c t)
  rw [hc.dist_eq, dist_comm s t, NNReal.dist_eq,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))] at h
  show dist x (c t) - t ≤ dist x (c s) - s
  linarith

/-- The differences of distance and time are bounded from below along a geodesic ray. -/
theorem IsGeodesicRay.bddBelow_dist_sub (hc : IsGeodesicRay c) (x : X) :
    BddBelow (Set.range fun t : ℝ≥0 => dist x (c t) - t) := by
  refine ⟨-dist x (c 0), ?_⟩
  rintro _ ⟨t, rfl⟩
  have h := dist_triangle_left (c 0) (c t) x
  rw [hc.dist_eq, dist_comm, NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq] at h
  show -dist x (c 0) ≤ dist x (c t) - t
  linarith

/-- The Busemann function of a geodesic ray is the infimum of the differences of distance and
time. -/
theorem IsGeodesicRay.busemann_eq_iInf (hc : IsGeodesicRay c) (x : X) :
    busemann c x = ⨅ t : ℝ≥0, (dist x (c t) - t) :=
  (tendsto_atTop_ciInf (hc.antitone_dist_sub x) (hc.bddBelow_dist_sub x)).limUnder_eq

/-- The limit that defines the Busemann function of a geodesic ray exists. -/
theorem IsGeodesicRay.tendsto_busemann (hc : IsGeodesicRay c) (x : X) :
    Tendsto (fun t : ℝ≥0 => dist x (c t) - t) atTop (𝓝 (busemann c x)) := by
  rw [hc.busemann_eq_iInf]
  exact tendsto_atTop_ciInf (hc.antitone_dist_sub x) (hc.bddBelow_dist_sub x)

end Published2.Metric
