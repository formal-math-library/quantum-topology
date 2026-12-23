/-
The distance of a hyperbolic manifold and the lengths of its paths.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.PathDistance
import Canon.Lemmas.Topology.Variation.LocalIsometry

/-!
# The distance of a hyperbolic manifold is at most the length of every path

The distance `Hyperbolic.ManifoldStructure.pathEDist` of a hyperbolic manifold is defined with
paths that are cut into pieces, each in the domain of one chart. This file shows that it is at
most the length of every path, when the length is measured in any way that agrees near each
parameter with the hyperbolic length in a chart.

## Main results

* `Hyperbolic.Space.exists_path_eVariationOn_eq`: two points of hyperbolic space are joined by a
  path whose length is their distance.
* `Hyperbolic.ManifoldStructure.exists_mem_nhds_pathEDist_le_edist`: near a point of the domain
  of a chart, the distance of two points of the manifold is at most the hyperbolic distance of
  their images under the chart.
* `Hyperbolic.ManifoldStructure.pathEDist_le_eVariationOn_of_eventually_eq`: the distance of the
  end points of a path is at most the total variation of every map that is, near each
  parameter, the image of the path under a chart followed by a distance-preserving map.
-/

open Set Filter Topology unitInterval
open scoped ENNReal

namespace Hyperbolic

/-- Two points of hyperbolic space of any dimension are joined by a path whose length is their
hyperbolic distance. -/
theorem Space.exists_path_eVariationOn_eq {d : ℕ} (x y : Space d) :
    ∃ γ : Path x y, eVariationOn γ univ = edist x y := by
  cases d with
  | zero =>
    obtain rfl : x = y := Subsingleton.elim _ _
    refine ⟨Path.refl x, ?_⟩
    rw [edist_self]
    exact eVariationOn.constant_on (by
      rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
      rfl)
  | succ n => exact HalfSpaceModel.exists_path_eVariationOn_eq x y

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- Near a point of the domain of a chart of a hyperbolic manifold, the distance of two points
of the manifold is at most the hyperbolic distance of their images under the chart: the
shortest path between the images stays in the image of the chart. -/
theorem ManifoldStructure.exists_mem_nhds_pathEDist_le_edist (S : ManifoldStructure d M)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) {x : M} (hx : x ∈ φ.source) :
    ∃ W ∈ 𝓝 x, W ⊆ φ.source ∧ ∀ y ∈ W, ∀ z ∈ W, S.pathEDist y z ≤ edist (φ y) (φ z) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hx)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) (ε / 3),
    inter_mem (φ.open_source.mem_nhds hx)
      ((φ.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))),
    inter_subset_left, fun y hy z hz => ?_⟩
  obtain ⟨c, hc⟩ := Space.exists_path_eVariationOn_eq (φ y) (φ z)
  have hy' : dist (φ y) (φ x) < ε / 3 := hy.2
  have hz' : dist (φ z) (φ x) < ε / 3 := hz.2
  -- the path stays in the image of the chart
  have hmem : ∀ t, c t ∈ φ.target := fun t => by
    refine hball (Metric.mem_ball.2 ?_)
    have h1 : edist (φ y) (c t) ≤ edist (φ y) (φ z) := by
      have h := eVariationOn.edist_le c (mem_univ (0 : I)) (mem_univ t)
      rw [c.source, hc] at h
      exact h
    rw [edist_dist, edist_dist] at h1
    have h2 : dist (φ y) (c t) ≤ dist (φ y) (φ z) :=
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 h1
    have h3 : dist (φ y) (φ z) ≤ dist (φ y) (φ x) + dist (φ x) (φ z) := dist_triangle _ _ _
    have h4 : dist (c t) (φ x) ≤ dist (c t) (φ y) + dist (φ y) (φ x) := dist_triangle _ _ _
    rw [dist_comm (c t) (φ y)] at h4
    rw [dist_comm (φ x) (φ z)] at h3
    linarith
  let γ : Path y z :=
    { toFun := fun t => φ.symm (c t)
      continuous_toFun := φ.continuousOn_symm.comp_continuous c.continuous hmem
      source' := by rw [c.source, φ.left_inv hy.1]
      target' := by rw [c.target, φ.left_inv hz.1] }
  have hγ : range γ ⊆ φ.source := by
    rintro _ ⟨t, rfl⟩
    exact φ.map_target (hmem t)
  have hφγ : (fun t => φ (γ t)) = c := funext fun t => φ.right_inv (hmem t)
  have h := S.pathEDist_le_eVariationOn hφ γ hγ
  rwa [hφγ, hc] at h

/-- The distance of the end points of a path in a hyperbolic manifold is at most the length of
the path, measured in any way that agrees locally with the hyperbolic length in the charts: let
`c` be a map of the unit interval to a space with a distance that is, near each parameter, the
image of the path under a chart followed by a distance-preserving map. Then the distance of
the end points is at most the total variation of `c`. -/
theorem ManifoldStructure.pathEDist_le_eVariationOn_of_eventually_eq (S : ManifoldStructure d M)
    {N : Type*} [PseudoEMetricSpace N] {x y : M} (γ : Path x y) {c : I → N}
    (h : ∀ t : I, ∃ φ ∈ S.atlas, γ t ∈ φ.source ∧ ∃ k : Space d → N, Isometry k ∧
      ∀ᶠ s in 𝓝 t, c s = k (φ (γ s))) :
    S.pathEDist x y ≤ eVariationOn c univ := by
  let g : I → S.Metrized := fun t => γ t
  have h1 : S.pathEDist x y ≤ eVariationOn g univ := by
    have h : edist (g 0) (g 1) ≤ eVariationOn g univ :=
      eVariationOn.edist_le g (mem_univ (0 : I)) (mem_univ (1 : I))
    change S.pathEDist (γ 0) (γ 1) ≤ _ at h
    rwa [γ.source, γ.target] at h
  refine h1.trans (eVariationOn_univ_le_of_eventually_edist_le (f := c) (g := g) fun t => ?_)
  obtain ⟨φ, hφ, ht, k, hk, hev⟩ := h t
  obtain ⟨W, hW, -, hle⟩ := S.exists_mem_nhds_pathEDist_le_edist hφ ht
  refine ⟨γ ⁻¹' W ∩ {s | c s = k (φ (γ s))},
    inter_mem (γ.continuous.continuousAt.preimage_mem_nhds hW) hev, fun s hs s' hs' => ?_⟩
  have e1 : c s = k (φ (γ s)) := hs.2
  have e2 : c s' = k (φ (γ s')) := hs'.2
  rw [e1, e2, hk.edist_eq]
  exact hle _ hs.1 _ hs'.1

end Hyperbolic
