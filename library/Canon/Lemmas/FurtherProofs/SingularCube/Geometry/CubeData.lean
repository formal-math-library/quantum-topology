/-
The data of a cube of resolutions of which only the analysis is open.
-/
import Canon.Lemmas.Supplements.InstantonFloer.CrossingSaddle
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeSurfaces
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SurfaceComposite

/-!
# The cube of resolutions over its geometry

The links, surfaces, metrics, vector fields and complex structures of a cube of resolutions with
tubes are those of the cube in singular instanton homology.  What is missing are the connections and
perturbations.

## Main definitions and results

* `CubeGeometry.toData`: the cube of resolutions with given connections and perturbations.
-/

open Set SingularInstanton Metric Diagram
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.CubeGeometry

variable {N : ℕ}

/-- A vertex of the cube has no crossing. -/
theorem vertexIndex_ne_two (v : Fin N → Fin 2) (i : Fin N) : vertexIndex v i ≠ 2 := by
  have h : ∀ a : Fin 2, ((a : ℕ) : ZMod 3) ≠ 2 := by decide
  exact h (v i)

/-- The pairs of vertices of the cube. -/
theorem vertexIndex_of_le {v u : Fin N → Fin 2} (h : u ≤ v) (i : Fin N) :
    vertexIndex v i = 0 ∧ vertexIndex u i = 0 ∨ vertexIndex v i = 1 ∧ vertexIndex u i ≠ 2 := by
  have h1 : ∀ a b : Fin 2, b ≤ a → ((a : ℕ) : ZMod 3) = 0 ∧ ((b : ℕ) : ZMod 3) = 0 ∨
      ((a : ℕ) : ZMod 3) = 1 ∧ ((b : ℕ) : ZMod 3) ≠ 2 := by decide
  exact h1 _ _ (h i)

/-- The crossings at which two vertices differ. -/
theorem vertexIndex_ne_iff (v u : Fin N → Fin 2) (i : Fin N) :
    vertexIndex v i ≠ vertexIndex u i ↔ v i ≠ u i := by
  have h : ∀ a b : Fin 2, ((a : ℕ) : ZMod 3) ≠ ((b : ℕ) : ZMod 3) ↔ a ≠ b := by decide
  exact h _ _

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)

/-- In the balls of the crossings the links are the smooth arcs. -/
theorem carrier_link_inter (v : P.Crossing → ZMod 3) (i : P.Crossing) :
    (G.link v).carrier ∩ G.chart i '' closedBall 0 1 = G.chart i '' crossingArcs (v i) := by
  have h := G.isColouredSystem.isChartSystem.mem_smoothing_iff_turnEquation v i
  rw [G.carrier_eq]
  ext x
  constructor
  · rintro ⟨hx, q, hq, rfl⟩
    exact ⟨q, ⟨mem_closedBall_zero_iff.1 hq, (h q).1 hx⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h0⟩, rfl⟩
    exact ⟨(h q).2 h0, q, mem_closedBall_zero_iff.2 hq, rfl⟩

/-- The ball with the Hopf link at a vertex of the cube. -/
abbrev vertexBall (v : P.Crossing → Fin 2) : HopfBall (G.link (vertexIndex v)).toSphere :=
  G.ball (vertexIndex_ne_two v)

/-- The surface between two vertices of the cube in `ℝ × S³`, with the Hopf link. -/
abbrev pairSurface (v u : P.Crossing → Fin 2) : Set (ℝ × ℍ[ℝ]) :=
  hopfSurface (edgeSurface G.top G.chart (vertexIndex v) (vertexIndex u)) (hopfChart G.centre)

section Pairs

variable {v u : P.Crossing → Fin 2} (h : u ≤ v)
include h

/-- The surface between two vertices is that of the tubes. -/
theorem pairSurface_eq :
    G.pairSurface v u = G.tubes.surface (edgeTime (vertexIndex v) (vertexIndex u)) :=
  (G.surface_eq (vertexIndex_of_le h)).symm

/-- The surface between two vertices is smooth. -/
theorem isSurface_pairSurface : IsSurface (G.pairSurface v u) := by
  rw [G.pairSurface_eq h]
  exact G.isSurface _ _

/-- On the two ends the surface is the cylinder over the links of the vertices. -/
theorem pairSurface_ends : HoldsAtEnds (fun t => Prod.mk t ⁻¹' G.pairSurface v u)
    (· = {x | ∃ i θ, x = toQuaternion ((G.vertexBall v).arcLink.link i θ)})
    (· = {x | ∃ i θ, x = toQuaternion ((G.vertexBall u).arcLink.link i θ)}) := by
  rw [G.pairSurface_eq h]
  exact G.surface_ends (vertexIndex_of_le h) (vertexIndex_ne_two v) (vertexIndex_ne_two u)

/-- The metric between two vertices is an orbifold metric along the surface. -/
theorem isOrbifoldMetricAlong_pairMetric : IsOrbifoldMetricAlong (G.pairSurface v u)
    (G.pairMetric (vertexIndex v) (vertexIndex u)) := by
  rw [G.pairSurface_eq h]
  exact TubeSystem.isOrbifoldMetricAlong (G.isMotion _ _)

/-- On the two ends the metric is the product with the metrics of the vertices. -/
theorem pairMetric_ends : HoldsAtEnds (G.pairMetric (vertexIndex v) (vertexIndex u))
    (fun g => ∀ x, g x = productGram (G.metric (vertexIndex v) x))
    (fun g => ∀ x, g x = productGram (G.metric (vertexIndex u) x)) :=
  ⟨fun _ ht => G.pairMetric_of_le (vertexIndex_of_le h) (by linarith),
    fun _ ht => G.pairMetric_of_ge (vertexIndex_of_le h) (by linarith)⟩

end Pairs

/-- **The cube of resolutions** with given connections and perturbations on its links and surfaces,
for the metrics of its geometry. -/
def toData (model : (P.Crossing → Fin 2) → Form)
    (aux : ∀ v, AuxData (G.vertexBall v).arcLink (model v))
    (metric_aux : ∀ v, (aux v).metric = G.metric (vertexIndex v))
    (isTame : ∀ v, IsTame (G.vertexBall v).arcLink.complement (aux v).metric (model v)
      (aux v).perturbation)
    (base : (P.Crossing → Fin 2) → Border PairPath PairPath)
    (base_isFraming : ∀ v, base v ∈ baseFramings (aux v) (G.field (vertexIndex_ne_two v)))
    (cobordism : ∀ v u : P.Crossing → Fin 2, u ≤ v →
      CobordismData (G.pairSurface v u) (aux v) (aux u))
    (metric_cobordism : ∀ v u h, (cobordism v u h).metric =
      G.pairMetric (vertexIndex v) (vertexIndex u))
    (cobordism_isTame : ∀ v u h,
      IsTame (G.vertexBall v).arcLink.complement (aux v).metric (model v)
          (cobordism v u h).secondary₁ ∧
        IsTame (G.vertexBall u).arcLink.complement (aux u).metric (model u)
          (cobordism v u h).secondary₀)
    (cobordism_isRegular : ∀ v u h, (cobordism v u h).IsTransverse)
    (sheet_eq : ∀ v u h, (cobordism v u h).sheet =
      {p | ∃ s ∈ Icc (0 : ℝ) 1, p.2 = toQuaternion ((G.vertexBall u).arcLink.arcCoe s)})
    (model_flat : ∀ v u h, ∀ p ∈ G.pairSurface v u ∪ (cobordism v u h).sheet,
      ∀ᶠ q in nhds p, q.2 ∈ (cobordism v u h).complement q.1 → ∀ k,
        curvatureElectric (cobordism v u h).model q.1 k q.2 = 0 ∧
          curvatureForm ((cobordism v u h).model q.1).2 k q.2 = 0) :
    ResolutionCubeData P o where
  n := G.n
  link := G.link
  chart := G.chart
  isDirectedCube := G.isDirectedCube
  link_standard := G.carrier_link_inter
  ball := G.vertexBall
  ball_eq _ _ := rfl
  ball_disjoint v i := G.disjoint_ball (vertexIndex_ne_two v) i
  model := model
  aux := aux
  isTame := isTame
  metric_eq_outside v w x hx _ hn := by
    rw [metric_aux, metric_aux]
    exact G.metric_eq hx.1 fun h => hn (biUnion_subset_biUnion_left (subset_univ _) h)
  field v := G.field (vertexIndex_ne_two v)
  field_pos v := G.isDirectedAlong_field (vertexIndex_ne_two v)
  base := base
  base_isFraming := base_isFraming
  surface v u h := G.surface (vertexIndex_of_le h)
  isEdgeCobordism v u h := G.isEdgeCobordism (vertexIndex_of_le h)
  surface_standard v u h i hi := by
    have h1 := (vertexIndex_ne_iff v u i).2 hi
    have h2 : vertexIndex v i = 1 := (vertexIndex_of_le h i).elim
      (fun h2 => (h1 (h2.1.trans h2.2.symm)).elim) fun h2 => h2.1
    have h3 := G.isColouredSystem.isChartSystem.edgeSurface_inter h1
    rw [h2, ← Supplements.crossingSaddle_eq] at h3
    exact h3
  surface_comp w v u hwv hvu :=
    G.isColouredSystem.isChartSystem.isCompositeAlong_edgeSurface hwv hvu (hopfChart G.centre)
  cobordism := cobordism
  metric_near_ends v u h := by
    refine ⟨1 / 8, by norm_num, fun t x _ => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [metric_cobordism, metric_aux, G.pairMetric_of_le (vertexIndex_of_le h) ht.le]
    · rw [metric_cobordism, metric_aux, G.pairMetric_of_ge (vertexIndex_of_le h) (by linarith)]
  metric_product v u h t x hx hn := by
    rw [metric_cobordism, metric_aux, G.pairMetric_of_notMem hx.1]
    simpa only [vertexIndex_ne_iff] using hn
  metric_local v u h v' u' h' i hv hu t x hx _ _ := by
    rw [metric_cobordism, metric_cobordism]
    exact G.pairMetric_eq (by rw [vertexIndex, hv]) (by rw [vertexIndex, hu]) hx t
  cobordism_isTame := cobordism_isTame
  cobordism_isRegular := cobordism_isRegular
  sheet_eq := sheet_eq
  model_flat := model_flat
  complex v u h := G.almostComplexStructure (vertexIndex_of_le h) (vertexIndex_ne_two v)
    (vertexIndex_ne_two u) (G.pairSurface_eq h)
  complex_orients v u h := G.isOrientedAsComplexCurve (vertexIndex_of_le h)
  complex_isOrthogonal v u h t x _ _ := by
    rw [metric_cobordism]
    exact TubeSystem.transpose_mul_complex _ x
  complex_product v u h t x hx hn := by
    refine G.pairComplex_of_notMem hx ?_ t
    simpa only [vertexIndex_ne_iff] using hn
  complex_comp w v u hwv hvu := by
    have h := G.isCompositeAlong_pairComplex (vertexIndex_of_le hvu) (vertexIndex_of_le hwv)
    simp only [vertexIndex_ne_iff] at h
    exact h

end FurtherProofs.SingularCube.CubeGeometry
