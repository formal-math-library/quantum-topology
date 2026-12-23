/-
The metrics and almost complex structures between two vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeVertices

/-!
# Metrics and complex structures between the vertices of a cube of resolutions

Between two vertices of a cube of resolutions the curves sweep out a surface in `ℝ × S³`, with an
orbifold metric along it and an orthogonal almost complex structure for which it is a complex curve.
Outside the balls in which the vertices differ these structures do not change with the time.

## Main definitions and results

* `CubeGeometry.pairMetric`, `CubeGeometry.pairComplex`: the metric and the complex structure.
* `CubeGeometry.pairMetric_of_le`, `CubeGeometry.pairMetric_of_ge`: the metric near the ends.
* `CubeGeometry.pairMetric_eq`: the metric in one ball.
* `CubeGeometry.almostComplexStructure`: the complex structure, with its ends.
* `CubeGeometry.isCompositeAlong_pairComplex`: composites.
-/

open Set SingularInstanton Metric Diagram Matrix
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)

/-- The metric between two vertices. -/
def pairMetric (v u : P.Crossing → ZMod 3) : Gram4 := fun t => G.tubes.metric (edgeTime v u t)

/-- The complex structure between two vertices. -/
def pairComplex (v u : P.Crossing → ZMod 3) : Gram4 := fun t => G.tubes.complex (edgeTime v u t)

/-- The metric of a vertex is a product with the time. -/
theorem metric_vertex (v : P.Crossing → ZMod 3) (x : ℍ[ℝ]) :
    G.tubes.metric (edgeTime v v 0) x = productGram (G.metric v x) :=
  TubeSystem.metric_eq_productGram (G.rate_eq_zero v) x

variable {v u : P.Crossing → ZMod 3} (h : ∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2)
include h

omit G in
/-- Up to the time `1 / 8` the times are those of the first vertex. -/
theorem clampTime_of_le {t : ℝ} (ht : t ≤ 1 / 8) (i : P.Crossing) :
    clampTime (edgeTime v u t i) = clampTime (edgeTime v v 0 i) := by
  by_cases e : v i = u i
  · rw [edgeTime, edgeTime, if_pos e, if_pos rfl]
  · have hv : v i = 1 := (h i).elim (fun h1 => (e (h1.1.trans h1.2.symm)).elim) fun h1 => h1.1
    rw [edgeTime, edgeTime, if_neg e, if_pos rfl, if_pos hv, clampTime, clampTime,
      max_eq_left ((min_le_right _ _).trans ht), max_eq_left (by norm_num)]

omit G in
/-- From the time `7 / 8` on the times are those of the second vertex. -/
theorem clampTime_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) (i : P.Crossing) :
    clampTime (edgeTime v u t i) = clampTime (edgeTime u u 0 i) := by
  by_cases e : v i = u i
  · rw [edgeTime, edgeTime, if_pos e, if_pos rfl, e]
  · have hu : u i ≠ 1 := fun h0 => (h i).elim (fun h1 => e (h1.1.trans h1.2.symm))
      fun h1 => e (h1.1.trans h0.symm)
    rw [edgeTime, edgeTime, if_neg e, if_pos rfl, if_neg hu, clampTime, clampTime,
      min_eq_left ht, min_eq_left (by norm_num)]

/-- Up to the time `1 / 8` the metric is that of the first vertex. -/
theorem pairMetric_of_le {t : ℝ} (ht : t ≤ 1 / 8) (x : ℍ[ℝ]) :
    G.pairMetric v u t x = productGram (G.metric v x) := by
  rw [← metric_vertex, pairMetric, (G.agreeAt_of_forall (clampTime_of_le h ht) _).metric_eq]

/-- From the time `7 / 8` on the metric is that of the second vertex. -/
theorem pairMetric_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) (x : ℍ[ℝ]) :
    G.pairMetric v u t x = productGram (G.metric u x) := by
  rw [← metric_vertex, pairMetric, (G.agreeAt_of_forall (clampTime_of_ge h ht) _).metric_eq]

/-- Up to the time `1 / 8` the complex structure is that of the first vertex. -/
theorem pairComplex_of_le {t : ℝ} (ht : t ≤ 1 / 8) :
    G.pairComplex v u t = G.tubes.complex (edgeTime v v 0) :=
  funext fun _ => (G.agreeAt_of_forall (clampTime_of_le h ht) _).complex_eq

/-- From the time `7 / 8` on the complex structure is that of the second vertex. -/
theorem pairComplex_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) :
    G.pairComplex v u t = G.tubes.complex (edgeTime u u 0) :=
  funext fun _ => (G.agreeAt_of_forall (clampTime_of_ge h ht) _).complex_eq

omit h in
/-- **Outside the balls in which the vertices differ** the times do not count. -/
theorem agreeAt_edgeTime {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hn : x ∉ crossingBalls G.chart {i | v i ≠ u i})
    (t : ℝ) : G.tubes.AgreeAt (edgeTime v u t) (edgeTime v v 0) (G.tubes.chart x) :=
  G.agreeAt_of_notMem hx (fun i hi => by
    rw [edgeTime, edgeTime, if_pos (not_not.1 hi), if_pos rfl]) hn

omit h in
/-- Outside the balls in which the vertices differ the metric is a product. -/
theorem pairMetric_of_notMem {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hn : x ∉ crossingBalls G.chart {i | v i ≠ u i}) (t : ℝ) :
    G.pairMetric v u t x = productGram (G.metric v x) := by
  rw [← metric_vertex, pairMetric, (G.agreeAt_edgeTime hx hn t).metric_eq]

omit h in
/-- Outside the balls in which the vertices differ the complex structure is constant in time. -/
theorem pairComplex_of_notMem {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hn : x ∉ crossingBalls G.chart {i | v i ≠ u i}) (t : ℝ) :
    G.pairComplex v u t x = G.pairComplex v u 0 x :=
  (G.agreeAt_edgeTime hx hn t).complex_eq.trans (G.agreeAt_edgeTime hx hn 0).complex_eq.symm

omit h in
/-- **The metric in the ball of a crossing** depends only on the smoothings of this crossing. -/
theorem pairMetric_eq {v' u' : P.Crossing → ZMod 3} {i : P.Crossing} (hv : v i = v' i)
    (hu : u i = u' i) {x : ℍ[ℝ]} (hx : x ∈ crossingBalls G.chart {i}) (t : ℝ) :
    G.pairMetric v u t x = G.pairMetric v' u' t x := by
  have h1 : ‖x‖ = 1 := by
    simp only [crossingBalls, mem_singleton_iff, iUnion_iUnion_eq_left] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Subtype.prop _))
  refine (G.agreeAt h1 fun j hj => ?_).metric_eq
  rw [G.eq_of_mem_crossingBalls hj hx, edgeTime, edgeTime, hv, hu]

omit h in
/-- The curves at a vertex are the link of the vertex at all times. -/
theorem setOf_exists_link_eq (hv : ∀ i, v i ≠ 2) :
    {p : ℝ × ℍ[ℝ] | ∃ i θ, p.2 = toQuaternion ((G.ball hv).arcLink.link i θ)} =
      G.tubes.surface (edgeTime v v) := by
  ext ⟨t, x⟩
  refine (G.exists_link_eq_iff hv x).trans ?_
  show _ ∧ _ ↔ _ ∧ _
  rw [edgeTime_self v t]

omit h in
/-- The metric of a vertex is an orbifold metric in `ℝ × S³`. -/
theorem isOrbifoldMetricAlong_metric (hv : ∀ i, v i ≠ 2) :
    IsOrbifoldMetricAlong {p | ∃ i θ, p.2 = toQuaternion ((G.ball hv).arcLink.link i θ)}
      fun _ x => productGram (G.metric v x) := by
  have e : (fun (_ : ℝ) x => productGram (G.metric v x)) =
      fun t => G.tubes.metric (edgeTime v v t) := by
    ext1 t
    rw [edgeTime_self]
    exact funext fun x => (G.metric_vertex v x).symm
  rw [G.setOf_exists_link_eq hv, e]
  exact TubeSystem.isOrbifoldMetricAlong (G.isMotion v v)

/-- On the two ends the surface of the curves is the cylinder over the link of the vertex. -/
theorem surface_ends (hv : ∀ i, v i ≠ 2) (hu : ∀ i, u i ≠ 2) :
    HoldsAtEnds (fun t => Prod.mk t ⁻¹' G.tubes.surface (edgeTime v u))
      (· = {x | ∃ i θ, x = toQuaternion ((G.ball hv).arcLink.link i θ)})
      (· = {x | ∃ i θ, x = toQuaternion ((G.ball hu).arcLink.link i θ)}) := by
  constructor
  · intro t ht
    ext x
    refine Iff.trans ?_ (G.exists_link_eq_iff hv x).symm
    exact and_congr_right fun _ => exists_congr fun j =>
      (G.agreeAt_of_forall (clampTime_of_le h (by linarith)) _).zeta_eq_zero_iff j
  · intro t ht
    ext x
    refine Iff.trans ?_ (G.exists_link_eq_iff hu x).symm
    exact and_congr_right fun _ => exists_congr fun j =>
      (G.agreeAt_of_forall (clampTime_of_ge h (by linarith)) _).zeta_eq_zero_iff j

omit h in
/-- The curves between two vertices sweep out a smooth surface. -/
theorem isSurface (v u : P.Crossing → ZMod 3) : IsSurface (G.tubes.surface (edgeTime v u)) := by
  refine ⟨fun p hp => hp.1, fun t x hx => ?_⟩
  rcases TubeSystem.mem_near_or_mem_apart (edgeTime v u) t hx with ⟨j, hj⟩ | hj
  · exact ⟨_, _, hj, TubeSystem.isSurfaceFunctionOn_near (G.isMotion v u) j⟩
  · exact ⟨_, _, hj, TubeSystem.isSurfaceFunctionOn_apart (G.isMotion v u)⟩

/-- **The almost complex structure between two vertices.** -/
def almostComplexStructure (hv : ∀ i, v i ≠ 2) (hu : ∀ i, u i ≠ 2) {S : Set (ℝ × ℍ[ℝ])}
    (hS : S = G.tubes.surface (edgeTime v u)) :
    AlmostComplexStructure S (G.field hv) (G.field hu) where
  toFun := G.pairComplex v u
  surface_ends := hS ▸ G.surface_ends h hv hu
  isAlmostComplex := hS ▸ TubeSystem.isAlmostComplex (G.isMotion v u)
  invariant := ⟨fun t ht x _ => by
      rw [G.pairComplex_of_le h (by linarith), G.pairComplex_of_le h (by norm_num)],
    fun t ht x _ => by
      rw [G.pairComplex_of_ge h (by linarith), G.pairComplex_of_ge h (by norm_num)]⟩
  field₁ x hx := ⟨1, one_pos, fun k => by
    rw [G.pairComplex_of_le h (by norm_num), TubeSystem.complex_succ_zero, ← G.toFun_field hv hx,
      one_mul]⟩
  field₀ x hx := ⟨1, one_pos, fun k => by
    rw [G.pairComplex_of_ge h (by norm_num), TubeSystem.complex_succ_zero, ← G.toFun_field hu hx,
      one_mul]⟩

/-- **Composites.**  The complex structure between the first and the last of three vertices is that
of the two steps one after the other, up to a shift in time in the balls of the second step. -/
theorem isCompositeAlong_pairComplex {w : P.Crossing → ZMod 3}
    (h' : ∀ i, w i = 0 ∧ v i = 0 ∨ w i = 1 ∧ v i ≠ 2) :
    IsCompositeAlong (fun _ => sphere 0 1) (crossingBalls G.chart {i | v i ≠ u i})
      (G.pairComplex w v) (G.pairComplex v u) (G.pairComplex w u) := by
  intro t x hx
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h8 : clampTime 0 = 1 / 8 := by norm_num [clampTime]
  have h9 : clampTime 1 = 7 / 8 := by norm_num [clampTime]
  have hle {t : ℝ} (ht : t ≤ 0) : clampTime t = clampTime 0 := by
    rw [h8, clampTime, max_eq_left ((min_le_right _ _).trans (by linarith))]
  have hge {t : ℝ} (ht : 1 ≤ t) : clampTime t = clampTime 1 := by
    rw [h9, clampTime, min_eq_left (by linarith), max_eq_right (by norm_num)]
  by_cases hB : x ∈ crossingBalls G.chart {i | v i ≠ u i}
  · obtain ⟨i, hi : v i ≠ u i, hxi⟩ : ∃ i, v i ≠ u i ∧ x ∈ crossingBalls G.chart {i} := by
      simpa [crossingBalls] using hB
    have hv : v i = 1 := (h i).elim (fun h1 => (hi (h1.1.trans h1.2.symm)).elim) fun h1 => h1.1
    have hw : w i = 1 := (h' i).elim (fun h1 => by simp [h1.2] at hv) fun h1 => h1.1
    have hwu : w i ≠ u i := hw.trans hv.symm ▸ hi
    rw [if_pos hB, concatenate]
    split_ifs with ht
    · refine (G.agreeAt hx' fun j hj => ?_).complex_eq
      rw [G.eq_of_mem_crossingBalls hj hxi, edgeTime, edgeTime, if_neg hwu,
        if_pos (hw.trans hv.symm), if_pos hw, hle (by linarith)]
    · rw [add_sub_cancel_right]
      refine (G.agreeAt hx' fun j hj => ?_).complex_eq
      rw [G.eq_of_mem_crossingBalls hj hxi, edgeTime, edgeTime, if_neg hwu, if_neg hi]
  · have hB' (j : P.Crossing) (hj : x ∈ crossingBalls G.chart {j}) : v j = u j := by
      by_contra hne
      exact hB (biUnion_subset_biUnion_left (by simpa using hne) hj)
    rw [if_neg hB, concatenate]
    split_ifs with ht
    · refine (G.agreeAt hx' fun j hj => ?_).complex_eq
      rw [edgeTime, edgeTime, hB' j hj]
    · refine (G.agreeAt hx' fun j hj => ?_).complex_eq
      have hvu := hB' j hj
      by_cases hwu : w j = u j
      · rw [edgeTime, edgeTime, if_pos hvu, if_pos hwu, hwu, hvu]
      · have hwv : w j ≠ v j := hvu ▸ hwu
        have hv : v j ≠ 1 := fun h1 => (h' j).elim (fun h2 => hwv (h2.1.trans h2.2.symm))
          fun h2 => hwv (h2.1.trans h1.symm)
        rw [edgeTime, edgeTime, if_pos hvu, if_neg hwu, if_neg hv, hge (not_le.1 ht).le]

end FurtherProofs.SingularCube.CubeGeometry
