/-
The tubes of a cube of resolutions at the times of its vertices and pairs of vertices.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeGeometry
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeLocal
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeOrbifold

/-!
# The curves of a cube of resolutions in time

The curves of a cube of resolutions stand still at the vertices of the cube, move between them, and
at each point of the 3-sphere only the time of the ball around the point counts.

## Main definitions and results

* `clampTime`: the times are constant near both ends.
* `CubeGeometry.isMotion`: the curves between two vertices.
* `CubeGeometry.agreeAt`: only the time of the ball around a point counts.
* `CubeGeometry.surface_eq`: the surface of the curves between two vertices.
-/

open Set Filter Topology SingularInstanton Metric Diagram
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The time, constant up to `1 / 8` and from `7 / 8` on. -/
def clampTime (t : ℝ) : ℝ := max (1 / 8) (min (7 / 8) t)

/-- Between equal vertices the times stand still. -/
theorem edgeTime_self {ι : Type*} (v : ι → ZMod 3) (t : ℝ) : edgeTime v v t = edgeTime v v 0 := by
  ext i
  simp [edgeTime]

namespace CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)

/-- The curves between two vertices move with smooth times. -/
theorem isMotion (v u : P.Crossing → ZMod 3) : G.tubes.IsMotion (edgeTime v u) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun j t x => ?_⟩
  · by_cases h : v i = u i
    · simp only [edgeTime, if_pos h]
      exact contDiff_const
    · simp only [edgeTime, if_neg h]
      exact contDiff_id
  · rw [G.curve_eq]
    rcases j with _ | b
    · exact G.isPlaneModel.hasDerivAt v u t x
    · exact hasDerivAt_const t _

/-- At a vertex the curves stand still. -/
theorem rate_eq_zero (v : P.Crossing → ZMod 3) (j : Option Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    (G.tubes.curve j).rate (edgeTime v v 0) x = 0 := by
  have h := (G.isMotion v v).2 j 0 x
  rw [funext (edgeTime_self v)] at h
  exact h.unique (hasDerivAt_const 0 _)

/-- **Only the time of the ball around a point counts.** -/
theorem agreeAt {τ τ' : P.Crossing → ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h : ∀ i, x ∈ crossingBalls G.chart {i} → clampTime (τ i) = clampTime (τ' i)) :
    G.tubes.AgreeAt τ τ' (G.tubes.chart x) := by
  intro j
  by_cases hr : G.tubes.radius ≤ ‖G.tubes.chart x‖
  · exact .inr ⟨(G.tubes.far _ hr).2 j τ, (G.tubes.far _ hr).2 j τ'⟩
  have hp := stereoInv_sphereChart_of_lt (R := G.tubes.radius + 1) hx
    ((not_le.1 hr).trans (lt_add_one _))
  rw [G.curve_eq]
  rcases j with _ | b
  · by_cases hS : ∀ i, vertProj (G.tubes.chart x) ∈ G.stage i →
        G.tubes.chart x ∈ G.chart i '' ball 0 1
    · left
      obtain ⟨h1, h2⟩ := G.isPlaneModel.congr (fun i => clampTime (τ i)) (fun i => clampTime (τ' i))
        (vertProj (G.tubes.chart x)) fun i hi => by
          obtain ⟨q, hq, e⟩ := hS i hi
          exact h i (mem_iUnion₂.2 ⟨i, rfl, q, ball_subset_closedBall hq,
            (congrArg (fun p => toQuaternion (Knot.stereoInv p)) e).trans hp⟩)
      obtain ⟨h3, h4⟩ := G.isPlaneModel.clamp τ
      obtain ⟨h5, h6⟩ := G.isPlaneModel.clamp τ'
      exact ⟨h3 ▸ h5 ▸ h1, by rw [Option.elim_none, ← h4, ← h6]; exact h2⟩
    · push Not at hS
      obtain ⟨i, hi, hi'⟩ := hS
      exact .inr ⟨not_lt.1 fun h' => hi' (G.mem_ball i τ _ hi h'),
        not_lt.1 fun h' => hi' (G.mem_ball i τ' _ hi h')⟩
  · exact .inl ⟨.rfl, rfl⟩

/-- The surface between two smoothings is that of the moving curves. -/
theorem mem_edgeSurface_iff {v u : P.Crossing → ZMod 3}
    (h : ∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2) (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (p, t) ∈ edgeSurface G.top G.chart v u ↔
      (G.tubes.curve none).zeta (edgeTime v u t) p = 0 := by
  rw [G.isPlaneModel.mem_iff v u h, G.curve_eq, Complex.ext_iff, and_comm]
  simp [PlaneCurve.zeta, sub_eq_zero]

/-- Outside some balls of crossings only the other times count. -/
theorem agreeAt_of_notMem {τ τ' : P.Crossing → ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {s : Set P.Crossing}
    (hs : ∀ i ∉ s, clampTime (τ i) = clampTime (τ' i)) (h : x ∉ crossingBalls G.chart s) :
    G.tubes.AgreeAt τ τ' (G.tubes.chart x) :=
  G.agreeAt hx fun i hi => hs i fun his => h (biUnion_subset_biUnion_left (by simpa using his) hi)

/-- When all times count the same, the curves are the same. -/
theorem agreeAt_of_forall {τ τ' : P.Crossing → ℝ} (h : ∀ i, clampTime (τ i) = clampTime (τ' i))
    (p : EuclideanSpace ℝ (Fin 3)) : G.tubes.AgreeAt τ τ' p := by
  refine fun j => .inl ?_
  rw [G.curve_eq]
  rcases j with _ | b
  · obtain ⟨h3, h4⟩ := G.isPlaneModel.clamp τ
    obtain ⟨h5, h6⟩ := G.isPlaneModel.clamp τ'
    have e : (fun i => max (1 / 8) (min (7 / 8) (τ i))) =
        fun i => max (1 / 8) (min (7 / 8) (τ' i)) := funext h
    rw [Option.elim_none, ← h3, ← h4, ← h5, ← h6, e]
    exact ⟨.rfl, rfl⟩
  · exact ⟨.rfl, rfl⟩

/-- A point lies in at most one of the balls of the crossings. -/
theorem eq_of_mem_crossingBalls {x : ℍ[ℝ]} {i j : P.Crossing} (hi : x ∈ crossingBalls G.chart {i})
    (hj : x ∈ crossingBalls G.chart {j}) : i = j := by
  simp only [crossingBalls, mem_singleton_iff, iUnion_iUnion_eq_left] at hi hj
  obtain ⟨p, -, rfl⟩ := hi
  obtain ⟨q, -, e⟩ := hj
  have h1 : G.chart j q = G.chart i p := Knot.stereoInv_injective
    (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective e))
  exact G.isColouredSystem.isChartSystem.eq_of_vertProj i j p q (congrArg vertProj h1.symm)

/-- The pairs of equal vertices of the cube. -/
theorem pair_self {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) (i : P.Crossing) :
    v i = 0 ∧ v i = 0 ∨ v i = 1 ∧ v i ≠ 2 := by
  have h1 : ∀ a : ZMod 3, a ≠ 2 → a = 0 ∧ a = 0 ∨ a = 1 ∧ a ≠ 2 := by decide
  exact h1 _ (hv i)

/-- Up to the time `1 / 8` the surface between two smoothings is the product of the first one. -/
theorem mem_edgeSurface_iff_exists (v u : P.Crossing → ZMod 3) (p : EuclideanSpace ℝ (Fin 3))
    {t : ℝ} (ht : t ≤ 1 / 8) :
    (p, t) ∈ edgeSurface G.top G.chart v u ↔ ∃ k s, G.link v k s = p := by
  rw [G.isColouredSystem.isChartSystem.mem_edgeSurface_of_le v u ht, ← G.carrier_eq,
    Knot.Link.mem_carrier]

/-- At a vertex the curves are the link of the vertex. -/
theorem zeta_link_eq_zero {v : P.Crossing → ZMod 3} (hv : ∀ i, v i ≠ 2) (k : Fin (G.n v)) (s : ℝ) :
    (G.tubes.curve none).zeta (edgeTime v v 0) (G.link v k s) = 0 :=
  (G.mem_edgeSurface_iff (pair_self hv) _ 0).1
    ((G.mem_edgeSurface_iff_exists v v _ (by norm_num)).2 ⟨k, s, rfl⟩)

/-- **The surface of the curves between two vertices.** -/
theorem surface_eq {v u : P.Crossing → ZMod 3}
    (h : ∀ i, v i = 0 ∧ u i = 0 ∨ v i = 1 ∧ u i ≠ 2) :
    G.tubes.surface (edgeTime v u) =
      hopfSurface (edgeSurface G.top G.chart v u) (hopfChart G.centre) := by
  have h1 (j : Option Bool) (t : ℝ) (x : ℍ[ℝ]) :
      (‖x‖ = 1 ∧ (G.tubes.curve j).zeta (edgeTime v u t) (G.tubes.chart x) = 0) ↔
        ∃ p, (G.tubes.curve j).zeta (edgeTime v u t) p = 0 ∧
          x = toQuaternion (Knot.stereoInv p) := by
    constructor
    · rintro ⟨hx, h0⟩
      refine ⟨_, h0, (stereoInv_sphereChart_of_lt hx ?_).symm⟩
      by_contra h2
      have h3 := (G.tubes.far (G.tubes.chart x) (by linarith)).2 j (edgeTime v u t)
      rw [h0, norm_zero, zero_pow two_ne_zero] at h3
      exact h3.not_gt G.tubes.size_pos
    · rintro ⟨p, h0, rfl⟩
      refine ⟨(norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Knot.stereoInv p).2), ?_⟩
      rw [TubeSystem.chart_stereoInv (j := j) (τ := edgeTime v u t)
        (by simpa [h0] using G.tubes.size_pos), h0]
  have h2 (b : Bool) (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :=
    zeta_hopfCurve_eq_zero_iff G.centre b (edgeTime v u t) p
  ext ⟨t, x⟩
  constructor
  · rintro ⟨hx, j, h0⟩
    obtain ⟨p, hp, rfl⟩ := (h1 j t x).1 ⟨hx, h0⟩
    rcases j with _ | b
    · exact .inl ⟨p, (G.mem_edgeSurface_iff h p t).2 hp, rfl⟩
    · rw [G.curve_eq] at hp
      obtain ⟨θ, rfl⟩ := (h2 b t p).1 hp
      cases b
      · exact .inr ⟨θ, .inl rfl⟩
      · exact .inr ⟨θ, .inr rfl⟩
  · have h3 (b : Bool) (p : EuclideanSpace ℝ (Fin 3))
        (hp : (hopfCurve G.centre b).zeta (edgeTime v u t) p = 0) :
        (t, toQuaternion (Knot.stereoInv p)) ∈ G.tubes.surface (edgeTime v u) := by
      have h4 := (h1 (some b) t _).2 ⟨p, by rwa [G.curve_eq], rfl⟩
      exact ⟨h4.1, _, h4.2⟩
    rintro (⟨p, hp, hx⟩ | ⟨θ, hx | hx⟩)
    · have h4 := (h1 none t x).2 ⟨p, (G.mem_edgeSurface_iff h p t).1 hp, hx⟩
      exact ⟨h4.1, _, h4.2⟩
    · rw [show x = _ from hx]
      exact h3 false _ ((h2 false t _).2 ⟨θ, rfl⟩)
    · rw [show x = _ from hx]
      exact h3 true _ ((h2 true t _).2 ⟨θ, rfl⟩)

end CubeGeometry

end FurtherProofs.SingularCube
