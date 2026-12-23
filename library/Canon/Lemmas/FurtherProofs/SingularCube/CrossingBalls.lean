/-
The balls of the crossings of a cube of resolutions, and the links and surfaces off these balls.
-/
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.InstantonFloer.CobordismEnds

/-!
# The balls of the crossings

The balls of the crossings of a cube of resolutions are closed and do not meet.  Off the balls where
two vertices differ their links are the same, and the surface of the pair is a product.

## Main results

* `isClosed_crossingBall`, `disjoint_crossingBall`: the balls.
* `mem_hopfSurface_iff`: the surface of a pair of vertices off the balls.
-/

open Set Metric SingularInstanton
open scoped Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u w : Fin P.numCrossings → Fin 2} {x : ℍ[ℝ]}

/-- The point of the sphere over a point of space lies in the image of a ball exactly when the point
lies in the ball. -/
theorem stereo_mem_crossingBalls {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3)} {s : Set (Fin N)} {y : EuclideanSpace ℝ (Fin 3)} :
    toQuaternion (Knot.stereoInv y) ∈ crossingBalls φ s ↔ ∃ i ∈ s, y ∈ φ i '' closedBall 0 1 := by
  simp only [crossingBalls, mem_iUnion, exists_prop, mem_image]
  refine exists_congr fun i => and_congr_right fun _ => exists_congr fun p => and_congr_right
    fun _ => ⟨fun e => Knot.stereoInv_injective (Subtype.ext
      (Quaternion.linearIsometryEquivTuple.symm.injective e)), fun e => by rw [e]⟩

/-- The ball of a crossing is closed. -/
theorem isClosed_crossingBall (i : Fin P.numCrossings) : IsClosed (crossingBalls X.chart {i}) := by
  obtain ⟨D, comp, par, T, -, -, -, hφ, -⟩ := X.isDirectedCube.1
  rw [crossingBalls, biUnion_singleton]
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image
    (continuous_toQuaternion.comp (continuous_subtype_val.comp
      (Knot.continuous_stereoInv.comp (hφ i).1.1.continuous)))).isClosed

/-- The balls of the crossings in a set are closed. -/
theorem isClosed_crossingBalls (s : Set (Fin P.numCrossings)) :
    IsClosed (crossingBalls X.chart s) := by
  have e : crossingBalls X.chart s = ⋃ i ∈ s, crossingBalls X.chart {i} := by
    simp only [crossingBalls, biUnion_singleton]
  rw [e]
  exact s.toFinite.isClosed_biUnion fun i _ => isClosed_crossingBall X i

/-- The balls of two crossings do not meet. -/
theorem disjoint_crossingBall {i j : Fin P.numCrossings} (hij : i ≠ j) :
    Disjoint (crossingBalls X.chart {i}) (crossingBalls X.chart {j}) := by
  obtain ⟨D, comp, par, T, -, -, -, -, hd, -⟩ := X.isDirectedCube.1
  refine disjoint_left.2 fun x hx hx' => ?_
  rw [crossingBalls, biUnion_singleton] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨k, rfl, h⟩ := stereo_mem_crossingBalls.1 hx'
  exact disjoint_left.1 (hd hij) ⟨p, hp, rfl⟩ h

/-- Off the balls where two vertices differ their links in space are the same. -/
theorem mem_link_iff {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i, v i ≠ w i → y ∉ X.chart i '' closedBall 0 1) :
    y ∈ (X.link (vertexIndex v)).carrier ↔ y ∈ (X.link (vertexIndex w)).carrier := by
  obtain ⟨D, comp, par, T, -, -, -, -, -, -, hT, hd, -⟩ := X.isDirectedCube.1
  by_cases h : ∃ i, y ∈ X.chart i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := h
    have e : v i = w i := by_contra fun hne => hy i hne hi
    have h1 := Set.ext_iff.1 (hT (vertexIndex v) i) y
    have h2 := Set.ext_iff.1 (hT (vertexIndex w) i) y
    simp only [mem_inter_iff, hi, and_true, vertexIndex, e] at h1 h2
    exact h1.trans h2.symm
  · have h1 := Set.ext_iff.1 (hd (vertexIndex v) (vertexIndex w)) y
    have h2 : y ∉ ⋃ i, X.chart i '' closedBall 0 1 := by simpa only [mem_iUnion] using h
    simpa only [Set.mem_sdiff, h2, not_false_eq_true, and_true] using h1

/-- Off the balls where the vertices differ the surface in space of a pair of vertices is the
product of the link with the line. -/
theorem mem_carrier_iff (h : u ≤ v) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : ∀ i, v i ≠ u i → y ∉ X.chart i '' closedBall 0 1) (t : ℝ) :
    (y, t) ∈ (X.surface v u h).carrier ↔ y ∈ (X.link (vertexIndex v)).carrier := by
  obtain ⟨-, -, h0, h1, hout, -⟩ := X.isEdgeCobordism v u h
  obtain ⟨ε, hε, hb⟩ := (X.surface v u h).bottom'
  obtain ⟨δ, hδ, ht⟩ := (X.surface v u h).top'
  have hm (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (y, t) ∈ (X.surface v u h).surface ↔
      (y, t) ∈ (X.surface v u h).carrier := ⟨fun h => h.1, fun h => ⟨h, h0, h1⟩⟩
  rcases le_total t 0 with h2 | h2
  · rw [(hb t (h2.trans_lt hε)).1, ← (hb 0 hε).1, ← hm 0 le_rfl zero_le_one]
    exact Set.ext_iff.1 h0 y
  rcases le_total 1 t with h3 | h3
  · rw [(ht t (by linarith)).1, ← (ht 1 (by linarith)).1, ← hm 1 zero_le_one le_rfl,
      mem_link_iff X hy]
    exact Set.ext_iff.1 h1 y
  · have hn : y ∉ ⋃ i ∈ {i | vertexIndex v i = vertexIndex u i + 1},
        X.chart i '' closedBall 0 1 := by
      simp only [mem_iUnion, not_exists]
      exact fun i hi => hy i fun e => by simp [vertexIndex, e] at hi
    have e := Set.ext_iff.1 hout (y, t)
    rw [← hm t h2 h3]
    simpa only [Set.mem_sdiff, mem_prod, hn, mem_univ, and_true, not_false_eq_true, mem_Icc, h2, h3]
      using e

/-! ### In the sphere -/

/-- Off the balls where the vertices differ the surface of a pair of vertices, with the cylinder
over the Hopf link, is the product of the link of a vertex with the line. -/
theorem mem_hopfSurface_iff (h : u ≤ v) (hx : x ∉ crossingBalls X.chart {i | v i ≠ u i}) (t : ℝ) :
    (t, x) ∈ hopfSurface (X.surface v u h).carrier (X.ball u) ↔
      ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ) := by
  rw [← (X.cobordism v v le_rfl).mem_iff_of_nonpos 0 le_rfl x]
  simp only [hopfSurface, mem_ofPred_eq, X.ball_eq v u]
  refine or_congr_left (exists_congr fun y => and_congr_left ?_)
  rintro rfl
  rw [stereo_mem_crossingBalls] at hx
  push Not at hx
  rw [mem_carrier_iff X h hx, mem_carrier_iff X le_rfl fun i hi => absurd rfl hi]

end FurtherProofs.SingularCube
