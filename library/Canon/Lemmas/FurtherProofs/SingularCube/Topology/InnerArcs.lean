/-
The arcs of a smoothed crossing and the darts at their ends.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Turns

/-!
# The arcs of a smoothed crossing

In the ball of a smoothed crossing a link consists of two arcs.  Each of them joins a dart of the
crossing to the dart to which the smoothing of the diagram joins it.

## Main definitions and results

* `FurtherProofs.SingularCube.arcSide`: the arc of a smoothing at one of the four ends.
* `FurtherProofs.SingularCube.innerArc`: the two arcs in a ball.
* `FurtherProofs.SingularCube.arcSide_eq_iff`: two darts are the ends of one arc exactly when the
  smoothing joins them.
-/

open Set Filter Topology Metric Diagram SingularInstanton
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The arc of the smoothing `j` that ends at the end `x` of the strands in a ball. -/
def arcSide (j : Fin 2) (x : ZMod 4) : Bool :=
  if j = 0 then x = 0 ∨ x = 3 else x = 0 ∨ x = 1

/-- The sign of an arc. -/
def arcSign (b : Bool) : ℝ := if b then 1 else -1

/-- The square of the sign of an arc. -/
theorem sq_arcSign (b : Bool) : arcSign b ^ 2 = 1 := by cases b <;> norm_num [arcSign]

/-- The turned ends of the arcs. -/
private theorem saddleTurn_end (j : Fin 2) (b : Bool) {s : ℝ} (hs : s ^ 2 = 1) :
    Knot.saddleTurn ((j : ℕ) : ZMod 3) (pictureArc (arcSign b) (s * (√3)⁻¹)) =
      (√3)⁻¹ • if j = 0 then !₂[s, arcSign b, arcSign b * s] else
        !₂[arcSign b * s, s, arcSign b] := by
  rw [pictureArc_end (sq_arcSign b) hs, map_smul]
  congr 1
  fin_cases j
  · ext k
    fin_cases k <;> rfl
  · ext k
    fin_cases k <;> rfl

/-- The four ends of the strands are different. -/
private theorem end_ne : (1 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧
    (2 : ZMod 4) ≠ 3 ∧ (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 ∧
    (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 := by decide

private theorem end_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide

/-- The turned ends of the arcs are the ends of the strands. -/
private theorem saddleTurn_end_eq (j : Fin 2) (x : ZMod 4) :
    Knot.saddleTurn ((j : ℕ) : ZMod 3) (pictureArc (arcSign (arcSide j x))
      ((if x = 0 ∨ x = if j = 0 then 2 else 3 then 1 else -1) * (√3)⁻¹)) = cornerVertex x := by
  rw [saddleTurn_end _ _ (by split <;> norm_num)]
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  rcases hj with rfl | rfl <;> rcases end_cases x with rfl | rfl | rfl | rfl <;>
    simp [cornerVertex, Knot.tetraVertex, arcSide, arcSign, end_ne]

/-- Each end of the strands in a ball is an end of its arc. -/
theorem exists_cornerVertex_eq (j : Fin 2) (x : ZMod 4) : ∃ s : ℝ, s ^ 2 = 1 ∧
    cornerVertex x = Knot.saddleTurn ((j : ℕ) : ZMod 3)
      (pictureArc (arcSign (arcSide j x)) (s * (√3)⁻¹)) :=
  ⟨_, by split <;> norm_num, (saddleTurn_end_eq j x).symm⟩

/-- Each end of an arc is an end of the strands in the ball. -/
theorem exists_eq_cornerVertex (j : Fin 2) (b : Bool) {s : ℝ} (hs : s ^ 2 = 1) : ∃ x,
    arcSide j x = b ∧ Knot.saddleTurn ((j : ℕ) : ZMod 3)
      (pictureArc (arcSign b) (s * (√3)⁻¹)) = cornerVertex x := by
  have h : ∀ (j : Fin 2) (b c : Bool), ∃ x, arcSide j x = b ∧
      decide (x = 0 ∨ x = if j = 0 then 2 else 3) = c := by decide
  rcases sq_eq_one_iff.1 hs with rfl | rfl
  · obtain ⟨x, rfl, hx⟩ := h j b true
    refine ⟨x, rfl, ?_⟩
    rw [← saddleTurn_end_eq j x, if_pos (of_decide_eq_true hx)]
  · obtain ⟨x, rfl, hx⟩ := h j b false
    refine ⟨x, rfl, ?_⟩
    rw [← saddleTurn_end_eq j x, if_neg (of_decide_eq_false hx)]

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : PD} {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- One of the two arcs of the smoothing `v` in the ball of the crossing `c`. -/
def innerArc (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : Fin P.numCrossings → Fin 2) (c : P.Crossing) (b : Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun u => φ c (Knot.saddleTurn (vertexIndex v c) (pictureArc (arcSign b) u))) ''
    Icc (-(√3)⁻¹) (√3)⁻¹

/-- The arcs of the picture in the closed ball. -/
theorem mem_innerArcs_iff_exists {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ innerArcs ↔ ∃ b, ∃ u ∈ Icc (-(√3)⁻¹) (√3)⁻¹, pictureArc (arcSign b) u = p := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he, hp⟩ := exists_eq_pictureArc (p := p) h2
    refine ⟨decide (e = 1), p 2, abs_le.1 ((norm_le_one_iff_of_mem_longArcs h2).1 h1), ?_⟩
    rw [hp]
    rcases sq_eq_one_iff.1 he with rfl | rfl <;> norm_num [arcSign] <;> rfl
  · rintro ⟨b, u, hu, rfl⟩
    have h := (pictureArc_mem (sq_arcSign b) u).1
    exact ⟨(norm_le_one_iff_of_mem_longArcs h).2 (abs_le.2 hu), h⟩

/-- The part of a smoothing in a ball is the two arcs. -/
theorem mem_image_innerArcs_iff (v : Fin P.numCrossings → Fin 2) (c : P.Crossing)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ φ c '' (Knot.saddleTurn (vertexIndex v c) '' innerArcs) ↔ ∃ b, x ∈ innerArc φ v c b := by
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨b, u, hu, rfl⟩ := mem_innerArcs_iff_exists.1 hp
    exact ⟨b, u, hu, rfl⟩
  · rintro ⟨b, u, hu, rfl⟩
    exact ⟨_, ⟨_, mem_innerArcs_iff_exists.2 ⟨b, u, hu, rfl⟩, rfl⟩, rfl⟩

/-- The point of a dart lies on the arc of its end. -/
theorem cornerPoint_mem_innerArc (turn : P.Crossing → ZMod 4) (v : Fin P.numCrossings → Fin 2)
    (d : P.Dart) :
    cornerPoint φ turn d ∈ innerArc φ v d.1 (arcSide (v d.1) (d.2 - turn d.1)) := by
  obtain ⟨s, hs, he⟩ := exists_cornerVertex_eq (v d.1) (d.2 - turn d.1)
  refine ⟨s * (√3)⁻¹, ?_, by rw [cornerPoint, he]⟩
  have h0 : (0 : ℝ) < (√3)⁻¹ := by positivity
  rcases sq_eq_one_iff.1 hs with rfl | rfl <;> constructor <;> linarith

/-- An arc leaves the open ball only at the points of its darts. -/
theorem exists_eq_cornerPoint (turn : P.Crossing → ZMod 4) {v : Fin P.numCrossings → Fin 2}
    {c : P.Crossing} {b : Bool} {x : EuclideanSpace ℝ (Fin 3)} (h : x ∈ innerArc φ v c b)
    (hx : x ∉ φ c '' ball 0 1) :
    ∃ k, arcSide (v c) (k - turn c) = b ∧ x = cornerPoint φ turn (c, k) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h1 := (pictureArc_mem (sq_arcSign b) u).1
  have h2 : ‖pictureArc (arcSign b) u‖ = 1 :=
    ((norm_le_one_iff_of_mem_longArcs h1).2 (abs_le.2 hu)).antisymm (not_lt.1 fun h2 =>
      hx (mem_image_of_mem _ (by rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map])))
  have h3 : |u| = (√3)⁻¹ := abs_eq_of_norm_eq_one h1 h2
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ u = s * (√3)⁻¹ := by
    rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4
    · exact ⟨1, by norm_num, by rw [h4, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h4]; ring⟩
  obtain ⟨x, h4, h5⟩ := exists_eq_cornerVertex (v c) b hs
  refine ⟨x + turn c, by rw [add_sub_cancel_right, h4], ?_⟩
  show φ c (Knot.saddleTurn ((v c : ℕ) : ZMod 3) _) = φ c (cornerVertex (x + turn c - turn c))
  rw [h5, add_sub_cancel_right]

namespace IsChartSystem

variable (hφ : IsChartSystem K φ)
include hφ

/-- The arcs in the balls are compact and connected. -/
theorem isCompact_innerArc (v : Fin P.numCrossings → Fin 2) (c : P.Crossing) (b : Bool) :
    IsCompact (innerArc φ v c b) ∧ IsConnected (innerArc φ v c b) := by
  have hc : Continuous fun u =>
      φ c (Knot.saddleTurn (vertexIndex v c) (pictureArc (arcSign b) u)) :=
    (contMDiff_iff_contDiff.1 (hφ.isCrossingChart c).isOrientedBall.1).continuous.comp
      ((Knot.saddleTurn _).continuous.comp (contDiff_pictureArc _).continuous)
  refine ⟨isCompact_Icc.image hc, (isConnected_Icc ?_).image _ hc.continuousOn⟩
  have h0 : (0 : ℝ) < (√3)⁻¹ := by positivity
  linarith

/-- Different arcs do not meet. -/
theorem eq_of_mem_innerArc {v : Fin P.numCrossings → Fin 2} {c c' : P.Crossing} {b b' : Bool}
    {x : EuclideanSpace ℝ (Fin 3)} (h : x ∈ innerArc φ v c b) (h' : x ∈ innerArc φ v c' b') :
    c = c' ∧ b = b' := by
  obtain ⟨u, -, rfl⟩ := h
  obtain ⟨u', -, he⟩ := h'
  obtain ⟨rfl, h1⟩ := hφ.eq_of_apply_eq he
  have h2 := (Knot.saddleTurn _).injective h1
  have h3 := (pictureArc_mem (sq_arcSign b) u).2
  have h4 := (pictureArc_mem (sq_arcSign b') u').2
  rw [h2] at h4
  refine ⟨rfl, ?_⟩
  cases b <;> cases b' <;> simp [arcSign] at h3 h4 ⊢ <;> linarith

end IsChartSystem

/-- **The smoothing joins the ends of the arcs.**  Two darts of a crossing lie on one arc exactly
when the smoothing of the diagram joins them. -/
theorem IsTurn.arcSide_eq_iff {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    {turn : P.Crossing → ZMod 4} (h : IsTurn o K comp par φ turn) (v : Fin P.numCrossings → Fin 2)
    (c : P.Crossing) (k k' : ZMod 4) :
    arcSide (v c) (k - turn c) = arcSide (v c) (k' - turn c) ↔
      (c, k') = (c, k) ∨ (c, k') = P.mirror.smooth (mirrorState v) (c, k) := by
  have h1 : P.isOver (c, k) = decide (k - turn c = 0 ∨ k - turn c = 2) :=
    Bool.eq_iff_iff.2 ((h.isOver_iff (c, k)).trans decide_eq_true_iff.symm)
  have h2 : P.mirror.smooth (mirrorState v) (c, k) =
      if (!P.isOver (c, k)) = decide (v c = 0) then (c, k + 1) else (c, k - 1) := rfl
  have h3 : ∀ (j : Fin 2) (x x' : ZMod 4), arcSide j x = arcSide j x' ↔ x' = x ∨
      x' = if (!decide (x = 0 ∨ x = 2)) = decide (j = 0) then x + 1 else x - 1 := by decide
  rw [h2, h1, h3, ← apply_ite (Prod.mk c), Prod.mk.injEq, Prod.mk.injEq, sub_left_inj]
  refine or_congr (by simp) ?_
  rw [sub_eq_iff_eq_add]
  split
  · simp [sub_add_eq_add_sub]
  · rw [show k - turn c - 1 + turn c = k - 1 by ring]
    simp

end FurtherProofs.SingularCube
