/-
Turns of maps to the circle of triangles spliced with discs.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndTurns

/-!
# Turns of spliced triangles

An angle of a map to the circle along a triangle spliced with a disc is, on the two parts, one
along the triangle and one along the disc, matched at the node.  So its increases between the
vertices of the spliced triangle are those of the triangle and, at the vertex of the splice, that
of the disc.

## Main definitions

* `FloerAnalysis.HasTurns`: the increases of angles between the vertices of a class of triangles.

## Main results

* `FloerAnalysis.HasTurns.spliceFirst`, `FloerAnalysis.HasTurns.spliceSecond`,
  `FloerAnalysis.HasTurns.spliceThird`: the increases after a splice.
-/

open Complex Set Metric HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)}
  {Ta Tb Tc : Set X} {x x' y y' v v' : X}

/-- Some triangle of the class `c` has angles of each map `h a` that increase by `(t a).1` from
the first vertex to the second and by `(t a).2` from the first to the third. -/
def HasTurns (h : κ → C(X, Circle)) (c : TriangleClass Ta Tb Tc x y v) (t : κ → ℝ × ℝ) : Prop :=
  ∃ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyTriangle Ta Tb Tc x y v u),
    Quot.mk _ ⟨u, hu⟩ = c ∧
    ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (u z)) →
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -1 →
        (Θ z - Θ StripPath.bottomPoint, Θ StripPath.topPoint - Θ StripPath.bottomPoint) = t a

/-- An angle along a spliced map is one spliced from angles along the parts. -/
theorem Pinch.exists_angle_splice (P : Pinch) (g : C(X, Circle))
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)} (hn : u₁ P.node₁ = u₂ P.node₂)
    {Θ : C(closedBall (0 : ℂ) 1, ℝ)} (hΘ : ∀ z, Circle.exp (Θ z) = g (P.splice u₁ u₂ hn z)) :
    ∃ (L₁ L₂ : C(closedBall (0 : ℂ) 1, ℝ)) (hL : L₁ P.node₁ = L₂ P.node₂),
      (∀ z, Circle.exp (L₁ z) = g (u₁ z)) ∧ (∀ z, Circle.exp (L₂ z) = g (u₂ z)) ∧
      ∀ z z', Θ z - Θ z' = P.splice L₁ L₂ hL z - P.splice L₁ L₂ hL z' := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨L₁, hL₁⟩ := Bubble.exists_angle_closedBall (g.comp u₁)
  obtain ⟨M, hM⟩ := Bubble.exists_angle_closedBall (g.comp u₂)
  let L₂ : C(closedBall (0 : ℂ) 1, ℝ) := M + ContinuousMap.const _ (L₁ P.node₁ - M P.node₂)
  have hnode : L₁ P.node₁ = L₂ P.node₂ := by simp [L₂]
  have h₂ : ∀ z, Circle.exp (L₂ z) = g (u₂ z) := fun z => by
    simp [L₂, Circle.exp_add, Circle.exp_sub, hL₁, hM, hn]
  refine ⟨L₁, L₂, hnode, hL₁, h₂, fun z z' => ?_⟩
  linarith [Bubble.sub_eq_sub_of_exp_eq Θ.continuous (P.splice L₁ L₂ hnode).continuous
    (fun z => (hΘ z).trans (by
      by_cases hz : z ∈ P.lower
      · rw [Pinch.splice_of_mem_lower hz, Pinch.splice_of_mem_lower hz]
        exact (hL₁ _).symm
      · rw [Pinch.splice_of_mem_upper (P.mem_upper_of_notMem hz),
          Pinch.splice_of_mem_upper (P.mem_upper_of_notMem hz)]
        exact (h₂ _).symm)) z z']

/-- An angle is a disc in the line between its values at the ends. -/
theorem isWhitneyDisk_univ (L : C(closedBall (0 : ℂ) 1, ℝ)) :
    IsWhitneyDisk univ univ (L StripPath.bottomPoint) (L StripPath.topPoint) L :=
  ⟨fun _ hz => congrArg L (Subtype.ext hz), fun _ hz => congrArg L (Subtype.ext hz),
    fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩

/-- An angle is a triangle in the line between its values at the vertices. -/
theorem isWhitneyTriangle_univ (L : C(closedBall (0 : ℂ) 1, ℝ)) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = -1) :
    IsWhitneyTriangle univ univ univ (L StripPath.bottomPoint) (L z) (L StripPath.topPoint) L :=
  ⟨fun _ h => congrArg L (Subtype.ext h), fun _ h => congrArg L (Subtype.ext (h.trans hz.symm)),
    fun _ h => congrArg L (Subtype.ext h), fun _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _⟩

/-- A class spliced at its first vertex with a disc whose angles increase by `p`. -/
theorem HasTurns.spliceFirst {c : TriangleClass Ta Tb Tc x' y v} {t : κ → ℝ × ℝ}
    (hc : HasTurns h c t) {d : C(closedBall (0 : ℂ) 1, X)} (hd : IsWhitneyDisk Ta Tb x x' d)
    {p : κ → ℝ}
    (hp : ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (d z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = p a) :
    HasTurns h (spliceFirst (Quot.mk _ ⟨d, hd⟩) c) fun a => ((t a).1 + p a, (t a).2 + p a) := by
  obtain ⟨u, hu, rfl, ht⟩ := hc
  have N := isIncomingNeck_standard
  refine ⟨_, N.isWhitneyTriangle_first hd hu (N.fits_first.eq_node
    (boundaryIn_discBoundary.2 hd) (boundaryIn_triangleBoundary.2 hu)),
    (spliceFirst_eq N hd hu _).symm, fun a Θ hΘ z hz => ?_⟩
  obtain ⟨L₁, L₂, hn, hL₁, hL₂, hdiff⟩ := Pinch.exists_angle_splice _ (h a) _ hΘ
  -- the angles meet at the node
  have hnode : L₁ StripPath.topPoint = L₂ StripPath.bottomPoint := by
    have h₁ : L₁ (N.pinch 1 1).node₁ = L₁ StripPath.topPoint := mem_singleton_iff.1
      ((N.fits_first (Ta := univ) (Tb := univ) (Tc := univ) (y := (0 : ℝ)) (v := (0 : ℝ))).node₁
        ((boundaryIn_discBoundary.2 (isWhitneyDisk_univ L₁)) _ (N.pinch 1 1).norm_node₁))
    have h₂ : L₂ (N.pinch 1 1).node₂ = L₂ StripPath.bottomPoint := mem_singleton_iff.1
      ((N.fits_first (Ta := univ) (Tb := univ) (Tc := univ) (x := (0 : ℝ))).node₂
        ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₂ hz)) _
          (N.pinch 1 1).norm_node₂))
    rw [← h₁, ← h₂, hn]
  have hL := N.isWhitneyTriangle_first (hnode ▸ isWhitneyDisk_univ L₁)
    (isWhitneyTriangle_univ L₂ hz) hn
  have h1 := Prod.ext_iff.1 (ht a L₂ hL₂ z hz)
  have hd₁ := hp a L₁ hL₁
  rw [hnode] at hd₁
  have hb := hL.1 StripPath.bottomPoint rfl
  refine Prod.ext ?_ ?_ <;> simp only [hdiff, hb, hL.2.1 z hz, hL.2.2.1 StripPath.topPoint rfl] <;>
    linarith [h1.1, h1.2]

/-- A class spliced at its second vertex with a disc whose angles increase by `p`. -/
theorem HasTurns.spliceSecond {c : TriangleClass Ta Tb Tc x y' v} {t : κ → ℝ × ℝ}
    (hc : HasTurns h c t) {d : C(closedBall (0 : ℂ) 1, X)} (hd : IsWhitneyDisk Tb Tc y y' d)
    {p : κ → ℝ}
    (hp : ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (d z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = p a) :
    HasTurns h (spliceSecond (Quot.mk _ ⟨d, hd⟩) c) fun a => ((t a).1 - p a, (t a).2) := by
  obtain ⟨u, hu, rfl, ht⟩ := hc
  have N := isIncomingNeck_standard
  refine ⟨_, N.isWhitneyTriangle_second hd hu (N.fits_second.eq_node
    (boundaryIn_discBoundary.2 hd) (boundaryIn_triangleBoundary.2 hu)),
    (spliceSecond_eq N hd hu _).symm, fun a Θ hΘ z hz => ?_⟩
  obtain ⟨L₁, L₂, hn, hL₁, hL₂, hdiff⟩ := Pinch.exists_angle_splice _ (h a) _ hΘ
  -- the angles meet at the node
  have hnode : L₁ StripPath.topPoint = L₂ z := by
    have h₁ : L₁ (N.pinch circleI circleNegI).node₁ = L₁ StripPath.topPoint := mem_singleton_iff.1
      ((N.fits_second (Ta := univ) (Tb := univ) (Tc := univ) (x := (0 : ℝ)) (v := (0 : ℝ))).node₁
        ((boundaryIn_discBoundary.2 (isWhitneyDisk_univ L₁)) _
          (N.pinch circleI circleNegI).norm_node₁))
    have h₂ : L₂ (N.pinch circleI circleNegI).node₂ = L₂ z := mem_singleton_iff.1
      ((N.fits_second (Ta := univ) (Tb := univ) (Tc := univ) (y := (0 : ℝ))).node₂
        ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₂ hz)) _
          (N.pinch circleI circleNegI).norm_node₂))
    rw [← h₁, ← h₂, hn]
  have hL := N.isWhitneyTriangle_second (hnode ▸ isWhitneyDisk_univ L₁)
    (isWhitneyTriangle_univ L₂ hz) hn
  have h1 := Prod.ext_iff.1 (ht a L₂ hL₂ z hz)
  have hd₁ := hp a L₁ hL₁
  rw [hnode] at hd₁
  have hb := hL.1 StripPath.bottomPoint rfl
  refine Prod.ext ?_ ?_ <;> simp only [hdiff, hb, hL.2.1 z hz, hL.2.2.1 StripPath.topPoint rfl] <;>
    linarith [h1.1, h1.2]

/-- A class spliced at its third vertex with a disc whose angles increase by `p`. -/
theorem HasTurns.spliceThird {c : TriangleClass Ta Tb Tc x y v'} {t : κ → ℝ × ℝ}
    (hc : HasTurns h c t) {d : C(closedBall (0 : ℂ) 1, X)} (hd : IsWhitneyDisk Ta Tc v' v d)
    {p : κ → ℝ}
    (hp : ∀ a (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h a (d z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = p a) :
    HasTurns h (spliceThird c (Quot.mk _ ⟨d, hd⟩)) fun a => ((t a).1, (t a).2 + p a) := by
  obtain ⟨u, hu, rfl, ht⟩ := hc
  have N := isOutgoingNeck_standard
  refine ⟨_, N.isWhitneyTriangle_third hu hd (N.fits_third.eq_node
    (boundaryIn_triangleBoundary.2 hu) (boundaryIn_discBoundary.2 hd)),
    (spliceThird_eq N hu hd _).symm, fun a Θ hΘ z hz => ?_⟩
  obtain ⟨L₂, L₁, hn, hL₂, hL₁, hdiff⟩ := Pinch.exists_angle_splice _ (h a) _ hΘ
  -- the angles meet at the node
  have hnode : L₂ StripPath.topPoint = L₁ StripPath.bottomPoint := by
    have h₂ : L₂ N.pinch.node₁ = L₂ StripPath.topPoint := mem_singleton_iff.1
      ((N.fits_third (Ta := univ) (Tb := univ) (Tc := univ) (v := (0 : ℝ))).node₁
        ((boundaryIn_triangleBoundary.2 (isWhitneyTriangle_univ L₂ hz)) _ N.pinch.norm_node₁))
    have h₁ : L₁ N.pinch.node₂ = L₁ StripPath.bottomPoint := mem_singleton_iff.1
      ((N.fits_third (Ta := univ) (Tb := univ) (Tc := univ) (x := (0 : ℝ)) (y := (0 : ℝ))).node₂
        ((boundaryIn_discBoundary.2 (isWhitneyDisk_univ L₁)) _ N.pinch.norm_node₂))
    rw [← h₂, ← h₁, hn]
  have hL := N.isWhitneyTriangle_third (isWhitneyTriangle_univ L₂ hz)
    (hnode ▸ isWhitneyDisk_univ L₁) hn
  have h1 := Prod.ext_iff.1 (ht a L₂ hL₂ z hz)
  have hd₁ := hp a L₁ hL₁
  have hb := hL.1 StripPath.bottomPoint rfl
  refine Prod.ext ?_ ?_ <;> simp only [hdiff, hb, hL.2.1 z hz, hL.2.2.1 StripPath.topPoint rfl] <;>
    linarith [h1.1, h1.2]

end FurtherProofs.RationalSurgery.FloerAnalysis
