/-
Periodic domains of a stabilised triple from domains of the two pieces.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Jumps
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Parts
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# Periodic domains of a stabilised triple

A periodic domain of two families of the triple and one of the two circles of the torus glue to a
periodic domain of the two families of the model.

## Main results

* `FurtherProofs.NeckTriangles.isPeriodicDomain_handleDomain`: the glued domain.
* `FurtherProofs.NeckTriangles.hasJump_handleDomain`: its jumps.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Stab
  FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- A periodic domain of two families splits. -/
theorem isSplit_pair {n : ℕ} {D : MultiDiagram n} {i j : Fin n} (hij : i ≠ j) {b : Set D.Surface}
    {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) b f) :
    IsSplit (circleSet (D.curve i)) (circleSet (D.curve j)) f := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  exact isSplit_of_isPeriodicDomain (isClosed_familySet D.isCurveFamily_curve i)
    (isClosed_familySet D.isCurveFamily_curve j)
    (fun q hq => (D.pair i j hij).exists_isCrossingChart hq) hf

/-- A periodic domain is constant on a connected set off the circles. -/
theorem eq_of_isPeriodicDomain {X : Type*} [TopologicalSpace X] {A B b U : Set X} {f : X → ℤ}
    (hf : IsPeriodicDomain univ A B b f) (hU : IsPreconnected U) (hA : Disjoint U A)
    (hB : Disjoint U B) {p q : X} (hp : p ∈ U) (hq : q ∈ U) : f q = f p := by
  have hsub : U ⊆ univ \ (A ∪ B) := fun x hx =>
    ⟨mem_univ x, fun h => h.elim (disjoint_left.1 hA hx) (disjoint_left.1 hB hx)⟩
  exact hf.1 p (hsub hp) q (hU.subset_connectedComponentIn hp hsub hq)

/-- **The glued domain** of a periodic domain of the triple and one of the torus. -/
theorem isPeriodicDomain_handleDomain {i j : Fin 3} (hij : i ≠ j) {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet (D.curve i)) (circleSet (D.curve j)) (range D.w) f)
    {g : AngleTorus → ℤ} (hg : IsPeriodicDomain univ
      (circleSet ((torusMultiDiagram (by norm_num) hδ).curve i))
      (circleSet ((torusMultiDiagram (by norm_num) hδ).curve j))
      (range (torusMultiDiagram (by norm_num) hδ).w) g) :
    IsPeriodicDomain univ (circleSet ((modelMultiDiagram D c hc hdis hδ).curve i))
      (circleSet ((modelMultiDiagram D c hc hdis hδ).curve j))
      (range (modelMultiDiagram D c hc hdis hδ).w)
      (handleDomain (D := D.pair i j hij) c f g) := by
  have hi := disjoint_circleSet hdis hδ i
  have hj := disjoint_circleSet hdis hδ j
  have hfc : ∀ p ∈ (c.coord 0).source, f p = f (c.point 0) := fun p hp =>
    eq_of_isPeriodicDomain hf (isPreconnected_coord_source hc) hi.1 hj.1 (c.point_mem 0) hp
  have hgc : ∀ y ∈ (torusCoordinates.coord 0).source, g y = 0 := fun y hy =>
    (eq_of_isPeriodicDomain hg (isPreconnected_coord_source torusCoordinates_target) hi.2 hj.2
      (torusCoordinates.point_mem 0) hy).trans (hg.2.1 _ ⟨0, rfl⟩)
  refine isPeriodicDomain_of_isSplit (fun q => ?_) ?_
  · rcases mem_oldMap_target_or c q with ht | ht
    · refine exists_split_at (oldMap c).symm (A' := circleSet (D.curve i))
        (B' := circleSet (D.curve j)) (fun x hx h => ?_) (fun x hx h => ?_) (isSplit_pair hij hf)
        (fun x hx => ?_) ht
      · exact (circleSet_modelMultiDiagram hc hdis hδ i).superset
          (Or.inl ⟨_, h, (oldMap c).right_inv hx⟩)
      · exact (circleSet_modelMultiDiagram hc hdis hδ j).superset
          (Or.inl ⟨_, h, (oldMap c).right_inv hx⟩)
      · have := handleDomain_oldMap (D := D.pair i j hij) hfc hgc ((oldMap c).map_target hx)
        rwa [(oldMap c).right_inv hx] at this
    · obtain ⟨U, hU, hqU, u, v, hu, hv, huv⟩ := exists_split_at (newMap c).symm
        (A := circleSet ((modelMultiDiagram D c hc hdis hδ).curve i))
        (B := circleSet ((modelMultiDiagram D c hc hdis hδ).curve j)) (fun x hx h =>
          (circleSet_modelMultiDiagram hc hdis hδ i).superset
            (Or.inr ⟨_, h, (newMap c).right_inv hx⟩)) (fun x hx h =>
          (circleSet_modelMultiDiagram hc hdis hδ j).superset
            (Or.inr ⟨_, h, (newMap c).right_inv hx⟩)) (isSplit_pair hij hg)
        (φ := fun x => handleDomain (D := D.pair i j hij) c f g x - f (c.point 0)) (fun x hx => by
          have := handleDomain_newMap (D := D.pair i j hij) hfc hgc ((newMap c).map_target hx)
          rw [(newMap c).right_inv hx] at this
          simp only [this, add_sub_cancel_left]) ht
      exact ⟨U, hU, hqU, fun x => u x + f (c.point 0), v, hu.add continuousOn_const, hv,
        fun x hx => by linarith [huv x hx]⟩
  · rintro _ ⟨m, rfl⟩
    refine (handleDomain_oldMap (D := D.pair i j hij) hfc hgc ?_).trans (hf.2.1 _ ⟨m, rfl⟩)
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 m)

/-- **The jumps of the glued domain** across one family of the model off another one. -/
theorem hasJump_handleDomain {a b i j : Fin 3} (hab : a ≠ b) {f : D.Surface → ℤ}
    {g : AngleTorus → ℤ} (hf : ∀ p ∈ (c.coord 0).source, f p = f (c.point 0))
    (hg : ∀ y ∈ (torusCoordinates.coord 0).source, g y = 0) {r : Fin D.d → ℤ} {s : ℤ}
    (hr : ∀ k t, (∀ n, D.curve j k (Circle.exp t) ∉ range (D.curve i n)) →
      HasJump f (D.curve j k) t (r k))
    (hs : ∀ t, δ j (Circle.exp t) ∉ range (δ i) → HasJump g (δ j) t s) (k : Fin (D.d + 1)) (t : ℝ)
    (h : ∀ n, (modelMultiDiagram D c hc hdis hδ).curve j k (Circle.exp t) ∉
      range ((modelMultiDiagram D c hc hdis hδ).curve i n)) :
    HasJump (handleDomain (D := D.pair a b hab) c f g)
      ((modelMultiDiagram D c hc hdis hδ).curve j k) t (Fin.snoc (α := fun _ => ℤ) r s k) := by
  obtain ⟨hold, hnew⟩ := curve_modelMultiDiagram hc hdis hδ i
  obtain ⟨hold', hnew'⟩ := curve_modelMultiDiagram hc hdis hδ j
  induction k using Fin.lastCases with
  | last =>
    rw [hnew', Fin.snoc_last]
    refine hasJump_handleDomain_new (D := D.pair a b hab) hc hf hg (hδ.notMem j) (hs t ?_)
    rintro ⟨u, hu⟩
    exact h (Fin.last _) ⟨u, by rw [hnew, hnew']; exact congrArg (newMap c) hu⟩
  | cast k =>
    rw [hold', Fin.snoc_castSucc]
    refine hasJump_handleDomain_old (D := D.pair a b hab) hf hg
      ((curve_notMem_coord_source hdis).1 j k) (hr k t fun n => ?_)
    rintro ⟨u, hu⟩
    exact h n.castSucc ⟨u, by rw [hold, hold']; exact congrArg (oldMap c) hu⟩

end FurtherProofs.NeckTriangles

end
