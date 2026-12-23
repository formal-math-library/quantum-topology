/-
An oriented link diagram as a projection of a link together with the empty graph.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.Raw.Checkerboard

/-!
# Link diagrams as projections without a graph

An oriented link diagram is a regular planar projection of a link together with the empty graph, and
every such projection is an oriented link diagram.  The linking matrix of the diagram is the linking
matrix of the projection.

## Main definitions and results

* `FurtherTheory.GraphPD.linkingMatrix_ofLink`: the linking matrices agree.
* `FurtherTheory.GraphPD.exists_rename_eq_ofLink`: every projection without a graph is an oriented
  link diagram.
-/

open Equiv CombinatorialMapB

namespace FurtherTheory.GraphPD

/-- **The linking matrix of a link diagram** is the linking matrix of the diagram as a projection of
a link together with the empty graph. -/
theorem linkingMatrix_ofLink (D : Diagram.PD) (o : D.Orientation) :
    (ofLink D o).linkingMatrix = D.linkingMatrix o :=
  rfl

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- A projection with other names for its edges. -/
def rename (G : GraphPD ι) (e : ι ≃ κ) : GraphPD κ :=
  { G with
    edge := fun d => e (G.edge d)
    edge_eq_iff := fun d d' => e.injective.eq_iff.trans (G.edge_eq_iff d d') }

/-- The linking matrix does not depend on the names of the edges. -/
theorem linkingMatrix_rename [DecidableEq ι] [DecidableEq κ] (G : GraphPD ι) (e : ι ≃ κ) (i j : ι) :
    (G.rename e).linkingMatrix (e i) (e j) = G.linkingMatrix i j := by
  have h : ∀ c, ((G.rename e).upper c = e j ∧ (G.rename e).lower c = e i) ↔
      (G.upper c = j ∧ G.lower c = i) := fun _ => and_congr e.injective.eq_iff e.injective.eq_iff
  change ∑ c with (G.rename e).upper c = e j ∧ (G.rename e).lower c = e i, (G.rename e).sign c =
    ∑ c with G.upper c = j ∧ G.lower c = i, G.sign c
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => if_congr (h c) rfl rfl

/-- A raw code is planar exactly when its arcs are drawn in the plane. -/
theorem isPlanar_raw_iff (R : Diagram.RawPD) : IsPlanar R.rotPerm R.edgePerm ↔ R.IsPlanar := by
  rw [isPlanar_iff_euler, R.numOrbits_rotPerm, R.numOrbits_edgePerm, R.numOrbits_rotPerm_edgePerm,
    ← Diagram.RawPD.numCycles_eq_numOrbits]
  unfold Diagram.RawPD.IsPlanar Diagram.RawPD.numFaces
  omega

/-- **Every projection without a graph is an oriented link diagram**, up to the names of its
edges. -/
theorem exists_rename_eq_ofLink (G : GraphPD ι) (h : G.numTips = 0) :
    ∃ (D : Diagram.PD) (o : D.Orientation) (e : ι ≃ D.Component), G.rename e = ofLink D o := by
  classical
  obtain ⟨n, t, turn, arc, arc_arc, planar, oddOver, out, out_arc, out_opp, edge, edge_eq_iff⟩ := G
  obtain rfl : t = 0 := h
  let s : Dart n 0 ≃ Fin n × ZMod 4 := sumEmpty _ _
  let R : Diagram.RawPD :=
    { numCrossings := n
      edge := fun d => s (arc (s.symm d))
      edge_edge := fun d => by simp [arc_arc]
      edge_ne := fun d hd => by
        have h₁ : arc (s.symm d) = s.symm d := by simpa using congrArg s.symm hd
        exact Bool.not_ne_self _ ((out_arc (s.symm d)).symm.trans (congrArg out h₁))
      isOver := Diagram.PD.overOfOdd oddOver
      isOver_rot := Diagram.PD.overOfOdd_rot oddOver
      loops := Nat.card {i : ι // ¬ ∃ d, edge d = i} }
  have hR : R.IsPlanar := by
    rw [← isPlanar_raw_iff, ← isPlanar_permCongr_iff s.symm]
    convert planar using 1
    · ext (d | i)
      · rfl
      · exact i.elim0
    · ext1 d
      change s.symm (s (arc (s.symm (s d)))) = arc d
      rw [s.symm_apply_apply, s.symm_apply_apply]
  let D := R.toPD hR
  have harc : arc = sumCongr D.edgePerm 1 := by
    ext1 (d | i)
    · exact (s.symm_apply_apply (arc (Sum.inl d))).symm
    · exact i.elim0
  let o : D.Orientation :=
    { out := fun d => out (s.symm d)
      out_edge := fun d => by
        change out (s.symm (s (arc (s.symm d)))) = _
        rw [s.symm_apply_apply, out_arc]
      out_opp := fun d => out_opp d.1 d.2
      loopDir := fun _ => true }
  let f : D.Dart → {i : ι // ∃ d, edge d = i} := fun d => ⟨edge (s.symm d), _, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, d, rfl⟩
    exact ⟨s d, Subtype.ext (congrArg edge (s.symm_apply_apply d))⟩
  have hker : ∀ d d' : D.Dart, D.componentSetoid d d' ↔ f d = f d' := fun d d' => by
    rw [Subtype.ext_iff, ← eqvGen_ofLink_iff, ← harc]
    exact (edge_eq_iff _ _).symm
  let e : D.Component ≃ ι :=
    (sumCongr ((Quotient.congrRight hker).trans (Setoid.quotientKerEquivOfSurjective f hf))
      (Finite.equivFin {i : ι // ¬ ∃ d, edge d = i}).symm).trans
      (Equiv.sumCompl fun i : ι => ∃ d, edge d = i)
  have he : ∀ d, e (D.componentOf d) = edge (s.symm d) := fun d => rfl
  refine ⟨D, o, e.symm, ?_⟩
  unfold rename ofLink
  dsimp only
  congr 1
  · exact Subsingleton.elim _ _
  · funext c
    exact (Bool.true_beq (oddOver c)).symm
  · funext d
    rcases d with d | i
    · rfl
    · exact i.elim0
  · funext d
    rcases d with d | i
    · exact e.symm_apply_eq.2 (he d).symm
    · exact i.elim0

end FurtherTheory.GraphPD
