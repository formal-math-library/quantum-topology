/-
The edges on the surface of a combinatorial map.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Cells
import Canon.Lemmas.Jordan.CurveTheorem

/-!
# The edges of a glued surface

On the surface of a combinatorial map every edge is a segment between two vertices.  A closed face
is made of the open face and its edges, and near an inner point of an edge there are only the two
faces beside it.  When the surface is connected, so is the map.

## Main definitions

* `FurtherTheory.MapSurface.closedEdge`: the edge of a dart with its two ends.

## Main results

* `FurtherTheory.MapSurface.isArc_closedEdge`: an edge is an arc if its ends are different.
* `FurtherTheory.MapSurface.union_mem_nhds`: the faces beside an edge.
* `FurtherTheory.MapSurface.apply_eq_apply`: a function of the darts that does not change along
  edges and faces is constant if the surface is connected.
-/

open Equiv Equiv.Perm Set Topology Jordan

namespace FurtherTheory.MapSurface

variable {Dart Vertex Edge Face : Type*} [Finite Dart] (P : CombinatorialMapB Dart Vertex Edge Face)
  {d : Dart}

/-- The edge of a dart with its two ends. -/
def closedEdge (d : Dart) : Set (Surface P) := {b | ∃ x, x 2 = 0 ∧ point P d x = b}

/-- The two darts of an edge. -/
theorem closedEdge_flip (d : Dart) : closedEdge P (P.flip d) = closedEdge P d := by
  have h (d : Dart) : closedEdge P d ⊆ closedEdge P (P.flip d) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := exists_swap x
    exact ⟨y, (hy 2).trans hx, (point_flip P hx hy).symm⟩
  exact Subset.antisymm (by simpa only [P.flip_flip] using h (P.flip d)) (h d)

/-- An edge with different ends is an arc. -/
theorem isArc_closedEdge (h : P.vert d ≠ P.vert (P.flip d)) :
    IsArc (closedEdge P d) (vertex P (P.vert d)) (vertex P (P.vert (P.flip d))) := by
  classical
  let s (t : unitInterval) : stdSimplex ℝ (Fin 3) := ⟨![1 - t, t, 0], fun i => by
    fin_cases i
    exacts [sub_nonneg.2 t.2.2, t.2.1, le_rfl], by simp [Fin.sum_univ_three]⟩
  have hs : Continuous s := by fun_prop
  let p : Path (vertex P (P.vert d)) (vertex P (P.vert (P.flip d))) :=
    ⟨⟨fun t => point P d (s t), (continuous_point P d).comp hs⟩,
      point_eq_vertex_iff.2 (.inl ⟨sub_zero _, rfl⟩), point_eq_vertex_iff.2 (.inr ⟨rfl, rfl⟩)⟩
  have hp : Function.Injective p := fun t t' htt' => by
    have h' := congrFun (congrArg Prod.fst (congrArg
      (Quot.lift (weight P) fun _ _ h => h.weight_eq) htt')) (P.vert (P.flip d))
    change (Pi.single (P.vert d) _ + Pi.single (P.vert (P.flip d)) _ : Vertex → ℝ) _ =
      (Pi.single (P.vert d) _ + Pi.single (P.vert (P.flip d)) _ : Vertex → ℝ) _ at h'
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm, zero_add] at h'
    exact Subtype.ext h'
  convert IsArc.of_path p hp
  refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨s t, rfl, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  have hx' := sum_coord x
  have h0 := stdSimplex.zero_le x 0
  have h1 := stdSimplex.zero_le x 1
  exact ⟨⟨x 1, h1, by linarith⟩, congrArg (point P d) (simplex_ext
    (show 1 - x 1 = x 0 by linarith) rfl)⟩

/-- A closed edge is in the closed faces beside it. -/
theorem closedEdge_subset_closure (d : Dart) :
    closedEdge P d ⊆ closure (openFace P (P.face d)) := by
  rw [closure_openFace]
  rintro _ ⟨x, -, rfl⟩
  exact ⟨d, x, rfl, rfl⟩

/-- The edges are off the open faces. -/
theorem disjoint_closedEdge (d : Dart) (F : Face) : Disjoint (closedEdge P d) (openFace P F) := by
  classical
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ h
  rw [mem_openFace_iff, height_point, hx, Pi.single_zero] at h
  exact h.false

variable {P}

/-- A point of a closed face is in the open face or on one of its edges. -/
theorem exists_mem_closedEdge {F : Face} {b : Surface P} (hb : b ∈ closure (openFace P F))
    (h : b ∉ openFace P F) : ∃ d, P.face d = F ∧ b ∈ closedEdge P d := by
  rw [closure_openFace] at hb
  obtain ⟨d, x, rfl, rfl⟩ := hb
  refine ⟨d, rfl, x, ?_, rfl⟩
  by_contra hx
  exact h ⟨d, x, rfl, (stdSimplex.zero_le x 2).lt_of_ne' hx, rfl⟩

/-- Near an inner point of an edge there are only the two faces beside the edge. -/
theorem union_mem_nhds {b : Surface P} (hb : b ∈ closedEdge P d) (h : b ∉ range (vertex P)) :
    openFace P (P.face d) ∪ closedEdge P d ∪ openFace P (P.face (P.flip d)) ∈ 𝓝 b := by
  classical
  have hf : Continuous fun b : Surface P =>
      (Quot.lift (weight P) (fun _ _ h => h.weight_eq) b).2.2.1 d :=
    (continuous_apply d).comp (continuous_quot_lift _ (continuous_weight P)).snd.snd.fst
  have hval (e : Dart) (x : stdSimplex ℝ (Fin 3)) :
      (Quot.lift (weight P) (fun _ _ h => h.weight_eq) (point P e x)).2.2.1 d =
        (Pi.single e (x 0 ^ 2 * x 1) + Pi.single (P.flip e) (x 1 ^ 2 * x 0) : Dart → ℝ) d := rfl
  refine Filter.mem_of_superset ((isOpen_Ioi (a := (0 : ℝ)).preimage hf).mem_nhds ?_)
    fun b' hb' => ?_
  · obtain ⟨x, hx, rfl⟩ := hb
    have hx' := sum_coord x
    have h0 : 0 < x 0 := (stdSimplex.zero_le x 0).lt_of_ne' fun h0 =>
      h ⟨_, (point_eq_vertex_iff.2 (.inr ⟨by linarith, rfl⟩)).symm⟩
    have h1 : 0 < x 1 := (stdSimplex.zero_le x 1).lt_of_ne' fun h1 =>
      h ⟨_, (point_eq_vertex_iff.2 (.inl ⟨by linarith, rfl⟩)).symm⟩
    rw [mem_preimage, hval, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (P.flip_ne d).symm, add_zero]
    exact mul_pos (pow_pos h0 2) h1
  · obtain ⟨e, x, rfl⟩ := exists_point_eq b'
    have he : d = e ∨ d = P.flip e := by
      by_contra! he
      rw [mem_preimage, hval, Pi.add_apply, Pi.single_eq_of_ne he.1, Pi.single_eq_of_ne he.2,
        add_zero] at hb'
      exact (mem_Ioi.1 hb').false
    have hx : point P e x ∈ openFace P (P.face e) ∪ closedEdge P e :=
      (stdSimplex.zero_le x 2).eq_or_lt.symm.imp (fun h => ⟨e, x, rfl, h, rfl⟩)
        fun h => ⟨x, h.symm, rfl⟩
    rcases he with rfl | rfl
    · exact Or.inl hx
    · rw [P.flip_flip, closedEdge_flip]
      exact hx.elim Or.inr fun h => Or.inl (Or.inr h)

/-- **The map of a connected surface is connected**: a function of the darts that does not change
along edges and faces is constant. -/
theorem apply_eq_apply [PreconnectedSpace (Surface P)] {α : Type*} {f : Dart → α}
    (h : ∀ d, f (P.flip d) = f d) (h' : ∀ d, f ((P.rot⁻¹ * P.flip) d) = f d) (d d' : Dart) :
    f d = f d' := by
  let _ : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  let g : Surface P → α := Quot.lift (fun p => f p.1) fun p q hpq => by
    obtain ⟨-, ⟨-, hq⟩ | ⟨-, hq⟩⟩ := hpq
    exacts [(hq ▸ h p.1).symm, (hq ▸ h' p.1).symm]
  have hg : Continuous g := continuous_quot_lift _ (continuous_sigma fun d =>
    show Continuous fun _ => f d from continuous_const)
  exact PreconnectedSpace.constant ‹_› hg (x := corner P d) (y := corner P d')

end FurtherTheory.MapSurface
