import Canon.Lemmas.Links.Proofs.Skein.StatedTangleThickening
import Canon.Lemmas.Links.Proofs.Skein.TangleEnds
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.EdgeDegree
import Canon.Skein.Stated.Category

/-!
# The degree of a stated tangle at the boundary edges

The degree of a stated tangle at a boundary edge of the surface is the sum of the signs of its ends
on this edge. The library has two kinds of stated tangles. Those of `Canon.Skein.StatedTangle` are
smooth framed curves over a surface with boundary, whose boundary edges are the components of its
boundary; those of `ArcMarkedSurface.StatedTangle` are made of tubes over a compact surface with
marked arcs in its boundary. The marked arcs are the boundary edges of the open surface
`Published.Links.MarkedArcs.openSurface`. A smooth tangle over the open surface is thickened to a
tangle made of tubes, with the same ends and the same signs, and every tangle made of tubes has the
same stated ends as a smooth one.

The first notion also allows the ends to be weighed by any function on the surface, with values in
an abelian group. The degree at one edge is the case of the weight `1` on this edge and `0`
elsewhere, and the degrees at all edges give the degree for every weight that is constant on the
edges.

## Main results

* `Published.Links.EdgeDegree.edgeDegree`: the two notions agree.
* `Published.Links.EdgeDegree.exists_sameEnds`: smooth tangles with the ends of given ones.
* `Published.Links.EdgeDegree.edgeDegree_eq_indicator`: the degree at one edge.
* `Published.Links.EdgeDegree.edgeDegree_eq_sum`: the degree for other weights.
-/

noncomputable section

open Set unitInterval
open Published.Links.MarkedArcs Published.Links.TangleTubes Published.Links.ThickenedTangle
open scoped Manifold ContDiff

namespace Published.Links.EdgeDegree

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {S : ArcMarkedSurface (𝓡∂ 2) F} {L : S.StatedTangle}
  {α : Canon.Skein.StatedTangle (openSurface S)}

/-- The tangles `L` and `α` have the same stated ends: their arcs correspond to each other in such a
way that corresponding ends lie on the same marked arc and have the same sign. -/
def SameEnds (L : S.StatedTangle) (α : Canon.Skein.StatedTangle (openSurface S)) : Prop :=
  ∃ e : Fin α.numArcs ≃ L.κ, ∀ i b, L.state (e i) b = α.state (i, b) ∧ ∀ a,
    (L.arc (e i) (half, cond b 1 0, half)).1 ∈ range (S.edge a) ↔
      ((α.endPoint (i, b)).proj.1 : F) ∈ range (S.edge a)

/-- A thickening has the same stated ends. -/
theorem _root_.Published.Links.ThickenedTangle.Thickening.sameEnds (h : Thickening L α) :
    SameEnds L α := by
  refine ⟨h.arcs, fun i b => ⟨h.state i b, fun a => ?_⟩⟩
  have e := congrArg Prod.fst (h.arc_core i (cond b 1 0))
  rw [show (L.arc (h.arcs i) (half, cond b 1 0, half)).1 = ((α.endPoint (i, b)).proj.1 : F) from
    e.trans (by cases b <;> rfl)]

/-- The middle point of a marked arc. -/
def middle (a : S.Edge) : openSurface S :=
  ⟨S.edge a half, edge_mem_openSurface a (Subtype.mk_lt_mk.2 (by norm_num))
    (Subtype.mk_lt_mk.2 (by norm_num))⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem middle_mem (a : S.Edge) : (middle a : F) ∈ range (S.edge a) := ⟨half, rfl⟩

/-- Every stated tangle made of tubes has the same stated ends as a smooth one. -/
theorem exists_sameEnds (o : Canon.ManifoldOrientation (𝓡∂ 2) F) (L : S.StatedTangle) :
    ∃ α : Canon.Skein.StatedTangle (openSurface S), SameEnds L α := by
  choose m hm using fun (k : L.κ) (b : Bool) => (L.end_mem k b half).1
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  have hj : ∀ k, Joined (middle (m k false)) (middle (m k true)) := fun k => by
    have h1 : ∀ b, Joined (middle (m k b) : F) (L.arc k (half, cond b 1 0, half)).1 := fun b => by
      obtain ⟨s, hs⟩ := hm k b
      exact hs ▸ (PathConnectedSpace.joined half s).map (S.edge (m k b)).continuous
    have h2 : Joined (L.arc k (half, 0, half)).1 (L.arc k (half, 1, half)).1 :=
      (PathConnectedSpace.joined (0 : I) 1).map (f := fun t => (L.arc k (half, t, half)).1)
        (by fun_prop)
    exact InnerVectors.joined_opens InnerVectors.one_lt_rank_plane
      (fun x hx => mem_openSurface_of_isInteriorPoint hx)
      ((h1 false).trans (h2.trans (h1 true).symm))
  obtain ⟨α, e, he⟩ := TangleEnds.exists_statedTangle (o.restrict (openSurface S))
    (z := fun k b => middle (m k b))
    (fun k b => (Manifold.mem_boundary_opens_iff _ _).2 (S.edge_mem _ _)) hj L.state
  refine ⟨α, e, fun i b => ⟨(he i b).2.symm, fun a => ?_⟩⟩
  rw [(he i b).1]
  exact ⟨fun h => edge_unique (hm (e i) b) h ▸ middle_mem _,
    fun h => edge_unique (middle_mem _) h ▸ hm (e i) b⟩

/-- The degree at one marked arc is the degree for the weight `1` on this arc and `0` elsewhere. -/
theorem edgeDegree_eq_indicator (h : SameEnds L α) (a : S.Edge) :
    L.edgeDegree a =
      α.edgeDegree fun x : openSurface S => (range (S.edge a)).indicator 1 (x : F) := by
  classical
  obtain ⟨e, he⟩ := h
  rw [ArcMarkedSurface.StatedTangle.edgeDegree, Finset.sum_filter,
    Canon.Skein.StatedTangle.edgeDegree]
  refine (Fintype.sum_equiv (e.prodCongr (Equiv.refl Bool)) _ _ fun p => ?_).symm
  obtain ⟨h1, h2⟩ := he p.1 p.2
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, h1,
    indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr (h2 a).symm rfl rfl

/-- The degree for weights that are constant on the boundary edges is the combination of these
weights with the degrees at the marked arcs. -/
theorem edgeDegree_eq_sum (h : SameEnds L α) {A : Type*} [AddCommGroup A] {w : openSurface S → A}
    (hw : ∀ x y, Canon.Skein.SameBoundaryEdge x y → w x = w y) :
    α.edgeDegree w = ∑ a, L.edgeDegree a • w (middle a) := by
  simp only [edgeDegree_eq_indicator h, Canon.Skein.StatedTangle.edgeDegree, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb : (𝓡∂ 2).IsBoundaryPoint ((α.endPoint p).proj.1 : F) :=
    (Manifold.mem_boundary_opens_iff _ _).1 (α.isTangleBand.end_boundary p.1 p.2)
  obtain ⟨a, ha⟩ := exists_mem_edge (α.endPoint p).proj.1.2 hb
  rw [Finset.sum_eq_single a]
  · rw [indicator_of_mem ha, Pi.one_apply, smul_eq_mul, mul_one,
      hw _ (middle a) ((sameBoundaryEdge_iff hb).2 ⟨a, ha, half, rfl⟩)]
  · intro b _ hba
    rw [indicator_of_notMem fun hb => hba (edge_unique hb ha), smul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- **The two degrees of stated tangles agree.** Every smooth stated tangle over the open surface of
an oriented surface with marked arcs has a thickening, which is made of tubes about it and has the
same stated ends, and every stated tangle made of tubes has the same stated ends as a smooth one.
For all tangles `L` and `α` of the two kinds with the same stated ends, the degree
`ArcMarkedSurface.StatedTangle.edgeDegree` of `L` at a marked arc is the degree
`Canon.Skein.StatedTangle.edgeDegree` of `α` for the weight `1` on this arc and `0` elsewhere. For
all weights that are constant on the boundary edges the degree of `α` is the sum of the weights of
the marked arcs, multiplied by the degrees of `L`. -/
theorem edgeDegree (o : Canon.ManifoldOrientation (𝓡∂ 2) F) (S : ArcMarkedSurface (𝓡∂ 2) F) :
    (∀ α : Canon.Skein.StatedTangle (openSurface S), ∃ L : S.StatedTangle,
      Nonempty (Thickening L α) ∧ SameEnds L α) ∧
    (∀ L : S.StatedTangle, ∃ α : Canon.Skein.StatedTangle (openSurface S), SameEnds L α) ∧
    ∀ (L : S.StatedTangle) (α : Canon.Skein.StatedTangle (openSurface S)), SameEnds L α →
      (∀ a, L.edgeDegree a =
        α.edgeDegree fun x : openSurface S => (range (S.edge a)).indicator 1 (x : F)) ∧
      ∀ (A : Type*) [AddCommGroup A] (w : openSurface S → A),
        (∀ x y, Canon.Skein.SameBoundaryEdge x y → w x = w y) →
          α.edgeDegree w = ∑ a, L.edgeDegree a • w (middle a) :=
  ⟨fun α => (exists_thickening o α).imp fun _ ⟨h⟩ => ⟨⟨h⟩, h.sameEnds⟩, exists_sameEnds o,
    fun _ _ h => ⟨edgeDegree_eq_indicator h, fun _ _ _ hw => edgeDegree_eq_sum h hw⟩⟩

end Published.Links.EdgeDegree
