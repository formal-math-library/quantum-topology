/-
An orientation and a frame of the suspended tetrahedral graph.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence
import Canon.Lemmas.FurtherTheory.ShadowFrames.ListedTriangles
import Canon.Lemmas.FurtherTheory.TetrahedralSymbol.SymbolProduct
import Canon.Lemmas.Topology.PiecewiseLinear.ShadowModelTables

/-!
# The suspended tetrahedral graph

The suspension of the edges of a tetrahedron is a closed simple polyhedron with two true vertices,
the apexes, four singular edges between them and six open discs.  Six points span it, the apexes `0`
and `5` and the corners `1, …, 4` of the tetrahedron.  The frame given here lists the germs at the
apex `5` in the mirror image of those at `0`, up to one turn.

## Main definitions

* `FurtherTheory.SuspendedTetrahedron.regionOrientation`: the six discs, oriented.
* `FurtherTheory.SuspendedTetrahedron.mirrorFrame`: the frame.
* `FurtherTheory.SuspendedTetrahedron.edgeIndex`: the disc of a triangle.

## Main results

* `FurtherTheory.SuspendedTetrahedron.edge_bijective`,
  `FurtherTheory.SuspendedTetrahedron.node_bijective`: the eight singular edges of the triangulation
  and their six ends.
* `FurtherTheory.SuspendedTetrahedron.germLeg_eq`: the legs of the germs.
-/

noncomputable section

namespace FurtherTheory.SuspendedTetrahedron

open ShadowFrames Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel
  Geometry.SimplicialComplex.ShadowModels

/-- The listings of the germs at the apexes `0` and `5`. -/
def apexSide : Fin 6 → Fin 6 → Fin 3 → Fin 6 :=
  ![![![0, 0, 0], ![3, 4, 2], ![1, 4, 3], ![2, 4, 1], ![3, 2, 1], ![0, 0, 0]], 0, 0, 0, 0,
    ![![0, 0, 0], ![2, 4, 3], ![3, 4, 1], ![1, 4, 2], ![3, 1, 2], ![0, 0, 0]]]

/-- The listings of the germs: those at `5` mirror those at `0`. -/
def mirrorSide (i j : Fin 6) (l : Fin 3) : Fin 6 :=
  if i = 0 ∨ i = 5 then apexSide i j l else apexSide 0 i (if j = 0 then l.rev else l)

/-- The numberings of the four germs at the apexes. -/
def mirrorQuad (i : Fin 6) : Fin 4 → Fin 6 :=
  if i = 0 then ![1, 2, 3, 4] else ![2, 1, 3, 4]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {T : Geometry.SimplicialComplex ℝ E} {p : Fin 6 → E} (h : IsListed T suspensionTriangles p)

/-- The orientation in which `0 i j` is positive for `i < j`. -/
def regionOrientation : T.RegionOrientation :=
  h.orientation card_suspensionTriangles suspensionSign
    (fun a _ _ => by
      unfold suspensionSign
      dsimp only
      split_ifs <;> simp)
    suspensionSign_comp_perm suspensionSign_opposite

/-- The frame in which the apex `5` mirrors the apex `0`. -/
def mirrorFrame : T.GermFrame :=
  h.frame card_suspensionTriangles mirrorSide suspensionFirst (fun _ => ![5, 0]) mirrorQuad
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The vertices between the apexes. -/
def ring (j : Fin 4) : Fin 6 :=
  j.succ.castSucc

section Index

include h

theorem isSingularEdge_iff (i j : Fin 6) :
    T.IsSingularEdge (p i) (p j) ↔ j ∈ nbrs suspensionTriangles i := by
  rw [h.isSingularEdge_iff card_suspensionTriangles]
  simp [h.injective.eq_iff, nbrs]

theorem ncard_branches (i : Fin 6) :
    (T.branches (p i)).ncard = if i = 0 ∨ i = 5 then 4 else 2 := by
  rw [h.ncard_branches card_suspensionTriangles]
  revert i
  decide +kernel

theorem ncard_branches_of_isSingularEdge {w x : E} (hs : T.IsSingularEdge w x) :
    (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4 := by
  obtain ⟨i, -, rfl, -⟩ := (h.isSingularEdge_iff card_suspensionTriangles w x).1 hs
  rw [ncard_branches h]
  split_ifs <;> simp

end Index

/-- The first ends of the eight singular edges. -/
def edge : Fin 4 ⊕ Fin 4 → FirstEnds (mirrorFrame h)
  | .inl j => ⟨(p 0, p (ring j)), (isSingularEdge_iff h _ _).2 (by revert j; decide +kernel), by
      simp only [mirrorFrame, IsListed.frame, h.number_apply]; revert j; decide⟩
  | .inr j => ⟨(p (ring j), p 5), (isSingularEdge_iff h _ _).2 (by revert j; decide +kernel), by
      simp only [mirrorFrame, IsListed.frame, h.number_apply]; revert j; decide⟩

theorem edge_bijective : Function.Bijective (edge h) := by
  constructor
  · rintro (i | i) (j | j) e <;> simp only [edge, Subtype.mk.injEq, Prod.mk.injEq,
      h.injective.eq_iff] at e <;> revert e <;> revert i j <;> decide
  · rintro ⟨⟨w, x⟩, hs, hf⟩
    obtain ⟨i, j, rfl, rfl, -⟩ := (h.isSingularEdge_iff card_suspensionTriangles w x).1 hs
    rw [isSingularEdge_iff h] at hs
    simp only [mirrorFrame, IsListed.frame, h.number_apply] at hf
    have key : ∀ i j : Fin 6, j ∈ nbrs suspensionTriangles i → suspensionFirst i j = true →
        (∃ l, 0 = i ∧ ring l = j) ∨ ∃ l, ring l = i ∧ 5 = j := by decide +kernel
    obtain ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ := key i j hs hf
    exacts [⟨.inl l, rfl⟩, ⟨.inr l, rfl⟩]

/-- The six nodes. -/
def node : Fin 4 ⊕ Fin 2 → Nodes T
  | .inl j => .inl ⟨p (ring j), by rw [ncard_branches h, if_neg (by revert j; decide)]⟩
  | .inr j => .inr ⟨p (![0, 5] j), by rw [ncard_branches h, if_pos (by revert j; decide)]⟩

theorem node_bijective : Function.Bijective (node h) := by
  constructor
  · rintro (i | i) (j | j) e <;> simp only [node, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
      h.injective.eq_iff, reduceCtorEq] at e <;> revert e <;> revert i j <;> decide
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · obtain ⟨i, rfl⟩ := h.exists_eq_of_branches card_suspensionTriangles (w := w) (by omega)
      have hi := hw
      rw [ncard_branches h] at hi
      obtain ⟨j, rfl⟩ : ∃ j, ring j = i := by revert hi; clear hw; revert i; decide
      exact ⟨.inl j, rfl⟩
    · obtain ⟨i, rfl⟩ := h.exists_eq_of_branches card_suspensionTriangles (w := w) (by omega)
      have hi := hw
      rw [ncard_branches h] at hi
      obtain ⟨j, rfl⟩ : ∃ j, ![0, 5] j = i := by revert hi; clear hw; revert i; decide
      exact ⟨.inr j, rfl⟩

/-- The edge of the tetrahedron in a triangle: the edges are `13`, `14`, `12`, `24`, `23`, `34`. -/
def edgeIndex (t : Finset (Fin 6)) : Fin 6 :=
  if 1 ∈ t then if 3 ∈ t then 0 else if 4 ∈ t then 1 else 2
  else if 2 ∈ t then if 4 ∈ t then 3 else 4 else 5

include h in
/-- The triangles of a corner lie in one disc. -/
theorem edgeIndex_eq_of_sameCorner {c : Finset E → Fin 6}
    (hc : ∀ t ∈ suspensionTriangles, c (t.image p) = edgeIndex t) {w : E} {s t : Finset E}
    (hst : T.SameCorner w s t) : c s = c t :=
  h.eq_of_sameCorner card_suspensionTriangles hc (by decide +kernel) hst

section Legs

variable {ι : Type*} {col : Finset E → ι} {φ : Fin 6 → ι}
  (hcol : ∀ t ∈ suspensionTriangles, col (t.image p) = φ (edgeIndex t))

include hcol

theorem germLeg_eq {i j l : Fin 6} (ht : Function.Injective ![i, j, l] ∧
    ({i, j, l} : Finset (Fin 6)) ∈ suspensionTriangles) :
    germLeg (regionOrientation h) col (p i) (p j) (p l) =
      (φ (edgeIndex {i, j, l}), decide (suspensionSign ![i, j, l] = 1)) := by
  have e : ![p i, p j, p l] = p ∘ ![i, j, l] := by ext m; fin_cases m <;> rfl
  have hf : T.IsOrderedFace ![p i, p j, p l] := by
    rw [e, h.isOrderedFace_iff]
    exact ⟨_, rfl, ht.1, _, ht.2, by simp [Finset.subset_iff, Fin.exists_fin_succ, eq_comm]⟩
  have hs : (regionOrientation h).toFun ![p i, p j, p l] = suspensionSign ![i, j, l] := by
    simp only [regionOrientation, IsListed.orientation]
    rw [if_pos hf, e, h.number_comp]
  rw [germLeg, hs, ← hcol _ ht.2]
  simp [Finset.image_insert]

end Legs

end FurtherTheory.SuspendedTetrahedron

end
