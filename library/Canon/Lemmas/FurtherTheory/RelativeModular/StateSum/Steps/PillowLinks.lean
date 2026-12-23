/-
The links on the two sides of lune and bubble H-moves.
-/
import Canon.Lemmas.SpineCalculus.Moves.LinkedTriangulation
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.BubbleCells
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.LuneCells

/-!
# The links across a pillow

Across a lune an edge other than the common one is in the link as before, and of the two halves
of the common edge one is in the link if that edge was, and none otherwise: two would give three
link edges at one vertex. Across a bubble the rerouted edge leaves the link and two of the new
edges enter it.

## Main results

* `SpineCalculus.LuneHMove.edgeOf_keep_mem_link_iff`, `SpineCalculus.LuneHMove.halfEdge_mem_link`,
  `SpineCalculus.LuneHMove.not_halfEdge_mem_link`.
* `SpineCalculus.BubbleHMove.edgeOf_keep_mem_link_iff`,
  `SpineCalculus.BubbleHMove.newEdge_mem_link_iff`.
-/

open QuantumHyperbolic (corner edgePath)
open Equiv TuraevViro TuraevViro.GluedTetrahedra

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L L' : Set M} {H : HTriangulation M L}
  {H' : HTriangulation M L'}

/-- At a corner two edges of the link end. -/
theorem ncard_linkEdges_at (H : HTriangulation M L) (t : H.tri.Tet) (a : Fin 4) :
    {e ∈ H.linkEdges |
      cornerPoint H.quasiRegular t a ∈ edgeEnds H.quasiRegular e}.ncard = 2 := by
  simp only [← cornerPoint_mem_edgeSet_iff]
  exact H.two_edges t a _ rfl

/-- An edge of a tetrahedron lies between two of its corners. -/
theorem exists_edge_eq_edgeOf (T : GluedTetrahedra M) (t : T.Tet) (s : TetEdge) :
    ∃ a b : Fin 4, a ≠ b ∧ T.edge t s = edgeOf T t a b := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
  exact ⟨a, b, hab, by rw [edgeOf_eq hab]; exact congrArg (T.edge t) (Subtype.ext hs)⟩

namespace LuneHMove

variable (m : LuneHMove H H')

/-- An edge other than the common one is in the link as before. -/
theorem edgeOf_keep_mem_link_iff {t : H.tri.Tet} {a b : Fin 4} (hab : a ≠ b)
    (h : edgeOf H.tri t a b ≠ m.oldEdge) :
    edgeOf H'.tri (m.keep t).1 a b ∈ H'.linkEdges ↔ edgeOf H.tri t a b ∈ H.linkEdges := by
  obtain ⟨E, -, -, hE, -⟩ := m.exists_edgeEquiv
  constructor
  · intro hl
    rw [edgeOf_eq hab] at hl ⊢
    exact (m.link_iff _ _).2 ⟨t, _, rfl, hl⟩
  · intro hl
    rw [edgeOf_eq hab] at hl
    obtain ⟨t', s', he, hl'⟩ := (m.link_iff _ _).1 hl
    obtain ⟨a', b', hab', hs'⟩ := exists_edge_eq_edgeOf H.tri t' s'
    obtain ⟨a'', b'', hab'', hs''⟩ := exists_edge_eq_edgeOf H'.tri (m.keep t').1 s'
    rw [← edgeOf_eq hab] at he
    have hp : edgeOf H'.tri (m.keep t').1 a' b' = H'.tri.edge (m.keep t').1 s' := by
      obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 s'.2
      have hx : H.tri.edge t' s' = edgeOf H.tri t' x y := by
        rw [edgeOf_eq hxy]; exact congrArg (H.tri.edge t') (Subtype.ext hs)
      have h1 : edgeOf H.tri t' x y ≠ m.oldEdge := by rwa [← hx, he]
      rw [hE t' a' b' hab' (by rwa [← hs', he]),
        show H'.tri.edge (m.keep t').1 s' = edgeOf H'.tri (m.keep t').1 x y by
          rw [edgeOf_eq hxy]; exact congrArg (H'.tri.edge (m.keep t').1) (Subtype.ext hs),
        hE t' x y hxy h1]
      exact congrArg (fun e => E (.inl e)) (Subtype.ext (hs'.symm.trans hx))
    rw [← hp, hE t' a' b' hab' (by rwa [← hs', he])] at hl'
    rw [hE t a b hab h]
    convert hl' using 4
    rw [← hs', he]

/-- A corner at the named end `0` of a cut side is the end `0` of the common edge. -/
theorem cornerPoint_cutSide_zero (p i : Fin 2) :
    cornerPoint H.quasiRegular (m.toZeroTwoMove.cutSide p i).1 (m.toZeroTwoMove.cutMap p i 0) =
      cornerPoint H.quasiRegular (m.outerSide i).1 (m.outerMap i 0) := by
  fin_cases p
  · rfl
  · refine corner_gluingPerm H.tri H.quasiRegular.1 _ ?_
    rw [← m.outerMap_apex]
    exact (m.outerMap i).injective.ne (by fin_cases i <;> decide)

/-- The common edge is in the link only if one of its halves is. -/
theorem halfEdge_mem_link (h : m.oldEdge ∈ H.linkEdges) :
    ∃ p, edgeOf H'.tri (m.pillow p) (m.label p 0) (m.label p 1) ∈ H'.linkEdges := by
  obtain ⟨E, hhalf, -, -, hold⟩ := m.exists_edgeEquiv
  rw [oldEdge, edgeOf_eq ((m.outerMap 0).injective.ne (by decide))] at h
  obtain ⟨t', s', he, hl⟩ := (m.link_iff _ _).1 h
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s'.2
  obtain ⟨p, hp⟩ := hold t' a b hab (by
    rw [edgeOf_eq hab, oldEdge, edgeOf_eq ((m.outerMap 0).injective.ne (by decide)), ← he]
    exact congrArg (H.tri.edge t') (Subtype.ext hs.symm))
  refine ⟨p, ?_⟩
  rw [hhalf p, ← hp, edgeOf_eq hab]
  convert hl using 2
  exact Subtype.ext hs.symm

/-- A half of the common edge is in the link only if that edge is. -/
theorem oldEdge_mem_link {p : Fin 2}
    (h : edgeOf H'.tri (m.pillow p) (m.label p 0) (m.label p 1) ∈ H'.linkEdges) :
    m.oldEdge ∈ H.linkEdges := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  rw [edgeOf_eq_joinEdge ((m.label p).injective.ne h01),
    ← m.toZeroTwoMove.joinEdge_pillow_outer p 0 h01 (by decide) (by decide),
    ← edgeOf_eq_joinEdge ((m.toZeroTwoMove.cutMap p 0).injective.ne h01),
    edgeOf_eq ((m.toZeroTwoMove.cutMap p 0).injective.ne h01)] at h
  have := (m.link_iff _ _).2 ⟨_, _, rfl, h⟩
  rw [← edgeOf_eq ((m.toZeroTwoMove.cutMap p 0).injective.ne h01),
    edgeOf_eq_joinEdge ((m.toZeroTwoMove.cutMap p 0).injective.ne h01),
    m.toZeroTwoMove.joinEdge_cutSide p 0 h01 (by decide) (by decide)] at this
  rwa [oldEdge, edgeOf_eq_joinEdge ((m.outerMap 0).injective.ne h01)]

/-- Not both halves of the common edge are in the link. -/
theorem not_halfEdge_mem_link :
    ¬∀ p, edgeOf H'.tri (m.pillow p) (m.label p 0) (m.label p 1) ∈ H'.linkEdges := by
  intro hboth
  obtain ⟨E, hhalf, -, hkeep, -⟩ := m.exists_edgeEquiv
  have hs := m.oldEdge_mem_link (hboth 0)
  set v := cornerPoint H.quasiRegular (m.outerSide 0).1 (m.outerMap 0 0)
  set v' := cornerPoint H'.quasiRegular (m.keep (m.outerSide 0).1).1 (m.outerMap 0 0)
  have hv : v ∈ edgeEnds H.quasiRegular m.oldEdge := by
    rw [oldEdge, edgeEnds_edgeOf _ ((m.outerMap 0).injective.ne (by decide))]
    exact Sym2.mem_mk_left _ _
  obtain ⟨x, y, hxy, hS⟩ := Set.ncard_eq_two.1 (ncard_linkEdges_at H (m.outerSide 0).1
    (m.outerMap 0 0))
  obtain ⟨e₁, he₁, hne⟩ : ∃ e₁ ∈ ({x, y} : Set H.tri.Edge), e₁ ≠ m.oldEdge := by
    rcases eq_or_ne x m.oldEdge with rfl | h
    exacts [⟨y, Or.inr rfl, hxy.symm⟩, ⟨x, Or.inl rfl, h⟩]
  rw [← hS] at he₁
  obtain ⟨hl₁, hv₁⟩ := he₁
  set S' := {e ∈ H'.linkEdges | v' ∈ edgeEnds H'.quasiRegular e}
  have hcard : S'.ncard = 2 := ncard_linkEdges_at H' _ _
  have hhalf_mem : ∀ p, E (.inr (.inl p)) ∈ S' := fun p => by
    refine ⟨hhalf p ▸ hboth p, ?_⟩
    rw [← hhalf p, edgeEnds_edgeOf _ ((m.label p).injective.ne (by decide)), Sym2.mem_iff]
    left
    refine Eq.trans ?_ (corner_cutSide H'.quasiRegular.1 m.toZeroTwoMove p 0 (v := 0)
      (by decide)).symm
    exact (corner_keep_of_lune H.quasiRegular.1 H'.quasiRegular.1 m.toZeroTwoMove
      (m.cornerPoint_cutSide_zero p 0)).symm
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e₁
  have hmem : E (.inl ⟨_, hne⟩) ∈ S' := by
    refine ⟨(hkeep t a b hab hne) ▸ (m.edgeOf_keep_mem_link_iff hab hne).2 hl₁, ?_⟩
    rw [edgeEnds_edgeOf _ hab, Sym2.mem_iff] at hv₁
    rw [← hkeep t a b hab hne, edgeEnds_edgeOf _ hab, Sym2.mem_iff]
    exact hv₁.imp
      (corner_keep_of_lune H.quasiRegular.1 H'.quasiRegular.1 m.toZeroTwoMove)
      (corner_keep_of_lune H.quasiRegular.1 H'.quasiRegular.1 m.toZeroTwoMove)
  have h3 : ({E (.inl ⟨_, hne⟩), E (.inr (.inl 0)), E (.inr (.inl 1))} : Set H'.tri.Edge) ⊆ S' :=
    Set.insert_subset hmem (Set.insert_subset (hhalf_mem 0) (by simpa using hhalf_mem 1))
  have hle := Set.ncard_le_ncard h3 (Set.toFinite _)
  rw [Set.ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩] at hle
  omega

/-- The new edge of valence two is not in the link. -/
theorem middleEdge_notMem_link (p : Fin 2) :
    edgeOf H'.tri (m.pillow p) (m.label p 2) (m.label p 3) ∉ H'.linkEdges := by
  obtain ⟨E, -, hmid, -⟩ := m.exists_edgeEquiv
  rw [hmid p, ← hmid 0, edgeOf_eq ((m.label 0).injective.ne (by decide))]
  exact m.new_notMem

end LuneHMove

namespace BubbleHMove

variable (m : BubbleHMove H H')

/-- The edge that is rerouted. -/
def oldEdge : H.tri.Edge :=
  edgeOf H.tri m.outerSide.1 (m.outerMap 1) (m.outerMap 2)

/-- The rerouted edge is in the old link. -/
theorem oldEdge_mem_link : m.oldEdge ∈ H.linkEdges := by
  rw [oldEdge, edgeOf_eq (m.outerMap.injective.ne (by decide))]
  exact m.old_mem

/-- An old edge is in the new link if it is in the old one and is not rerouted. -/
theorem edgeOf_keep_mem_link_iff {t : H.tri.Tet} {a b : Fin 4} (hab : a ≠ b) :
    edgeOf H'.tri (m.keep t).1 a b ∈ H'.linkEdges ↔
      edgeOf H.tri t a b ∈ H.linkEdges ∧ edgeOf H.tri t a b ≠ m.oldEdge := by
  rw [edgeOf_eq hab, edgeOf_eq hab, oldEdge, edgeOf_eq (m.outerMap.injective.ne (by decide))]
  exact m.link_iff _ _

/-- Of the new edges those to the named ends `1` and `2` of the rerouted edge are in the link. -/
theorem newEdge_mem_link_iff (u : Fin 3) :
    edgeOf H'.tri (m.pillow 0) (m.label 0 3) (m.label 0 u.castSucc) ∈ H'.linkEdges ↔ u ≠ 0 := by
  have h : u.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last u).ne
  rw [edgeOf_eq ((m.label 0).injective.ne h.symm), m.rerouted u.castSucc h]
  exact not_congr Fin.castSucc_eq_zero_iff

end BubbleHMove

end SpineCalculus

end
