import Canon.LinkPoly.FoamEvaluation.LinkModel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# A surface through a point of a foam has one sheet

The link of an interior point of a foam is a subdivided circle, theta graph or complete graph on
four points.  A selection of its edges with none or two at every point is the link of a surface
through the point, and it is one circle: two different circles would have no common point and two
branch points each, and two of the branch points of one could only be reached from one of the
other by the same arc.

* `GlFoam.IsInteriorLink.selection_reachable`: any two points on selected edges are joined by
  selected edges.
-/

namespace GlFoam

open SimpleGraph

variable {V : Type} {G H : SimpleGraph V}

/-- At a point on selected edges that is not a branch point every edge is selected. -/
theorem selection_adj_of_notMem_branchPoints (hG : IsInteriorLink G) (hle : H ≤ G) {x y : V}
    (hx : (H.neighborSet x).ncard = 2) (hb : x ∉ branchPoints G) (hxy : G.Adj x y) : H.Adj x y := by
  have h2 : (G.neighborSet x).ncard = 2 := (hG.2.1 x).resolve_right hb
  have : H.neighborSet x = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (fun z hz => hle hz) (by omega)
      (Set.finite_of_ncard_pos (by omega))
  exact (Set.ext_iff.1 this y).2 hxy

/-- At a point on selected edges at most one edge is not selected. -/
theorem eq_of_adj_of_not_selected (hG : IsInteriorLink G) (hle : H ≤ G) {x y z : V}
    (hx : (H.neighborSet x).ncard = 2) (hy : G.Adj x y) (hy' : ¬ H.Adj x y) (hz : G.Adj x z)
    (hz' : ¬ H.Adj x z) : y = z := by
  have hfin : (G.neighborSet x).Finite :=
    Set.finite_of_ncard_pos (by rcases hG.2.1 x with h | h <;> omega)
  have hcard : (G.neighborSet x \ H.neighborSet x).ncard ≤ 1 := by
    have hsub : H.neighborSet x ⊆ G.neighborSet x := fun w hw => hle hw
    rw [Set.ncard_sdiff hsub (hfin.subset hsub), hx]
    rcases hG.2.1 x with h' | h' <;> simp [h']
  exact (Set.ncard_le_one (hfin.subset Set.sdiff_subset)).1 hcard y ⟨hy, hy'⟩ z ⟨hz, hz'⟩

/-- A point reachable by selected edges from a point on selected edges lies on two of them. -/
theorem selection_ncard_eq_two (hG : IsInteriorLink G) (hle : H ≤ G)
    (hsel : ∀ x, (H.neighborSet x).ncard = 0 ∨ (H.neighborSet x).ncard = 2) {a x : V}
    (ha : (H.neighborSet a).ncard = 2) (hax : H.Reachable a x) :
    (H.neighborSet x).ncard = 2 := by
  obtain ⟨p⟩ := hax
  induction p with
  | nil => exact ha
  | @cons u v w huv p ih =>
    refine ih ((hsel v).resolve_left fun h => ?_)
    have hfin : (H.neighborSet v).Finite :=
      (Set.finite_of_ncard_pos (s := G.neighborSet v)
        (by rcases hG.2.1 v with h | h <;> omega)).subset fun w hw => hle hw
    exact Set.eq_empty_iff_forall_notMem.1 ((Set.ncard_eq_zero hfin).1 h) u huv.symm

/-- A walk without inner branch points which starts on a selected circle ends on it. -/
theorem selection_reachable_end (hG : IsInteriorLink G) (hle : H ≤ G)
    (hsel : ∀ x, (H.neighborSet x).ncard = 0 ∨ (H.neighborSet x).ncard = 2) {a u R : V}
    (ha : (H.neighborSet a).ncard = 2) (hau : H.Reachable a u) (q : G.Walk u R) (hq : q.IsPath)
    (hB : ∀ x ∈ q.support, x ∈ branchPoints G → x = R) : H.Reachable a R := by
  induction q with
  | nil => exact hau
  | @cons u v R huv q ih =>
    rw [Walk.cons_isPath_iff] at hq
    have hu : u ∉ branchPoints G := fun hu =>
      hq.2 (hB u (by simp) hu ▸ q.end_mem_support)
    exact ih (hau.trans (selection_adj_of_notMem_branchPoints hG hle
      (selection_ncard_eq_two hG hle hsel ha hau) hu huv).reachable) hq.1
      fun x hx => hB x (by simp [hx])

/-- Two paths which leave the same arc in the same direction and have no inner branch points end
in the same branch point. -/
theorem branch_end_unique (hG : IsInteriorLink G) {u R : V} (p : G.Walk u R) {S : V}
    (q : G.Walk u S) {w : V} (hwu : G.Adj u w) (hp : p.IsPath) (hq : q.IsPath)
    (hwp : w ∉ p.support) (hwq : w ∉ q.support)
    (hBp : ∀ x ∈ p.support, x ∈ branchPoints G → x = R)
    (hBq : ∀ x ∈ q.support, x ∈ branchPoints G → x = S)
    (hR : R ∈ branchPoints G) (hS : S ∈ branchPoints G) : R = S := by
  induction p generalizing w with
  | nil => exact hBq _ q.start_mem_support hR
  | @cons u v R huv p ih =>
    rw [Walk.cons_isPath_iff] at hp
    have hu : u ∉ branchPoints G := fun hu => hp.2 (hBp u (by simp) hu ▸ p.end_mem_support)
    cases q with
    | nil => exact absurd hS hu
    | @cons _ v' _ huv' q =>
      rw [Walk.cons_isPath_iff] at hq
      have hv : v = v' := by
        by_contra hne
        have h2 : (G.neighborSet u).ncard = 2 := (hG.2.1 u).resolve_right hu
        have hfin : (G.neighborSet u).Finite := Set.finite_of_ncard_pos (by omega)
        have hvw : v ≠ w := fun h => hwp (by simp [← h])
        have hv'w : v' ≠ w := fun h => hwq (by simp [← h])
        have hle3 := Set.ncard_le_ncard (s := {w, v, v'}) (t := G.neighborSet u)
          (by rintro x (rfl | rfl | rfl) <;> assumption) hfin
        rw [Set.ncard_eq_three.2 ⟨w, v, v', hvw.symm, hv'w.symm, hne, rfl⟩] at hle3
        omega
      subst hv
      exact ih q huv.symm hp.1 hq.1 hp.2 hq.2 (fun x hx => hBp x (by simp [hx]))
        (fun x hx => hBq x (by simp [hx])) hR

/-- A selected circle is the whole link or passes two branch points. -/
theorem selection_two_branchPoints (hG : IsInteriorLink G) (hle : H ≤ G)
    (hsel : ∀ x, (H.neighborSet x).ncard = 0 ∨ (H.neighborSet x).ncard = 2) {a b : V}
    (ha : (H.neighborSet a).ncard = 2) (hb : ¬ H.Reachable a b) :
    ∃ P Q, P ≠ Q ∧ P ∈ branchPoints G ∧ Q ∈ branchPoints G ∧
      H.Reachable a P ∧ H.Reachable a Q := by
  -- following non-branch points only stays on the circle
  have step : ∀ {x y}, H.Reachable a x → x ∉ branchPoints G → G.Adj x y → H.Reachable a y :=
    fun hax hx hxy => hax.trans (selection_adj_of_notMem_branchPoints hG hle
      (selection_ncard_eq_two hG hle hsel ha hax) hx hxy).reachable
  obtain ⟨P, hP, haP⟩ : ∃ P, P ∈ branchPoints G ∧ H.Reachable a P := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    obtain ⟨p⟩ := hG.1.preconnected a b
    have : ∀ {u v}, G.Walk u v → H.Reachable a u → H.Reachable a v := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons x y z hxy p ih => exact ih (step hu (fun h => hno x h hu) hxy)
    exact hb (this p (Reachable.refl a))
  by_contra hone
  have only : ∀ x, H.Reachable a x → x ∈ branchPoints G → x = P := fun x hax hx =>
    by_contra fun hne => hone ⟨x, P, hne, hx, hP, hax, haP⟩
  have hP2 := selection_ncard_eq_two hG hle hsel ha haP
  obtain ⟨z, hz, hz'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (H.neighborSet P).ncard < (G.neighborSet P).ncard by
      rw [hP2, show (G.neighborSet P).ncard = 3 from hP]; omega)
    (Set.finite_of_ncard_pos (by omega))
  have haz : ¬ H.Reachable a z := fun haz => hz'
    (selection_adj_of_notMem_branchPoints hG hle (selection_ncard_eq_two hG hle hsel ha haz)
      (fun h => G.ne_of_adj hz (only z haz h).symm) hz.symm).symm
  have hbr := hG.2.2.1 s(P, z) hz
  rw [isBridge_iff, not_not] at hbr
  obtain ⟨p⟩ := hbr
  have : ∀ {u v}, (G.deleteEdges {s(P, z)}).Walk u v → H.Reachable a u → H.Reachable a v := by
    intro u v p hu
    induction p with
    | nil => exact hu
    | @cons x y w hxy p ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy
      by_cases hx : x ∈ branchPoints G
      · refine ih ?_
        obtain rfl := only x hu hx
        by_cases hH : H.Adj x y
        · exact hu.trans hH.reachable
        · exact absurd (by rw [eq_of_adj_of_not_selected hG hle hP2 hxy.1 hH hz hz']) hxy.2
      · exact ih (step hu hx hxy.1)
  exact haz (this p haP)

/-- **The link lemma.**  In the link of an interior point, if every point has none or two
selected edges, then any two points on selected edges are joined by selected edges. -/
theorem IsInteriorLink.selection_reachable (hG : IsInteriorLink G) (hle : H ≤ G)
    (hsel : ∀ x, (H.neighborSet x).ncard = 0 ∨ (H.neighborSet x).ncard = 2) {a b : V}
    (ha : (H.neighborSet a).ncard ≠ 0) (hb : (H.neighborSet b).ncard ≠ 0) : H.Reachable a b := by
  have ha2 := (hsel a).resolve_left ha
  have hb2 := (hsel b).resolve_left hb
  by_contra hab
  obtain ⟨P, -, -, hP, -, haP, -⟩ := selection_two_branchPoints hG hle hsel ha2 hab
  obtain ⟨R, S, hRS, hR, hS, hbR, hbS⟩ :=
    selection_two_branchPoints hG hle hsel hb2 fun h => hab h.symm
  have hnot : ∀ T, H.Reachable b T → ¬ H.Reachable a T := fun T hbT haT => hab (haT.trans hbT.symm)
  -- the path to a branch point of the other circle starts along the edge that is not selected
  have start : ∀ T, T ∈ branchPoints G → H.Reachable b T → ∃ (v : V) (q : G.Walk v T),
      G.Adj P v ∧ ¬ H.Adj P v ∧ q.IsPath ∧ P ∉ q.support ∧
        ∀ x ∈ q.support, x ∈ branchPoints G → x = T := by
    intro T hT hbT
    have hPT : P ≠ T := fun h => hnot T hbT (h ▸ haP)
    classical
    obtain ⟨p, hp⟩ := hG.2.2.2.2 P hP T hT hPT
    have hp' : ∀ x ∈ p.bypass.support, x ∈ branchPoints G → x = P ∨ x = T :=
      fun x hx => hp x (p.support_bypass_subset_support hx)
    have hpath := p.bypass_isPath
    revert hp' hpath
    generalize p.bypass = q
    intro hp' hpath
    cases q with
    | nil => exact absurd rfl hPT
    | @cons _ v _ hPv q =>
      rw [Walk.cons_isPath_iff] at hpath
      have hB : ∀ x ∈ q.support, x ∈ branchPoints G → x = T := fun x hx hxB =>
        (hp' x (by simp [hx]) hxB).resolve_left fun h => hpath.2 (h ▸ hx)
      refine ⟨v, q, hPv, fun hH => ?_, hpath.1, hpath.2, hB⟩
      exact hnot T hbT (selection_reachable_end hG hle hsel ha2 (haP.trans hH.reachable) q
        hpath.1 hB)
  obtain ⟨v, q, hv, hv', hq, hPq, hBq⟩ := start R hR hbR
  obtain ⟨v', q', hw, hw', hq', hPq', hBq'⟩ := start S hS hbS
  obtain rfl : v = v' :=
    eq_of_adj_of_not_selected hG hle (selection_ncard_eq_two hG hle hsel ha2 haP) hv hv' hw hw'
  exact hRS (branch_end_unique hG q q' hv.symm hq hq' hPq hPq' hBq hBq' hR hS)

end GlFoam
