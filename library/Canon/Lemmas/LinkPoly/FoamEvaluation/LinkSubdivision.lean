/-
The links of the points of a foam are subdivided graphs.
-/
import Canon.LinkPoly.FoamEvaluation.LinkModel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Links of the points of a foam as subdivisions

* `GlFoam.isInteriorLink_iff_isSubdivisionOf`: the graphs `GlFoam.IsInteriorLink` are the
  subdivisions of a circle, of a theta graph and of a complete graph on four points, the graphs
  whose cones are the three local models of a foam.
* `GlFoam.isBoundaryLink_iff_isSubdivisionOf`: the graphs `GlFoam.IsBoundaryLink` are the
  subdivisions of an interval and of a tripod.
-/

open SimpleGraph Set

namespace GlFoam

variable {V : Type} {G : SimpleGraph V} {u v : V}

/-- A walk stays in a subgraph with its start and all edges at the points that it leaves. -/
theorem toSubgraph_le_of_neighborSet_subset {H : G.Subgraph} {A : Set V}
    (hH : ∀ x ∈ H.verts, x ∉ A → G.neighborSet x ⊆ H.neighborSet x) (p : G.Walk u v)
    (hp : ∀ x ∈ p.support.dropLast, x ∉ A) (hu : u ∈ H.verts) : p.toSubgraph ≤ H := by
  induction p with
  | nil => simpa using hu
  | @cons u w v h p ih =>
    have h0 : (Walk.cons h p).support.dropLast = u :: p.support.dropLast := by
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]
    rw [h0] at hp
    have h1 : H.Adj u w := hH u hu (hp u (by simp)) h
    exact sup_le (subgraphOfAdj_le_of_adj _ h1) (ih (fun x hx => hp x (by simp [hx])) h1.snd_mem)

/-- A path between two branch points with no further branch point. -/
structure IsBranchPath (p : G.Walk u v) : Prop where
  isPath : p.IsPath
  ne : u ≠ v
  mem_iff : ∀ x ∈ p.support, x ∈ branchPoints G ↔ x = u ∨ x = v

namespace IsBranchPath

variable {p : G.Walk u v} (hp : IsBranchPath p)
include hp

theorem reverse : IsBranchPath p.reverse :=
  ⟨hp.isPath.reverse, hp.ne.symm, fun x hx => (hp.mem_iff x (by simpa using hx)).trans or_comm⟩

/-- The edges at an inner point lie on the path. -/
theorem neighborSet_subset (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3)
    {x : V} (hx : x ∈ p.toSubgraph.verts) (hB : x ∉ branchPoints G) :
    G.neighborSet x ⊆ p.toSubgraph.neighborSet x := by
  rw [Walk.mem_verts_toSubgraph] at hx
  have hx' := (hp.mem_iff x hx).not.1 hB
  push Not at hx'
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  have h1 := hp.isPath.ncard_neighborSet_toSubgraph_internal_eq_two (i := i)
    (fun h => hx'.1 (by simp [h])) (lt_of_le_of_ne hi fun h => hx'.2 (by simp [h]))
  have h2 := (hG (p.getVert i)).resolve_right hB
  exact (eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _) (by omega)
    (finite_of_ncard_ne_zero (by omega))).ge

/-- Branch paths with a common inner point are equal. -/
theorem toSubgraph_le (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3)
    {u' v' : V} {q : G.Walk u' v'} (hq : IsBranchPath q) {x : V} (hx : x ∈ p.support)
    (hx' : x ∈ q.support) (hB : x ∉ branchPoints G) : p.toSubgraph ≤ q.toSubgraph := by
  classical
  have hxu := (hp.mem_iff x hx).not.1 hB
  push Not at hxu
  have key {y : V} (r : G.Walk x y) (hr : ∀ z ∈ r.support.dropLast, z ∈ p.support ∧ z ≠ u ∧ z ≠ v) :
      r.toSubgraph ≤ q.toSubgraph :=
    toSubgraph_le_of_neighborSet_subset (fun _ => hq.neighborSet_subset hG) r (fun z hz hzB => by
      obtain ⟨h1, h2, h3⟩ := hr z hz
      exact ((hp.mem_iff z h1).1 hzB).elim h2 h3) (by simpa using hx')
  rw [← p.take_spec hx, Walk.toSubgraph_append, ← Walk.toSubgraph_reverse]
  have h0 := hp.isPath.support_nodup
  rw [← p.take_spec hx, Walk.support_append] at h0
  refine sup_le (key _ fun z hz => ?_) (key _ fun z hz => ?_)
  · rw [Walk.support_reverse, List.dropLast_reverse, List.mem_reverse] at hz
    have h1 := (hp.isPath.takeUntil hx).support_nodup
    rw [← Walk.cons_tail_support] at h1
    have h2 := Walk.endpoint_notMem_support_takeUntil hp.isPath hx hxu.2.symm
    exact ⟨p.support_takeUntil_subset_support hx (List.mem_of_mem_tail hz),
      fun h => (List.nodup_cons.1 h1).1 (h ▸ hz),
      ne_of_mem_of_not_mem (List.mem_of_mem_tail hz) h2⟩
  · have h1 := (hp.isPath.dropUntil hx).support_nodup
    rw [← Walk.dropLast_support_concat] at h1
    refine ⟨p.support_dropUntil_subset_support hx (List.mem_of_mem_dropLast hz), ?_, ?_⟩
    · rintro rfl
      have h2 := List.mem_of_mem_dropLast hz
      rw [← Walk.cons_tail_support, List.mem_cons] at h2
      exact h2.elim hxu.1.symm fun h2 =>
        (List.disjoint_of_nodup_append h0) (Walk.start_mem_support _) h2
    · rintro rfl
      exact (List.disjoint_of_nodup_append h1) hz (by simp)

/-- Branch paths with a common edge are equal. -/
theorem toSubgraph_le_of_adj
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3) {u' v' : V}
    {q : G.Walk u' v'} (hq : IsBranchPath q) {x y : V} (h : p.toSubgraph.Adj x y)
    (h' : q.toSubgraph.Adj x y) : p.toSubgraph ≤ q.toSubgraph := by
  have hx := p.mem_verts_toSubgraph.1 h.fst_mem
  have hy := p.mem_verts_toSubgraph.1 h.snd_mem
  by_cases hxB : x ∈ branchPoints G
  swap
  · exact hp.toSubgraph_le hG hq hx (q.mem_verts_toSubgraph.1 h'.fst_mem) hxB
  by_cases hyB : y ∈ branchPoints G
  swap
  · exact hp.toSubgraph_le hG hq hy (q.mem_verts_toSubgraph.1 h'.snd_mem) hyB
  -- the path is the edge
  have key : p.toSubgraph.Adj u v ∧ q.toSubgraph.Adj u v := by
    rcases (hp.mem_iff x hx).1 hxB with rfl | rfl <;> rcases (hp.mem_iff y hy).1 hyB with rfl | rfl
    · exact (h.ne rfl).elim
    · exact ⟨h, h'⟩
    · exact ⟨h.symm, h'.symm⟩
    · exact (h.ne rfl).elim
  have hsnd := hp.isPath.snd_of_toSubgraph_adj key.1
  have hpath := hp.isPath
  cases p with
  | nil => exact (key.1.ne rfl).elim
  | cons e r =>
    rw [Walk.snd_cons] at hsnd
    subst hsnd
    have hr : r = .nil := (Walk.isPath_iff_nil.1 hpath.of_cons).eq_nil
    subst hr
    exact sup_le (subgraphOfAdj_le_of_adj _ key.2) (by simpa using key.2.snd_mem)

end IsBranchPath

/-- A path between branch points through no further branch point. -/
theorem isBranchPath_bypass [DecidableEq V] {p : G.Walk u v} (hu : u ∈ branchPoints G)
    (hv : v ∈ branchPoints G) (huv : u ≠ v)
    (hp : ∀ x ∈ p.support, x ∈ branchPoints G → x = u ∨ x = v) : IsBranchPath p.bypass where
  isPath := p.bypass_isPath
  ne := huv
  mem_iff x hx := ⟨hp x (p.support_bypass_subset_support hx), by rintro (rfl | rfl) <;> assumption⟩

/-- The points `f w` and the paths `p e` make the graph `G` a subdivision of the graph with possibly
multiple edges in which the edge `e` joins `s e` and `t e`. -/
structure IsSubdivisionBy {W E : Type} {s t : E → W} (f : W → V)
    (p : ∀ e, G.Walk (f (s e)) (f (t e))) : Prop where
  injective : f.Injective
  isPath e : (p e).IsPath
  eq_or_eq e w : f w ∈ (p e).support → w = s e ∨ w = t e
  existsUnique_support : ∀ x ∉ range f, ∃! e, x ∈ (p e).support
  existsUnique_edges : ∀ a ∈ G.edgeSet, ∃! e, a ∈ (p e).edges

/-- The graph `G` is a subdivision of the graph with possibly multiple edges in which the edge `e`
joins `s e` and `t e`: every edge has become a path with new inner points. -/
def IsSubdivisionOf {W E : Type} (G : SimpleGraph V) (s t : E → W) : Prop :=
  ∃ (f : W → V) (p : ∀ e, G.Walk (f (s e)) (f (t e))), IsSubdivisionBy f p

/-- Branch paths that meet every branch point three times make the graph a subdivision. -/
theorem isSubdivisionOf_of_isBranchPath {W E : Type} [Nonempty E] {s t : E → W}
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3) (hc : G.Connected)
    {f : W → V} (hf : f.Injective) (hfB : range f = branchPoints G)
    {p : ∀ e, G.Walk (f (s e)) (f (t e))} (hp : ∀ e, IsBranchPath (p e))
    (hne : ∀ e e', (p e).toSubgraph = (p e').toSubgraph → e = e')
    (hE : ∀ w, 3 ≤ {e | w = s e ∨ w = t e}.ncard) : IsSubdivisionOf G s t := by
  have hs (e : E) (w : W) (hw : f w ∈ (p e).support) : w = s e ∨ w = t e :=
    (((hp e).mem_iff _ hw).1 (hfB ▸ mem_range_self w)).imp (hf ·) (hf ·)
  have hadj {e e' : E} {x y : V} (h : (p e).toSubgraph.Adj x y) (h' : (p e').toSubgraph.Adj x y) :
      e = e' :=
    hne e e' (((hp e).toSubgraph_le_of_adj hG (hp e') h h').antisymm
      ((hp e').toSubgraph_le_of_adj hG (hp e) h' h))
  let H := ⨆ e, (p e).toSubgraph
  have hH (e : E) : (p e).toSubgraph ≤ H := le_iSup (fun e => (p e).toSubgraph) e
  -- all edges at the points of the paths lie on the paths
  have hsat (x : V) (hx : x ∈ H.verts) : G.neighborSet x ⊆ H.neighborSet x := by
    by_cases hB : x ∈ branchPoints G
    swap
    · obtain ⟨e, he⟩ := by simpa [H] using hx
      exact ((hp e).neighborSet_subset hG ((p e).mem_verts_toSubgraph.2 he) hB).trans
        fun _ h => (hH e).2 h
    obtain ⟨w, rfl⟩ := hfB ▸ hB
    have h1 (e : {e // w = s e ∨ w = t e}) : ∃ z, (p e).toSubgraph.Adj (f w) z := by
      have hnil := Walk.not_nil_of_ne (p := p e) (hp e).ne
      obtain ⟨e, rfl | rfl⟩ := e
      · exact ⟨_, (p e).toSubgraph_adj_snd hnil⟩
      · exact ⟨_, ((p e).toSubgraph_adj_penultimate hnil).symm⟩
    choose z hz using h1
    have hz' : z.Injective := fun e e' h => Subtype.ext (hadj (hz e) (h ▸ hz e'))
    have h2 : range z = G.neighborSet (f w) := by
      refine eq_of_subset_of_ncard_le (range_subset_iff.2 fun e => (hz e).adj_sub) ?_
        (finite_of_ncard_ne_zero (by rw [show (G.neighborSet (f w)).ncard = 3 from hB]; simp))
      rw [show (G.neighborSet (f w)).ncard = 3 from hB, ← Set.image_univ,
        Set.ncard_image_of_injective _ hz', Set.ncard_univ]
      exact hE w
    rw [← h2]
    exact range_subset_iff.2 fun e => (hH e).2 (hz e)
  have hverts (x : V) : x ∈ H.verts := by
    have e : E := Classical.arbitrary E
    obtain ⟨r⟩ := hc.preconnected (f (s e)) x
    exact (toSubgraph_le_of_neighborSet_subset (A := ∅) (fun x hx _ => hsat x hx) r (by simp)
      ((hH e).1 (p e).start_mem_verts_toSubgraph)).1 r.end_mem_verts_toSubgraph
  refine ⟨f, p, hf, fun e => (hp e).isPath, hs, fun x hx => ?_, fun a ha => ?_⟩
  · obtain ⟨e, he⟩ := by simpa [H] using hverts x
    rw [hfB] at hx
    exact ⟨e, he, fun e' he' => hne _ _ (((hp e').toSubgraph_le hG (hp e) he' he hx).antisymm
      ((hp e).toSubgraph_le hG (hp e') he he' hx))⟩
  · induction a with | h x y
    have h1 : H.Adj x y := hsat x (hverts x) ha
    obtain ⟨e, he⟩ := by simpa [H] using h1
    exact ⟨e, (Walk.adj_toSubgraph_iff_mem_edges).1 he, fun e' he' =>
      hadj (Walk.adj_toSubgraph_iff_mem_edges.2 he') he⟩

/-- Every edge at a branch point lies on a path to another branch point. -/
theorem exists_isBranchPath
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {x : V} (hu : u ∈ branchPoints G) (hx : G.Adj u x) :
    ∃ (v : V) (p : G.Walk u v), IsBranchPath p ∧ p.toSubgraph.Adj u x := by
  classical
  have hpath {y : V} (hy : G.Adj u y) : ∃ q : G.Walk u y, q.IsPath ∧ s(u, y) ∉ q.edges := by
    have h := hb s(u, y) hy
    rw [isBridge_iff_forall_walk_mem_edges] at h
    push Not at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q.bypass, q.bypass_isPath, fun h => hq (q.edges_bypass_subset_edges h)⟩
  obtain ⟨q, hq, hqe⟩ := hpath hx
  -- the first branch point after `x`
  obtain ⟨v, hvB, hv, hfirst⟩ := q.reverse.exists_mem_support_forall_mem_support_imp_eq
    (q.support.toFinset.filter (· ∈ branchPoints G)) ⟨u, by simpa using hu⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hvB hfirst
  set r := q.reverse.takeUntil v hv with hr
  have hrq (y : V) (hy : y ∈ r.support) : y ∈ q.support := by
    simpa using q.reverse.support_takeUntil_subset_support hv hy
  have hrp : r.IsPath := hq.reverse.takeUntil hv
  have hB (y : V) (hy : y ∈ r.support) (hyB : y ∈ branchPoints G) : y = v :=
    hfirst y ⟨hrq y hy, hyB⟩ hy
  have hre : s(u, x) ∉ r.edges := fun h => hqe (by
    simpa using q.reverse.edges_takeUntil_subset_edges hv h)
  by_cases huv : v = u
  swap
  · refine ⟨v, .cons hx r, ⟨(Walk.cons_isPath_iff hx r).2 ⟨hrp, fun h => huv (hB u h hu).symm⟩,
      Ne.symm huv, fun y hy => ?_⟩, by simp⟩
    rw [Walk.support_cons, List.mem_cons] at hy
    refine ⟨fun hyB => hy.imp_right (hB y · hyB), ?_⟩
    rintro (rfl | rfl)
    exacts [hu, hvB.2]
  -- a loop: its third edge would be a bridge
  exfalso
  subst huv
  have hc : (Walk.cons hx r).IsCycle := (Walk.cons_isCycle_iff r hx).2 ⟨hrp, hre⟩
  let H := (Walk.cons hx r).toSubgraph
  have h2 {y : V} (hy : y ∈ H.verts) : (H.neighborSet y).ncard = 2 :=
    hc.ncard_neighborSet_toSubgraph_eq_two (Walk.mem_verts_toSubgraph _ |>.1 hy)
  have hv0 : v ∈ H.verts := Walk.start_mem_verts_toSubgraph _
  have h3 : (G.neighborSet v).ncard = 3 := hu
  have hH (y : V) (hy : y ∈ H.verts) (hyv : y ∉ ({v} : Set V)) :
      G.neighborSet y ⊆ H.neighborSet y := by
    have hyr : y ∈ r.support := (List.mem_cons.1 (Walk.mem_verts_toSubgraph _ |>.1 hy)).resolve_left
      (mt mem_singleton_iff.2 hyv)
    have h4 := (hG y).resolve_right fun h => hyv (hB y hyr h)
    exact (eq_of_subset_of_ncard_le (H.neighborSet_subset y) (by rw [h2 hy, h4])
      (finite_of_ncard_ne_zero (by omega))).ge
  have hfin : (H.neighborSet v).Finite := Walk.finite_neighborSet_toSubgraph _
  obtain ⟨y, hy, hyH⟩ := exists_mem_notMem_of_ncard_lt_ncard (s := H.neighborSet v)
    (t := G.neighborSet v) (by rw [h2 hv0, h3]; decide) hfin
  have h5 : insert y (H.neighborSet v) = G.neighborSet v :=
    eq_of_subset_of_ncard_le (insert_subset hy (H.neighborSet_subset v))
      (by rw [ncard_insert_of_notMem hyH hfin, h2 hv0, h3]) (finite_of_ncard_ne_zero (by omega))
  obtain ⟨q', hq', hqe'⟩ := hpath hy
  cases q' with
  | nil => exact G.loopless.irrefl _ hy
  | @cons _ z _ h' r' =>
    have hz : z ∈ insert y (H.neighborSet v) := h5 ▸ h'
    rcases hz with rfl | hz
    · exact hqe' (by simp)
    have h6 := (toSubgraph_le_of_neighborSet_subset hH r' (fun t ht => ?_) hz.snd_mem).1
      r'.end_mem_verts_toSubgraph
    · have h7 : H.Adj y v := hH y h6 (fun h => hy.ne (mem_singleton_iff.1 h).symm) hy.symm
      exact hyH h7.symm
    · rintro rfl
      exact ((Walk.cons_isPath_iff h' r').1 hq').2 (List.mem_of_mem_dropLast ht)

/-- A link without branch points is a subdivided circle. -/
theorem isSubdivisionOf_circle (hc : G.Connected) (hG : ∀ w, (G.neighborSet w).ncard = 2)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    IsSubdivisionOf G (fun _ : Fin 2 => (0 : Fin 2)) fun _ => 1 := by
  classical
  obtain ⟨a⟩ := hc.nonempty
  obtain ⟨b, hab : G.Adj a b⟩ : (G.neighborSet a).Nonempty := by
    rw [← Set.ncard_pos (finite_of_ncard_ne_zero (by rw [hG]; decide)), hG]
    decide
  have h := hb s(a, b) hab
  rw [isBridge_iff_forall_walk_mem_edges] at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  replace hq : s(a, b) ∉ q.bypass.edges := fun h => hq (q.edges_bypass_subset_edges h)
  have hc' := (Walk.cons_isCycle_iff _ hab.symm).2
    ⟨q.bypass_isPath, Sym2.eq_swap (a := a) ▸ hq⟩
  let H := (Walk.cons hab.symm q.bypass).toSubgraph
  have hsat (x : V) (hx : x ∈ H.verts) : G.neighborSet x ⊆ H.neighborSet x :=
    (eq_of_subset_of_ncard_le (H.neighborSet_subset x) (by
      rw [hG, hc'.ncard_neighborSet_toSubgraph_eq_two ((Walk.mem_verts_toSubgraph _).1 hx)])
      (finite_of_ncard_ne_zero (by rw [hG]; decide))).ge
  have hverts (x : V) : x ∈ H.verts := by
    obtain ⟨r⟩ := hc.preconnected b x
    exact (toSubgraph_le_of_neighborSet_subset (A := ∅) (fun x hx _ => hsat x hx) r (by simp)
      (Walk.start_mem_verts_toSubgraph _)).1 r.end_mem_verts_toSubgraph
  refine ⟨![a, b], ![.cons hab .nil, q.bypass], ?_, ?_, ?_, fun x hx => ⟨1, ?_, ?_⟩, fun e he => ?_⟩
  · intro i j h
    have := hab.ne
    fin_cases i <;> fin_cases j <;> simp_all [hab.ne.symm]
  · exact Fin.forall_fin_two.2 ⟨.of_adj hab, q.bypass_isPath⟩
  · exact fun _ w _ => (Fin.forall_fin_two (p := fun w => w = 0 ∨ w = 1)).2 (by simp) w
  · have h1 := (Walk.mem_verts_toSubgraph _).1 (hverts x)
    rw [Walk.support_cons, List.mem_cons] at h1
    exact h1.resolve_left fun h => hx ⟨1, h.symm⟩
  · refine Fin.forall_fin_two.2 ⟨fun h => (hx ?_).elim, fun _ => rfl⟩
    replace h : x ∈ (Walk.cons hab .nil).support := h
    obtain rfl | rfl : x = a ∨ x = b := by simpa using h
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · induction e with | h x y
    have h1 : s(x, y) = s(b, a) ∨ s(x, y) ∈ q.bypass.edges := by
      simpa using (Walk.adj_toSubgraph_iff_mem_edges (p := .cons hab.symm q.bypass)).1
        (hsat x (hverts x) he)
    have h0 : s(x, y) ∈ (Walk.cons hab .nil).edges ↔ s(x, y) = s(a, b) := by simp
    rw [Sym2.eq_swap (a := b)] at h1
    obtain h1 | h1 := h1
    · exact ⟨0, h0.2 h1, Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => (hq (h1 ▸ h)).elim⟩⟩
    · exact ⟨1, h1, Fin.forall_fin_two.2 ⟨fun h => (hq (h0.1 h ▸ h1)).elim, fun _ => rfl⟩⟩

/-- A link with two branch points is a subdivided theta graph. -/
theorem isSubdivisionOf_theta (hc : G.Connected)
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (h2 : (branchPoints G).ncard = 2) :
    IsSubdivisionOf G (fun _ : Fin 3 => (0 : Fin 2)) fun _ => 1 := by
  obtain ⟨u, w, huw, hB⟩ := ncard_eq_two.1 h2
  have hu : u ∈ branchPoints G := by simp [hB]
  have h3 : Nat.card (G.neighborSet u) = 3 := hu
  have := Nat.finite_of_card_ne_zero (by rw [h3]; decide : Nat.card (G.neighborSet u) ≠ 0)
  let x := (Finite.equivFinOfCardEq h3).symm
  choose v p hp hx using fun i => exists_isBranchPath hG hb hu (x i).2
  have hv (i : Fin 3) : v i = w := by
    have h := ((hp i).mem_iff (v i) (p i).end_mem_support).2 (.inr rfl)
    rw [hB] at h
    exact h.resolve_left (hp i).ne.symm
  obtain rfl : v = fun _ => w := funext hv
  refine isSubdivisionOf_of_isBranchPath (f := ![u, w]) (p := p) hG hc ?_ ?_ hp
    (fun i j h => x.injective (Subtype.ext ?_)) fun _ => ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [huw.symm]
  · rw [hB, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty]
    rfl
  · rw [← (hp i).isPath.snd_of_toSubgraph_adj (hx i)]
    exact (hp i).isPath.snd_of_toSubgraph_adj (h ▸ hx j)
  · rw [show {e : Fin 3 | _} = univ from eq_univ_of_forall fun _ => ?_, ncard_univ]
    · simp
    · exact (Fin.forall_fin_two (p := fun w => w = 0 ∨ w = 1)).2 (by simp) _

/-- A link with four branch points is a subdivided complete graph. -/
theorem isSubdivisionOf_completeGraph (hc : G.Connected)
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3)
    (h4 : (branchPoints G).ncard = 4)
    (h : ∀ u ∈ branchPoints G, ∀ w ∈ branchPoints G, u ≠ w →
      ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ branchPoints G → x = u ∨ x = w) :
    IsSubdivisionOf G (fun e : {e : Fin 4 × Fin 4 // e.1 < e.2} => e.1.1) fun e => e.1.2 := by
  classical
  have h4' : Nat.card (branchPoints G) = 4 := h4
  have := Nat.finite_of_card_ne_zero (by rw [h4']; decide : Nat.card (branchPoints G) ≠ 0)
  let x := (Finite.equivFinOfCardEq h4').symm
  have hx : (fun i => (x i : V)).Injective := Subtype.val_injective.comp x.injective
  have hp (e : {e : Fin 4 × Fin 4 // e.1 < e.2}) :
      ∃ p : G.Walk (x e.1.1) (x e.1.2), IsBranchPath p := by
    obtain ⟨p, hp⟩ := h _ (x e.1.1).2 _ (x e.1.2).2 (hx.ne e.2.ne)
    exact ⟨_, isBranchPath_bypass (x _).2 (x _).2 (hx.ne e.2.ne) hp⟩
  choose p hp using hp
  have : Nonempty {e : Fin 4 × Fin 4 // e.1 < e.2} := ⟨⟨(0, 1), by decide⟩⟩
  refine isSubdivisionOf_of_isBranchPath (p := p) hG hc hx ?_ hp (fun e e' h => ?_) ?_
  · exact (range_comp _ x).trans (by simp)
  · have hmem (i : Fin 4) (hi : (x i : V) ∈ (p e).support) : i = e'.1.1 ∨ i = e'.1.2 := by
      rw [← Walk.mem_verts_toSubgraph, h, Walk.mem_verts_toSubgraph] at hi
      exact (((hp e').mem_iff _ hi).1 (x i).2).imp (hx ·) (hx ·)
    have h1 := hmem _ (p e).start_mem_support
    have h2 := hmem _ (p e).end_mem_support
    have h3 := e.2
    have h4 := e'.2
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · intro w
    rw [Set.ncard_eq_toFinset_card']
    revert w
    decide

namespace IsSubdivisionBy

variable {W E : Type} {s t : E → W} {f : W → V} {p : ∀ e, G.Walk (f (s e)) (f (t e))}
  (h : IsSubdivisionBy f p)
include h

/-- Two edges meet at a new point. -/
theorem ncard_neighborSet_of_notMem {x : V} (hx : x ∉ range f) :
    (G.neighborSet x).ncard = 2 := by
  obtain ⟨e, he, heu⟩ := h.existsUnique_support x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 he
  rw [← (h.isPath e).ncard_neighborSet_toSubgraph_internal_eq_two (i := i)
    (fun h => hx ⟨s e, by simp [h]⟩) (lt_of_le_of_ne hi fun h => hx ⟨t e, by simp [h]⟩)]
  refine congrArg _ (Subset.antisymm (fun y hy => ?_) (Subgraph.neighborSet_subset _ _))
  obtain ⟨e', he', -⟩ := h.existsUnique_edges s(_, y) hy
  obtain rfl := heu e' (Walk.fst_mem_support_of_mem_edges _ he')
  exact Walk.adj_toSubgraph_iff_mem_edges.2 he'

/-- As many edges meet at an old point as before the subdivision. -/
theorem ncard_neighborSet (hst : ∀ e, s e ≠ t e) (w : W) :
    (G.neighborSet (f w)).ncard = {e | w = s e ∨ w = t e}.ncard := by
  have hend {u v : V} {q : G.Walk u v} (hq : q.IsPath) (huv : u ≠ v) :
      ∃ z, q.toSubgraph.neighborSet u = {z} :=
    ⟨q.snd, Set.ext fun z => ⟨fun h => (hq.snd_of_toSubgraph_adj h).symm, fun h =>
      mem_singleton_iff.1 h ▸ q.toSubgraph_adj_snd (Walk.not_nil_of_ne huv)⟩⟩
  have h1 (e : {e // w = s e ∨ w = t e}) :
      ∃ z, (p e).toSubgraph.neighborSet (f w) = {z} := by
    obtain ⟨e, rfl | rfl⟩ := e
    · exact hend (h.isPath e) (h.injective.ne (hst e))
    · simpa using hend (h.isPath e).reverse (h.injective.ne (hst e).symm)
  choose z hz using h1
  have hz' (e : {e // w = s e ∨ w = t e}) : s(f w, z e) ∈ (p e).edges :=
    Walk.adj_toSubgraph_iff_mem_edges.1 ((Subgraph.mem_neighborSet _ _ _).1 (hz e ▸ rfl))
  have hinj : z.Injective := fun e e' hee' =>
    Subtype.ext ((h.existsUnique_edges _ ((p e).edges_subset_edgeSet (hz' e))).unique (hz' e)
      (hee' ▸ hz' e'))
  have h2 : range z = G.neighborSet (f w) := by
    refine Subset.antisymm (range_subset_iff.2 fun e => (p e).edges_subset_edgeSet (hz' e))
      fun y hy => ?_
    obtain ⟨e, he, -⟩ := h.existsUnique_edges s(_, y) hy
    have he' := h.eq_or_eq e w (Walk.fst_mem_support_of_mem_edges _ he)
    refine ⟨⟨e, he'⟩, Eq.symm (mem_singleton_iff.1 (hz ⟨e, he'⟩ ▸ ?_))⟩
    exact Walk.adj_toSubgraph_iff_mem_edges.2 he
  rw [← h2, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  rfl

/-- No edge disconnects the subdivision if the ends of every edge before it are joined by one or two
other edges. -/
theorem not_isBridge (hB : ∀ e, ∃ w, (∃ e' ≠ e, s e = s e' ∧ w = t e' ∨ s e = t e' ∧ w = s e') ∧
      (w = t e ∨ ∃ e' ≠ e, w = s e' ∧ t e = t e' ∨ w = t e' ∧ t e = s e'))
    {a : Sym2 V} (ha : a ∈ G.edgeSet) : ¬ G.IsBridge a := by
  classical
  obtain ⟨e, he, heu⟩ := h.existsUnique_edges a ha
  induction a with | h x y
  have hq {e'} (he' : e' ≠ e) : (G.deleteEdges {s(x, y)}).Reachable (f (s e')) (f (t e')) :=
    reachable_deleteEdges_iff_exists_walk.2 ⟨p e', fun h => he' (heu e' h)⟩
  have hjoin {w w'} (h : ∃ e' ≠ e, w = s e' ∧ w' = t e' ∨ w = t e' ∧ w' = s e') :
      (G.deleteEdges {s(x, y)}).Reachable (f w) (f w') := by
    obtain ⟨e', he', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    exacts [hq he', (hq he').symm]
  have hst : (G.deleteEdges {s(x, y)}).Reachable (f (s e)) (f (t e)) := by
    obtain ⟨w, h1, rfl | h2⟩ := hB e
    exacts [hjoin h1, (hjoin h1).trans (hjoin h2)]
  have hx {z : V} (hz : z ∈ (p e).support) :
      (G.deleteEdges {s(x, y)}).Reachable (f (s e)) z := by
    by_cases h1 : s(x, y) ∈ ((p e).takeUntil z hz).edges
    · have h2 := (h.isPath e).isTrail.edges_nodup
      rw [← (p e).take_spec hz, Walk.edges_append] at h2
      exact hst.trans (reachable_deleteEdges_iff_exists_walk.2
        ⟨_, List.disjoint_of_nodup_append h2 h1⟩).symm
    · exact reachable_deleteEdges_iff_exists_walk.2 ⟨_, h1⟩
  rw [isBridge_iff, not_not]
  exact (hx (Walk.fst_mem_support_of_mem_edges _ he)).symm.trans
    (hx (Walk.snd_mem_support_of_mem_edges _ he))

/-- A subdivision of a digon, of a theta graph or of a complete graph on four points is a link. -/
theorem isInteriorLink [Nonempty W] (hst : ∀ e, s e ≠ t e)
    (hK : ∀ w w', w ≠ w' → ∃ e, w = s e ∧ w' = t e ∨ w = t e ∧ w' = s e)
    (hB : ∀ e, ∃ w, (∃ e' ≠ e, s e = s e' ∧ w = t e' ∨ s e = t e' ∧ w = s e') ∧
      (w = t e ∨ ∃ e' ≠ e, w = s e' ∧ t e = t e' ∨ w = t e' ∧ t e = s e'))
    (hW : (∀ w, {e | w = s e ∨ w = t e}.ncard = 2) ∨
      (∀ w, {e | w = s e ∨ w = t e}.ncard = 3) ∧ (Nat.card W = 2 ∨ Nat.card W = 4)) :
    IsInteriorLink G := by
  have hbr {x : V} (hx : x ∈ branchPoints G) : x ∈ range f := by
    by_contra h'
    have h1 := h.ncard_neighborSet_of_notMem h'
    rw [show (G.neighborSet x).ncard = 3 from hx] at h1
    omega
  have hpath {w w' : W} (hw : w ≠ w') :
      ∃ q : G.Walk (f w) (f w'), ∀ x ∈ q.support, x ∈ branchPoints G → x = f w ∨ x = f w' := by
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hK w w' hw
    · refine ⟨p e, fun x hx hxB => ?_⟩
      obtain ⟨w, rfl⟩ := hbr hxB
      exact (h.eq_or_eq e w hx).imp (congrArg f) (congrArg f)
    · refine ⟨(p e).reverse, fun x hx hxB => ?_⟩
      obtain ⟨w, rfl⟩ := hbr hxB
      exact (h.eq_or_eq e w (by simpa using hx)).symm.imp (congrArg f) (congrArg f)
  have hreach (w w' : W) : G.Reachable (f w) (f w') := by
    by_cases hw : w = w'
    · rw [hw]
    · exact ⟨(hpath hw).choose⟩
  have w₀ : W := Classical.arbitrary W
  have hx (x : V) : G.Reachable (f w₀) x := by
    classical
    by_cases hx : x ∈ range f
    · obtain ⟨w, rfl⟩ := hx
      exact hreach w₀ w
    · obtain ⟨e, he, -⟩ := h.existsUnique_support x hx
      exact (hreach w₀ (s e)).trans ⟨(p e).takeUntil x he⟩
  have : Nonempty V := ⟨f w₀⟩
  refine ⟨⟨fun x y => (hx x).symm.trans (hx y)⟩, fun x => ?_,
    fun e he => h.not_isBridge hB he, ?_, fun u hu w hw huw => ?_⟩
  · by_cases hx : x ∈ range f
    · obtain ⟨w, rfl⟩ := hx
      rw [h.ncard_neighborSet hst]
      exact hW.imp (· w) (·.1 w)
    · exact .inl (h.ncard_neighborSet_of_notMem hx)
  · obtain hW | ⟨hW, hW'⟩ := hW
    · left
      rw [show branchPoints G = ∅ from eq_empty_of_forall_notMem fun x hx => ?_, ncard_empty]
      obtain ⟨w, rfl⟩ := hbr hx
      have h1 : (G.neighborSet (f w)).ncard = 3 := hx
      rw [h.ncard_neighborSet hst, hW] at h1
      omega
    · right
      rw [show branchPoints G = range f from Subset.antisymm (fun _ => hbr) (range_subset_iff.2
        fun w => (h.ncard_neighborSet hst w).trans (hW w)), ← Set.image_univ,
        Set.ncard_image_of_injective _ h.injective, ncard_univ]
      exact hW'
  · obtain ⟨u, rfl⟩ := hbr hu
    obtain ⟨w, rfl⟩ := hbr hw
    exact hpath fun h => huw (h ▸ rfl)

end IsSubdivisionBy

/-- A link has finitely many branch points. -/
theorem finite_branchPoints
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3)
    (h : ∀ u ∈ branchPoints G, ∀ w ∈ branchPoints G, u ≠ w →
      ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ branchPoints G → x = u ∨ x = w) :
    (branchPoints G).Finite := by
  classical
  obtain h0 | ⟨u, hu⟩ := (branchPoints G).eq_empty_or_nonempty
  · simp [h0]
  have hp (w : (branchPoints G \ {u} : Set V)) : ∃ p : G.Walk u w, IsBranchPath p := by
    obtain ⟨p, hp⟩ := h u hu w w.2.1 (Ne.symm w.2.2)
    exact ⟨_, isBranchPath_bypass hu w.2.1 (Ne.symm w.2.2) hp⟩
  choose p hp using hp
  have hadj (w) : (p w).toSubgraph.Adj u (p w).snd :=
    (p w).toSubgraph_adj_snd (Walk.not_nil_of_ne (hp w).ne)
  have : Finite (G.neighborSet u) :=
    finite_of_ncard_ne_zero (by rw [show (G.neighborSet u).ncard = 3 from hu]; decide)
  let first (w : (branchPoints G \ {u} : Set V)) : G.neighborSet u :=
    ⟨(p w).snd, (hadj w).adj_sub⟩
  have : Finite (branchPoints G \ {u} : Set V) := Finite.of_injective first fun w w' h => by
    have h0 : (p w).snd = (p w').snd := Subtype.ext_iff.1 h
    have h1 := (hp w).toSubgraph_le_of_adj hG (hp w') (hadj w) (h0 ▸ hadj w')
    have h2 := ((hp w').mem_iff w ((p w').mem_verts_toSubgraph.1
      (h1.1 (p w).end_mem_verts_toSubgraph))).1 w.2.1
    exact Subtype.ext (h2.resolve_left w.2.2)
  exact (Set.toFinite (branchPoints G \ {u})).of_sdiff (finite_singleton u)

/-- The links `GlFoam.IsInteriorLink` are the subdivisions of a circle, here a digon, of a theta
graph and of a complete graph on four points. -/
theorem isInteriorLink_iff_isSubdivisionOf : IsInteriorLink G ↔
    IsSubdivisionOf G (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1) ∨
    IsSubdivisionOf G (fun _ : Fin 3 => (0 : Fin 2)) (fun _ => 1) ∨
    IsSubdivisionOf G (fun e : {e : Fin 4 × Fin 4 // e.1 < e.2} => e.1.1) fun e => e.1.2 := by
  refine ⟨fun ⟨hc, hG, hb, hB, h⟩ => ?_, ?_⟩
  · refine hB.imp (fun h0 => ?_) (Or.imp (isSubdivisionOf_theta hc hG hb)
      fun h4 => isSubdivisionOf_completeGraph hc hG h4 h)
    rw [Set.ncard_eq_zero (finite_branchPoints hG h)] at h0
    exact isSubdivisionOf_circle hc (fun w => (hG w).resolve_right fun hw => h0.le hw) hb
  · rintro (⟨f, p, h⟩ | ⟨f, p, h⟩ | ⟨f, p, h⟩)
    · refine h.isInteriorLink (by decide) (by decide) (by decide) (.inl fun w => ?_)
      rw [Set.ncard_eq_toFinset_card']
      revert w
      decide
    · refine h.isInteriorLink (by decide) (by decide) (by decide) (.inr ⟨fun w => ?_, by simp⟩)
      rw [Set.ncard_eq_toFinset_card']
      revert w
      decide
    · refine h.isInteriorLink (by decide) (by decide) (by decide) (.inr ⟨fun w => ?_, by simp⟩)
      rw [Set.ncard_eq_toFinset_card']
      revert w
      decide

section Boundary

variable {x : V}

/-- A path with an edge ends at another point. -/
theorem ne_of_toSubgraph_adj {v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hx : p.toSubgraph.Adj u x) : v ≠ u := by
  rintro rfl
  rw [(Walk.isPath_iff_nil.1 hp).eq_nil] at hx
  simp at hx

/-- In a finite forest every path goes on to a leaf. -/
theorem exists_isPath_ncard_eq_one [Finite V] (hG : G.IsAcyclic) {v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hx : p.toSubgraph.Adj u x) :
    ∃ (w : V) (q : G.Walk u w), q.IsPath ∧ q.toSubgraph.Adj u x ∧ (G.neighborSet w).ncard = 1 := by
  classical
  have hnil := Walk.not_nil_of_ne (p := p) (ne_of_toSubgraph_adj hp hx).symm
  by_cases hv : ∃ y, G.Adj v y ∧ y ≠ p.penultimate
  · obtain ⟨y, hy, hyp⟩ := hv
    have hys : y ∉ p.support := by
      intro h
      have h' : y ∈ p.reverse.support := by simpa using h
      have h1 := congrArg (fun q : G.Path v y => (q : G.Walk v y).snd)
        ((hG.subsingleton_path v y).elim ⟨_, hp.reverse.takeUntil h'⟩ ⟨_, .of_adj hy⟩)
      exact hyp (by simpa [Walk.snd_takeUntil hy.ne'] using h1.symm)
    have hlt := hp.concat hys hy
    exact exists_isPath_ncard_eq_one hG hlt (by
      rw [Walk.concat_eq_append, Walk.toSubgraph_append]
      exact .inl hx)
  · push Not at hv
    refine ⟨v, p, hp, hx, ncard_eq_one.2 ⟨p.penultimate, Set.ext fun y => ⟨fun h => hv y h, ?_⟩⟩⟩
    rintro rfl
    exact (p.adj_penultimate hnil).symm
termination_by Nat.card V - p.length
decreasing_by
  have := Fintype.ofFinite V
  have h := hlt.length_lt
  rw [Walk.length_concat] at h ⊢
  rw [Nat.card_eq_fintype_card]
  omega

/-- In a finite forest every edge begins a path to a leaf. -/
theorem exists_isPath_of_adj [Finite V] (hG : G.IsAcyclic) (h : G.Adj u x) :
    ∃ (w : V) (q : G.Walk u w), q.IsPath ∧ q.toSubgraph.Adj u x ∧ (G.neighborSet w).ncard = 1 :=
  exists_isPath_ncard_eq_one hG (.of_adj h) (by simp)

/-- A tree with three edges at most at one point and two at most at the others is a subdivided
star. -/
theorem isSubdivisionOf_star [Finite V] (hG : G.IsTree)
    (h3 : ∀ w, (G.neighborSet w).ncard ≤ 3) (hB : ∀ w ∈ branchPoints G, w = u) {k : ℕ} [NeZero k]
    (x : Fin k ≃ G.neighborSet u) :
    IsSubdivisionOf G (fun _ : Fin k => none) some := by
  classical
  choose v p hp hx hv using fun i => exists_isPath_of_adj hG.isAcyclic (x i).2
  have huv (i : Fin k) : v i ≠ u := ne_of_toSubgraph_adj (hp i) (hx i)
  -- the legs meet only at the first point
  have key {i j : Fin k} {y : V} (hi : y ∈ (p i).support) (hj : y ∈ (p j).support) (hy : y ≠ u) :
      i = j := by
    have h1 := congrArg (fun q : G.Path u y => (q : G.Walk u y).snd)
      ((hG.isAcyclic.subsingleton_path u y).elim ⟨_, (hp i).takeUntil hi⟩ ⟨_, (hp j).takeUntil hj⟩)
    simp only [Walk.snd_takeUntil hy, (hp _).snd_of_toSubgraph_adj (hx _)] at h1
    exact x.injective (Subtype.ext h1)
  let H := ⨆ i, (p i).toSubgraph
  have hH (i : Fin k) : (p i).toSubgraph ≤ H := le_iSup (fun i => (p i).toSubgraph) i
  have hsat (y : V) (hy : y ∈ H.verts) : G.neighborSet y ⊆ H.neighborSet y := by
    obtain rfl | hyu := eq_or_ne y u
    · intro z hz
      obtain ⟨i, hi⟩ := x.surjective ⟨z, hz⟩
      have h1 : (x i : V) = z := by rw [hi]
      exact (hH i).2 (h1 ▸ hx i)
    obtain ⟨i, hi⟩ := by simpa [H] using hy
    refine Subset.trans (Eq.ge (eq_of_subset_of_ncard_le
      ((p i).toSubgraph.neighborSet_subset y) ?_)) fun _ h => (hH i).2 h
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hi
    obtain rfl | hj := hj.eq_or_lt
    · rw [Walk.getVert_length, hv, Nat.one_le_iff_ne_zero]
      exact ncard_ne_zero_of_mem
        ((p i).toSubgraph_adj_penultimate (Walk.not_nil_of_ne (huv i).symm)).symm
    · rw [(hp i).ncard_neighborSet_toSubgraph_internal_eq_two (fun h => hyu (by simp [h])) hj]
      have h1 := h3 ((p i).getVert j)
      have h2 : (G.neighborSet ((p i).getVert j)).ncard ≠ 3 := fun h => hyu (hB _ h)
      omega
  have hverts (y : V) : y ∈ H.verts := by
    obtain ⟨r⟩ := hG.preconnected u y
    exact (toSubgraph_le_of_neighborSet_subset (A := ∅) (fun x hx _ => hsat x hx) r (by simp)
      ((hH 0).1 (p 0).start_mem_verts_toSubgraph)).1 r.end_mem_verts_toSubgraph
  refine ⟨fun o => o.elim u v, p, ?_, hp, ?_, fun y hy => ?_, fun a ha => ?_⟩
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact (huv j h.symm).elim
    · exact (huv i h).elim
    · replace h : v i = v j := h
      exact congrArg some (key (p i).end_mem_support (by simp [h]) (huv i))
  · rintro i (_ | j) h
    · exact .inl rfl
    · exact .inr (congrArg some (key (p j).end_mem_support h (huv j)))
  · obtain ⟨i, hi⟩ := by simpa [H] using hverts y
    exact ⟨i, hi, fun j hj => key hj hi fun h => hy ⟨none, h.symm⟩⟩
  · induction a with | h y z
    have h1 : H.Adj y z := hsat y (hverts y) ha
    obtain ⟨i, hi⟩ := by simpa [H] using h1
    refine ⟨i, (Walk.adj_toSubgraph_iff_mem_edges).1 hi, fun j hj => ?_⟩
    replace hj := (Walk.adj_toSubgraph_iff_mem_edges).2 hj
    by_cases hy : y = u
    · exact key ((Walk.mem_verts_toSubgraph _).1 hj.snd_mem)
        ((Walk.mem_verts_toSubgraph _).1 hi.snd_mem) fun hz => hi.ne (hy.trans hz.symm)
    · exact key ((Walk.mem_verts_toSubgraph _).1 hj.fst_mem)
        ((Walk.mem_verts_toSubgraph _).1 hi.fst_mem) hy

/-- A subdivided interval or tripod is the link of a boundary point. -/
theorem IsSubdivisionBy.isBoundaryLink {k : ℕ} [NeZero k] (hk : k = 1 ∨ k = 3)
    {f : Option (Fin k) → V} {p : ∀ e, G.Walk (f none) (f (some e))}
    (h : IsSubdivisionBy (s := fun _ => none) (t := some) f p) : IsBoundaryLink G := by
  classical
  have h0 : (G.neighborSet (f none)).ncard = k := by
    rw [h.ncard_neighborSet (by simp)]
    simp [ncard_univ]
  have h1 (e : Fin k) : (G.neighborSet (f (some e))).ncard = 1 := by
    rw [h.ncard_neighborSet (by simp)]
    simp
  have h2 (x : V) (hx : x ≠ f none) : (G.neighborSet x).ncard ≤ 2 := by
    by_cases hx' : x ∈ range f
    · obtain ⟨_ | e, rfl⟩ := hx'
      exacts [(hx rfl).elim, (h1 e).trans_le one_le_two]
    · exact (h.ncard_neighborSet_of_notMem hx').le
  have hp (x : V) : ∃ e, x ∈ (p e).support := by
    by_cases hx' : x ∈ range f
    · obtain ⟨_ | e, rfl⟩ := hx'
      exacts [⟨0, (p 0).start_mem_support⟩, ⟨e, (p e).end_mem_support⟩]
    · exact (h.existsUnique_support x hx').exists
  have : Finite V := finite_univ_iff.1 ((finite_iUnion fun e => (p e).support.finite_toSet).subset
    fun x _ => mem_iUnion.2 (hp x))
  have : Nonempty V := ⟨f none⟩
  refine ⟨⟨⟨fun x y => ?_⟩, fun v c hc => ?_⟩, ?_, fun x => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hp x
    obtain ⟨e', he'⟩ := hp y
    exact ⟨((p e).takeUntil x he).reverse.append ((p e').takeUntil y he')⟩
  · -- a cycle would contain the end of the leg through one of its points
    let H := c.toSubgraph
    have hH {y : V} (hy : y ∈ H.verts) : (H.neighborSet y).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.1 hy)
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ H.verts, y ≠ f none := by
      have hadj := c.toSubgraph_adj_snd hc.not_nil
      by_cases hv : v = f none
      · exact ⟨_, hadj.snd_mem, fun h => hadj.ne (hv.trans h.symm)⟩
      · exact ⟨v, hadj.fst_mem, hv⟩
    obtain ⟨e, he⟩ := hp y
    have he' : y ∈ (p e).reverse.support := by simpa using he
    have h3 := Walk.endpoint_notMem_support_takeUntil (h.isPath e).reverse he' hy0.symm
    have h4 := (toSubgraph_le_of_neighborSet_subset (A := {f none}) (fun x hx hx0 =>
      (eq_of_subset_of_ncard_le (H.neighborSet_subset x) ((h2 x hx0).trans (hH hx).ge)).ge)
      ((p e).reverse.takeUntil y he').reverse (fun x hx hx0 => by
        obtain rfl := mem_singleton_iff.1 hx0
        exact h3 (by simpa using List.mem_of_mem_dropLast hx)) hy).1
      (Walk.end_mem_verts_toSubgraph _)
    have h5 := ncard_le_ncard (H.neighborSet_subset (f (some e)))
    rw [hH h4, h1] at h5
    omega
  · exact Finite.one_lt_card_iff_nontrivial.2 ⟨f none, f (some 0), h.injective.ne (by simp)⟩
  · by_cases hx : x = f none
    · rw [hx, h0]
      omega
    · exact (h2 x hx).trans (by decide)
  · refine (ncard_le_ncard (t := {f none}) fun x hx => ?_).trans (ncard_singleton _).le
    by_contra hx0
    have h3 : (G.neighborSet x).ncard = 3 := hx
    have h4 := h2 x hx0
    omega

/-- The links `GlFoam.IsBoundaryLink` are the subdivisions of an interval and of a tripod. -/
theorem isBoundaryLink_iff_isSubdivisionOf : IsBoundaryLink G ↔
    IsSubdivisionOf G (fun _ : Fin 1 => none) some ∨
    IsSubdivisionOf G (fun _ : Fin 3 => none) some := by
  refine ⟨fun ⟨hT, hV, h3, hB⟩ => ?_, ?_⟩
  · have := Nat.finite_of_card_ne_zero (by omega : Nat.card V ≠ 0)
    by_cases hB' : ∃ u, u ∈ branchPoints G
    · obtain ⟨u, hu⟩ := hB'
      exact .inr (isSubdivisionOf_star hT h3
        (fun w hw => (ncard_le_one (toFinite _)).1 hB w hw u hu) (Finite.equivFinOfCardEq hu).symm)
    · have := Finite.one_lt_card_iff_nontrivial.1 hV
      obtain ⟨a, b, hab⟩ := exists_pair_ne V
      obtain ⟨r⟩ := hT.preconnected a b
      obtain ⟨u, -, -, -, hu⟩ := exists_isPath_of_adj hT.isAcyclic
        (r.adj_snd (Walk.not_nil_of_ne hab))
      exact .inl (isSubdivisionOf_star hT h3 (fun w hw => (hB' ⟨w, hw⟩).elim)
        (Finite.equivFinOfCardEq hu).symm)
  · rintro (⟨f, p, h⟩ | ⟨f, p, h⟩)
    exacts [h.isBoundaryLink (.inl rfl), h.isBoundaryLink (.inr rfl)]

end Boundary

end GlFoam
