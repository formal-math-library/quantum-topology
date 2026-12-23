/-
The links of the points of a foam and the links in triangulated simple polyhedra.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkSubdivision

/-!
# The links of foams and of simple polyhedra

The links of the interior points of a foam and the links of the vertices of a triangulated simple
polyhedron are described in two ways as subdivided circles, theta graphs and tetrahedral graphs.
The two descriptions agree.

## Main results

* `GlFoam.isInteriorLink_iff_exists_isSpineLink`
-/

open SimpleGraph Canon.GluingSpines

namespace GlFoam

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {Γ : Finset (Finset V)}
  (hΓ : ∀ e, e ∈ Γ ↔ ∃ x y, G.Adj x y ∧ {x, y} = e)

include hΓ

/-- As many edges as neighbours. -/
private theorem card_filter_mem (x : V) : (Γ.filter (x ∈ ·)).card = (G.neighborSet x).ncard := by
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun y _ => {x, y}) (fun y hy => ?_) (fun y z hy hz h => ?_)
    fun e he => ?_).symm
  · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hΓ _).2 ⟨x, y, hy, rfl⟩, by simp⟩)
  · have h1 : y ∈ ({x, z} : Finset V) := h ▸ by simp
    have h2 : G.Adj x y := hy
    simpa [h2.ne'] using h1
  · obtain ⟨he, hx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
    obtain ⟨a, b, hab, rfl⟩ := (hΓ e).1 he
    obtain rfl | rfl : x = a ∨ x = b := by simpa using hx
    exacts [⟨b, hab, rfl⟩, ⟨a, hab.symm, Finset.pair_comm _ _⟩]

private theorem mem_branchVertices
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3) {x : V} :
    x ∈ branchVertices Γ ↔ x ∈ branchPoints G := by
  have h0 : x ∈ branchPoints G ↔ (G.neighborSet x).ncard = 3 := Iff.rfl
  rw [branchVertices, Finset.mem_filter, card_filter_mem hΓ, h0]
  refine ⟨fun h => (hG x).resolve_left h.2, fun h => ⟨?_, by omega⟩⟩
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet x).ncard ≠ 0)
  exact Finset.mem_biUnion.2 ⟨{x, y}, (hΓ _).2 ⟨x, y, hy, rfl⟩, by simp⟩

/-- The ends of the arc of an edge on a path between branch points. -/
private theorem arcEnds_eq
    (hG : ∀ w, (G.neighborSet w).ncard = 2 ∨ (G.neighborSet w).ncard = 3) {u v a b : V}
    {p : G.Walk u v} (hp : IsBranchPath p) (hab : p.toSubgraph.Adj a b) :
    arcEnds Γ {a, b} = {u, v} := by
  have hmem {i : ℕ} (hi : i < p.length) : {p.getVert i, p.getVert (i + 1)} ∈ Γ :=
    (hΓ _).2 ⟨_, _, p.adj_getVert_succ hi, rfl⟩
  -- the edges of the path lie on one arc
  have hlink (i : ℕ) (hi : i < p.length) :
      ArcLinked Γ {p.getVert 0, p.getVert 1} {p.getVert i, p.getVert (i + 1)} := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine (ih (by omega)).tail
        ⟨hmem (by omega), hmem hi, p.getVert (i + 1), by simp, by simp, ?_⟩
      have h1 : p.getVert (i + 1) ∉ branchPoints G := fun h => by
        rw [hp.mem_iff _ (p.getVert_mem_support _), hp.isPath.getVert_eq_start_iff (by omega),
          hp.isPath.getVert_eq_end_iff (by omega)] at h
        omega
      rw [card_filter_mem hΓ]
      exact (hG _).resolve_right h1
  -- and no others
  have hclosed {e : Finset V} (he : ArcLinked Γ {a, b} e) :
      ∃ x y, p.toSubgraph.Adj x y ∧ {x, y} = e := by
    induction he with
    | refl => exact ⟨a, b, hab, rfl⟩
    | @tail e f _ hef ih =>
      obtain ⟨x, y, hxy, rfl⟩ := ih
      obtain ⟨-, hf, z, hz, hzf, hd⟩ := hef
      have hzp : z ∈ p.toSubgraph.verts := by
        obtain rfl | rfl : z = x ∨ z = y := by simpa using hz
        exacts [hxy.fst_mem, hxy.snd_mem]
      rw [card_filter_mem hΓ] at hd
      have hzB : z ∉ branchPoints G := fun h => by
        have : (G.neighborSet z).ncard = 3 := h
        omega
      have key {w : V} (hw : G.Adj z w) : p.toSubgraph.Adj z w :=
        hp.neighborSet_subset hG hzp hzB hw
      obtain ⟨c, d, hcd, rfl⟩ := (hΓ f).1 hf
      obtain rfl | rfl : z = c ∨ z = d := by simpa using hzf
      exacts [⟨_, _, key hcd, rfl⟩, ⟨_, _, (key hcd.symm).symm, rfl⟩]
  obtain ⟨i, hi, hil⟩ := p.toSubgraph_adj_iff.1 hab
  have hi' : {p.getVert i, p.getVert (i + 1)} = ({a, b} : Finset V) := by
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, Finset.pair_comm _ _]
  ext x
  rw [arcEnds, Set.mem_ofPred_eq, mem_branchVertices hΓ hG]
  constructor
  · rintro ⟨hx, e, he, hxe⟩
    obtain ⟨c, d, hcd, rfl⟩ := hclosed he
    refine (hp.mem_iff x (p.mem_verts_toSubgraph.1 ?_)).1 hx
    obtain rfl | rfl : x = c ∨ x = d := by simpa using hxe
    exacts [hcd.fst_mem, hcd.snd_mem]
  · intro hx
    have h1 : x ∈ p.support := by
      rcases hx with rfl | rfl
      exacts [p.start_mem_support, p.end_mem_support]
    refine ⟨(hp.mem_iff x h1).2 hx, ?_⟩
    rw [← hi']
    rcases hx with rfl | rfl
    · exact ⟨_, ArcLinked.symm (hlink i hil), by simp⟩
    · refine ⟨_, (ArcLinked.symm (hlink i hil)).trans (hlink (p.length - 1) (by omega)), ?_⟩
      rw [Nat.sub_add_cancel (by omega), p.getVert_length]
      simp

omit [DecidableEq V] hΓ in
/-- The paths of a subdivided graph with three edges at every point. -/
private theorem IsSubdivisionBy.isBranchPath {W E : Type} {s t : E → W} {f : W → V}
    {p : ∀ e, G.Walk (f (s e)) (f (t e))} (h : IsSubdivisionBy f p) (hst : ∀ e, s e ≠ t e)
    (h3 : ∀ w, {e | w = s e ∨ w = t e}.ncard = 3) (e : E) : IsBranchPath (p e) where
  isPath := h.isPath e
  ne := h.injective.ne (hst e)
  mem_iff x hx := by
    refine ⟨fun hB => ?_, ?_⟩
    · obtain ⟨w, rfl⟩ : x ∈ Set.range f := by
        by_contra hx
        have h1 := h.ncard_neighborSet_of_notMem hx
        rw [show (G.neighborSet x).ncard = 3 from hB] at h1
        omega
      exact (h.eq_or_eq e w hx).imp (congrArg f) (congrArg f)
    · rintro (rfl | rfl)
      exacts [(h.ncard_neighborSet hst _).trans (h3 _), (h.ncard_neighborSet hst _).trans (h3 _)]

omit [DecidableEq V] hΓ in
/-- In a link with branch points every edge lies on a path between two of them. -/
private theorem exists_isBranchPath_of_adj (h : IsInteriorLink G) (h0 : (branchPoints G).Nonempty)
    {a b : V} (hab : G.Adj a b) :
    ∃ (u v : V) (p : G.Walk u v), IsBranchPath p ∧ p.toSubgraph.Adj a b := by
  have key {W E : Type} {s t : E → W} (h : IsSubdivisionOf G s t) (hst : ∀ e, s e ≠ t e)
      (h3 : ∀ w, {e | w = s e ∨ w = t e}.ncard = 3) :
      ∃ (u v : V) (p : G.Walk u v), IsBranchPath p ∧ p.toSubgraph.Adj a b := by
    obtain ⟨f, p, h⟩ := h
    obtain ⟨e, he, -⟩ := h.existsUnique_edges s(a, b) hab
    exact ⟨_, _, p e, h.isBranchPath hst h3 e, Walk.adj_toSubgraph_iff_mem_edges.2 he⟩
  obtain ⟨f, p, h⟩ | h | h := isInteriorLink_iff_isSubdivisionOf.1 h
  · exfalso
    obtain ⟨x, hx⟩ := h0
    have h2 : (G.neighborSet x).ncard = 2 := by
      by_cases hx : x ∈ Set.range f
      · obtain ⟨w, rfl⟩ := hx
        rw [h.ncard_neighborSet (by decide), Set.ncard_eq_toFinset_card']
        clear hx
        revert w
        decide
      · exact h.ncard_neighborSet_of_notMem hx
    rw [show (G.neighborSet x).ncard = 3 from hx] at h2
    omega
  · refine key h (by decide) fun w => ?_
    rw [Set.ncard_eq_toFinset_card']
    revert w
    decide
  · refine key h (by decide) fun w => ?_
    rw [Set.ncard_eq_toFinset_card']
    revert w
    decide

/-- The link of a foam is one of a simple polyhedron. -/
private theorem isSpineLink_of_isInteriorLink (h : IsInteriorLink G) :
    IsSpineLink Γ (branchPoints G).ncard := by
  have ⟨hc, hG, hb, hB, hj⟩ := h
  have hmem {x : V} : x ∈ branchVertices Γ ↔ x ∈ branchPoints G := mem_branchVertices hΓ hG
  have hcard : (branchVertices Γ).card = (branchPoints G).ncard := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun x => hmem)
  refine ⟨fun e he => ?_, ?_, ?_, hB, hcard, fun x hx => ?_, fun hn e he => ?_,
    fun a ha b hb hab => ?_⟩
  · obtain ⟨x, y, hxy, rfl⟩ := (hΓ e).1 he
    exact Finset.card_pair hxy.ne
  · obtain ⟨x⟩ := hc.nonempty
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero
      (by have := hG x; omega : (G.neighborSet x).ncard ≠ 0)
    exact ⟨_, (hΓ _).2 ⟨x, y, hy, rfl⟩⟩
  · have key {a b : V} (q : G.Walk a b) : ∀ e ∈ Γ, a ∈ e → ∀ f ∈ Γ, b ∈ f →
        Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ (a ∩ b).Nonempty) e f := by
      induction q with
      | nil => exact fun e he hae f hf hbf => .single ⟨he, hf, _, Finset.mem_inter.2 ⟨hae, hbf⟩⟩
      | @cons a c b hac q ih =>
        have hac' : {a, c} ∈ Γ := (hΓ _).2 ⟨a, c, hac, rfl⟩
        exact fun e he hae f hf hbf => .head
          ⟨he, hac', _, Finset.mem_inter.2 ⟨hae, by simp⟩⟩ (ih _ hac' (by simp) f hf hbf)
    intro e he f hf
    obtain ⟨a, a', -, rfl⟩ := (hΓ e).1 he
    obtain ⟨b, b', -, rfl⟩ := (hΓ f).1 hf
    obtain ⟨q⟩ := hc.preconnected a b
    exact key q _ he (by simp) _ hf (by simp)
  · rw [card_filter_mem hΓ]
    exact hmem.1 hx
  · obtain ⟨a, b, hab, rfl⟩ := (hΓ e).1 he
    obtain ⟨u, v, p, hp, hpab⟩ :=
      exists_isBranchPath_of_adj h (Set.nonempty_of_ncard_ne_zero hn) hab
    exact ⟨u, v, hp.ne, arcEnds_eq hΓ hG hp hpab⟩
  · obtain ⟨p, hp⟩ := hj a (hmem.1 ha) b (hmem.1 hb) hab
    have hp' := isBranchPath_bypass (hmem.1 ha) (hmem.1 hb) hab hp
    have h1 := p.bypass.toSubgraph_adj_snd (Walk.not_nil_of_ne hab)
    exact ⟨_, (hΓ _).2 ⟨_, _, h1.adj_sub, rfl⟩, arcEnds_eq hΓ hG hp' h1⟩

/-- An edge in an even set does not disconnect the graph. -/
private theorem not_isBridge_of_isEvenSet {z : Finset (Finset V)} (hz : IsEvenSet Γ z) {a b : V}
    (hab : {a, b} ∈ z) : ¬ G.IsBridge s(a, b) := by
  classical
  rw [isBridge_iff, not_not]
  by_contra hr
  let C := (Γ.biUnion id).filter fun x => (G.deleteEdges {s(a, b)}).Reachable a x
  have hC {x : V} {f : Finset V} (hf : f ∈ z) (hx : x ∈ f) :
      x ∈ C ↔ (G.deleteEdges {s(a, b)}).Reachable a x :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_biUnion.2 ⟨f, hz.1 hf, hx⟩))
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := z)
    fun x f => x ∈ f
  have h2 : Even (∑ x ∈ C, (z.bipartiteAbove (fun x f => x ∈ f) x).card) :=
    Finset.even_sum _ fun x _ => hz.2 x
  have h3 (f : Finset V) : C.bipartiteBelow (fun x f => x ∈ f) f = C ∩ f :=
    Finset.filter_mem_eq_inter
  simp only [h3] at h1
  have h4 : C ∩ {a, b} = {a} := by
    rw [Finset.inter_insert_of_mem ((hC hab (by simp)).2 .rfl), Finset.inter_singleton_of_notMem
      fun h => hr ((hC hab (by simp)).1 h)]
    rfl
  have h5 : Even (∑ f ∈ z.erase {a, b}, (C ∩ f).card) := by
    refine Finset.even_sum _ fun f hf => ?_
    obtain ⟨hne, hf⟩ := Finset.mem_erase.1 hf
    obtain ⟨c, d, hcd, rfl⟩ := (hΓ f).1 (hz.1 hf)
    have hcd' : (G.deleteEdges {s(a, b)}).Adj c d := by
      refine deleteEdges_adj.2 ⟨hcd, fun h => hne ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Finset.pair_comm _ _]
    have hc := hC hf (Finset.mem_insert_self c {d})
    have hd := hC hf (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    by_cases h : c ∈ C
    · rw [Finset.inter_insert_of_mem h, Finset.inter_singleton_of_mem
        (hd.2 ((hc.1 h).trans hcd'.reachable)), Finset.card_pair hcd.ne]
      exact even_two
    · rw [Finset.inter_insert_of_notMem h, Finset.inter_singleton_of_notMem fun h' =>
        h (hc.2 ((hd.1 h').trans hcd'.symm.reachable)), Finset.card_empty]
      exact Even.zero
  rw [h1, ← Finset.add_sum_erase _ _ hab, h4, Finset.card_singleton, add_comm] at h2
  exact Nat.not_even_iff_odd.2 h5.add_one h2

/-- A link of a simple polyhedron is one of a foam. -/
private theorem isInteriorLink_of_isSpineLink (hV : ∀ x, ∃ y, G.Adj x y) {n : ℕ}
    (h : IsSpineLink Γ n) : IsInteriorLink G := by
  have hadj {x y : V} (hxy : G.Adj x y) : {x, y} ∈ Γ := (hΓ _).2 ⟨x, y, hxy, rfl⟩
  have hG (x : V) : (G.neighborSet x).ncard = 2 ∨ (G.neighborSet x).ncard = 3 := by
    rw [← card_filter_mem hΓ]
    by_cases hx : x ∈ branchVertices Γ
    · exact .inr (h.branch_three x hx)
    · obtain ⟨y, hy⟩ := hV x
      exact .inl (degree_eq_two_of_notMem_branch (hadj hy) (by simp) hx)
  have hmem {x : V} : x ∈ branchVertices Γ ↔ x ∈ branchPoints G := mem_branchVertices hΓ hG
  have hcard : (branchPoints G).ncard = n := by
    rw [← h.card_branch, ← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun x => hmem.symm)
  refine ⟨?_, hG, fun e he => ?_, hcard ▸ h.count, fun a ha b hb hab => ?_⟩
  · obtain ⟨e, he⟩ := h.nonempty
    obtain ⟨a, b, -, rfl⟩ := (hΓ e).1 he
    have : Nonempty V := ⟨a⟩
    have hreach {f : Finset V} (hf : f ∈ Γ) {z w : V} (hz : z ∈ f) (hw : w ∈ f) :
        G.Reachable z w := by
      obtain ⟨c, d, hcd, rfl⟩ := (hΓ f).1 hf
      obtain rfl | rfl : z = c ∨ z = d := by simpa using hz
      all_goals obtain rfl | rfl : w = _ ∨ w = _ := by simpa using hw
      exacts [.rfl, hcd.reachable, hcd.symm.reachable, .rfl]
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', hx⟩ := hV x
    obtain ⟨y', hy⟩ := hV y
    have key {f : Finset V} (hf : Relation.ReflTransGen
        (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ (a ∩ b).Nonempty) {x, x'} f) : ∀ z ∈ f, G.Reachable x z := by
      induction hf with
      | refl => exact fun z hz => hreach (hadj hx) (by simp) hz
      | tail _ hfg ih =>
        obtain ⟨-, hg, w, hw⟩ := hfg
        rw [Finset.mem_inter] at hw
        exact fun z hz => (ih w hw.1).trans (hreach hg hw.2 hz)
    exact key (h.connected _ (hadj hx) _ (hadj hy)) y (by simp)
  · induction e with | h a b
    obtain ⟨z, hz, hab⟩ := h.exists_isEvenSet (hadj he)
    exact not_isBridge_of_isEvenSet hΓ hz hab
  · obtain ⟨e, he, hends⟩ := h.joined a (hmem.2 ha) b (hmem.2 hb) hab
    obtain ⟨-, e₁, he₁, hae₁⟩ : a ∈ arcEnds Γ e := by simp [hends]
    obtain ⟨-, e₂, he₂, hbe₂⟩ : b ∈ arcEnds Γ e := by simp [hends]
    have key {f : Finset V} (hf : ArcLinked Γ e₁ f) : ∀ z ∈ f, ∃ p : G.Walk a z,
        ∀ x ∈ p.support, x ∈ branchPoints G → x = a ∨ x = b := by
      have hend {f : Finset V} (hf : ArcLinked Γ e₁ f) {x : V} (hx : x ∈ f)
          (hB : x ∈ branchPoints G) : x = a ∨ x = b := by
        have : x ∈ arcEnds Γ e := ⟨hmem.2 hB, f, he₁.trans hf, hx⟩
        simpa [hends] using this
      have hstep {f : Finset V} (hf : ArcLinked Γ e₁ f) (hfΓ : f ∈ Γ) {z w : V} (hz : z ∈ f)
          (hw : w ∈ f) (p : G.Walk a z)
          (hp : ∀ x ∈ p.support, x ∈ branchPoints G → x = a ∨ x = b) : ∃ p : G.Walk a w,
            ∀ x ∈ p.support, x ∈ branchPoints G → x = a ∨ x = b := by
        obtain rfl | hzw := eq_or_ne z w
        · exact ⟨p, hp⟩
        have h1 : G.Adj z w := by
          obtain ⟨c, d, hcd, rfl⟩ := (hΓ f).1 hfΓ
          obtain rfl | rfl : z = c ∨ z = d := by simpa using hz
          all_goals obtain rfl | rfl : w = _ ∨ w = _ := by simpa using hw
          exacts [(hzw rfl).elim, hcd, hcd.symm, (hzw rfl).elim]
        refine ⟨p.concat h1, fun x hx hB => ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        exacts [hp x hx hB, hend hf hw hB]
      induction hf with
      | refl =>
        exact fun z hz => hstep .refl (ArcLinked.mem he₁ he) hae₁ hz .nil
          fun x hx _ => .inl (by simpa using hx)
      | tail hf hfg ih =>
        obtain ⟨-, hg, w, hwf, hwg, -⟩ := id hfg
        obtain ⟨p, hp⟩ := ih w hwf
        exact fun z hz => hstep (hf.tail hfg) hg hwg hz p hp
    exact key ((ArcLinked.symm he₁).trans he₂) b hbe₂

/-- **The links of foams and of simple polyhedra agree.**  A graph without isolated points is the
link of an interior point of a foam exactly if its edges make up the link of a vertex in a
triangulated simple polyhedron. -/
theorem isInteriorLink_iff_exists_isSpineLink (hV : ∀ x, ∃ y, G.Adj x y) :
    IsInteriorLink G ↔ ∃ n, IsSpineLink Γ n :=
  ⟨fun h => ⟨_, isSpineLink_of_isInteriorLink hΓ h⟩,
    fun ⟨_, h⟩ => isInteriorLink_of_isSpineLink hΓ hV h⟩

end GlFoam
