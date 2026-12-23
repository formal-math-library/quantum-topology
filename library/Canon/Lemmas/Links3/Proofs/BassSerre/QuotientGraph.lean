import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Layout
import Canon.Lemmas.Links3.Proofs.GroupTheory.GraphGroups
import Canon.Published3.BassSerre.QuotientLift

/-!
# The quotient graph of groups in the proofs

The proofs choose a position in every orbit of vertices and an element for every dart of the
quotient graph.  For a choice of one dart of every edge these are the chosen vertices and elements
of an official lift of the quotient graph, and the graph of groups of the proofs is the official
quotient graph of groups.  Every official lift over a maximal tree is of this kind.

## Main definitions and results

* `Published3.Links.QuotientGraph.lift`: the lift of the quotient graph.
* `Published3.Links.QuotientGraph.graph_eq`: the quotient graph of groups.
* `Published3.Links.QuotientGraph.exists_layout`: every official lift has positions and darts.
-/

namespace Published3.Links.QuotientGraph

open LowDimensionalTopology.GraphGroup Published3.BassSerre GraphGroups

variable {G : Type} [Group G] {X : Type*} [MulAction G X] {T : SimpleGraph X} {V D : Type}
  (L : Layout G T V D) {O : Set D}

/-- The positions and elements are a lift of the quotient graph. -/
def lift (hO : IsOrientation L.graph O)
    (hadj : ∀ (g : G) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y)) :
    QuotientLift G T (fun e : O => L.src e) (fun e : O => L.src (L.rev e)) (tree L.graph O) where
  vertex := L.pos
  γ e := L.elem e
  existsUnique_vertex x := by
    obtain ⟨v, g, rfl⟩ := L.pos_cover x
    refine ⟨v, ⟨g, rfl⟩, fun w ⟨h, hh⟩ => L.pos_inj w v (g⁻¹ * h) ?_⟩
    rw [mul_smul, inv_smul_eq_iff]
    exact hh
  adj_iff x y := by
    refine ⟨fun h => ?_, fun ⟨e, g, h⟩ => ?_⟩
    · obtain ⟨v, g, rfl⟩ := L.pos_cover x
      obtain ⟨d, rfl, k, hk, hy⟩ := L.dart_cover v (g⁻¹ • y) (by simpa using hadj g⁻¹ h)
      obtain rfl := eq_inv_smul_iff.1 hy
      by_cases hd : d ∈ O
      · exact ⟨⟨d, hd⟩, g * k, by simp only [mul_smul, hk]⟩
      · refine ⟨⟨L.rev d, (hO d).2 hd⟩, g * k * L.elem d, ?_⟩
        simp only [mul_smul, L.elem_rev, L.rev_rev, smul_inv_smul, hk, Sym2.eq_swap]
    · rw [← SimpleGraph.mem_edgeSet, h]
      exact hadj g (L.adj e)
  edge_unique e e' g h := by
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs := L.pos_inj _ _ g h1
      exact ⟨Subtype.ext (L.dart_inj e e' g hs (h1.trans (congrArg _ hs.symm)) h2), h1⟩
    · have hs := L.pos_inj _ _ (g * L.elem e) ((mul_smul _ _ _).trans h2)
      have h := L.dart_inj (L.rev e) e' (g * L.elem e) hs
        ((mul_smul _ _ _).trans (h2.trans (congrArg _ hs.symm)))
        (by rw [mul_smul, L.elem_rev, L.rev_rev, smul_inv_smul, h1])
      exact absurd e.2 ((hO _).1 (Set.mem_of_eq_of_mem h e'.2))
  γ_eq_one := by
    rintro e ⟨v, h, he | he⟩
    · exact (congrArg L.elem he).symm.trans (L.elem_parent v h)
    · rw [← inv_eq_one, ← L.elem_rev]
      exact (congrArg L.elem he).symm.trans (L.elem_parent v h)

/-- **The quotient graph of groups** of the proofs is the official one. -/
theorem graph_eq (hO : IsOrientation L.graph O)
    (hadj : ∀ (g : G) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y)) :
    graph hO = (lift L hO hadj).graphOfGroups (isMaximalTree_tree hO) :=
  rfl

/-- In a graph with a maximal tree, all vertices but a root have an edge of the tree that leads to
them from a vertex nearer to the root. -/
theorem exists_rank {Y E : Type*} {tail head : E → Y} {S : Set E} (hS : IsMaximalTree tail head S) :
    ∃ (r : Y) (rank : Y → ℕ), ∀ v ≠ r, ∃ d : E × Bool, d.1 ∈ S ∧
      rank (cond d.2 (tail d.1) (head d.1)) < rank v ∧ cond d.2 (head d.1) (tail d.1) = v := by
  obtain ⟨⟨r⟩, hjoin, hbridge⟩ := isMaximalTree_iff.1 hS
  let Γ : SimpleGraph Y :=
    { Adj := fun x y => ∃ e ∈ S, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)
      symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
      loopless := ⟨fun x ⟨e, he, h⟩ => hbridge e he
        (h.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm) ▸ .refl)⟩ }
  have hΓ (v) : Γ.Reachable v r := SimpleGraph.reachable_iff_reflTransGen v r |>.2 (hjoin v r)
  refine ⟨r, fun v => Γ.dist v r, fun v hv => ?_⟩
  obtain ⟨W, hW⟩ := (hΓ v).exists_walk_length_eq_dist
  obtain ⟨w, ⟨e, he, h⟩, W', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hv W
  have hlt : Γ.dist w r < Γ.dist v r := by
    rw [← hW, SimpleGraph.Walk.length_cons, Nat.lt_succ_iff]
    exact SimpleGraph.dist_le W'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(e, false), he, hlt, rfl⟩
  · exact ⟨(e, true), he, hlt, rfl⟩

/-- **Every official lift comes from positions and darts.**  For an official lift of the quotient
graph over a maximal tree `S`, the chosen vertices and elements are the positions and elements of a
layout of the proofs, whose darts are the edges with a direction, and `S` is its spanning tree. -/
theorem exists_layout {Y E : Type} {tail head : E → Y} {S : Set E}
    (Λ : QuotientLift G T tail head S) (hS : IsMaximalTree tail head S) :
    ∃ L : Layout G T Y (E × Bool), L.pos = Λ.vertex ∧ (∀ e b, L.rev (e, b) = (e, !b)) ∧
      (∀ e, L.src (e, true) = tail e ∧ L.src (e, false) = head e ∧ L.elem (e, true) = Λ.γ e) ∧
      ∀ e, e ∈ S ↔ ∃ v h b, L.parent v h = (e, b) := by
  obtain ⟨r, rank, hrank⟩ := exists_rank hS
  choose par hparS hlt hpar using hrank
  have hpos (v w) (g : G) (h : g • Λ.vertex v = Λ.vertex w) : v = w :=
    (Λ.existsUnique_vertex (Λ.vertex w)).unique ⟨g, h⟩ ⟨1, one_smul _ _⟩
  have hadj (e) : T.Adj (Λ.vertex (tail e)) (Λ.γ e • Λ.vertex (head e)) :=
    (Λ.adj_iff _ _).2 ⟨e, 1, by simp⟩
  let L : Layout G T Y (E × Bool) :=
    { pos := Λ.vertex
      root := r
      rank := rank
      src := fun d => cond d.2 (tail d.1) (head d.1)
      rev := fun d => (d.1, !d.2)
      elem := fun d => cond d.2 (Λ.γ d.1) (Λ.γ d.1)⁻¹
      parent := par
      rev_rev := fun d => by simp
      rev_ne := fun d h => by simpa using congrArg Prod.snd h
      elem_rev := by rintro ⟨e, _ | _⟩ <;> simp
      src_rev_parent := fun v h => Eq.trans (by cases (par v h).2 <;> rfl) (hpar v h)
      rank_parent := hlt
      elem_parent := fun v h => by
        rw [Λ.γ_eq_one _ (hparS v h), inv_one, Bool.cond_self]
      adj := by
        rintro ⟨e, _ | _⟩
        · exact (Λ.adj_iff _ _).2 ⟨e, (Λ.γ e)⁻¹, by simp [Sym2.eq_swap]⟩
        · exact hadj e
      pos_inj := hpos
      pos_cover := fun x => (Λ.existsUnique_vertex x).exists
      dart_cover := fun v x h => by
        obtain ⟨e, g, h⟩ := (Λ.adj_iff _ _).1 h
        rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · obtain rfl := hpos _ _ g h1.symm
          exact ⟨(e, true), rfl, g, h1.symm, rfl⟩
        · rw [← mul_smul] at h1
          obtain rfl := hpos _ _ _ h1.symm
          exact ⟨(e, false), rfl, g * Λ.γ e, h1.symm, by simp [mul_smul]⟩
      dart_inj := by
        have key (e e') (g : G) (h1 : g • Λ.vertex (tail e) = Λ.vertex (head e'))
            (h2 : g • Λ.γ e • Λ.vertex (head e) = (Λ.γ e')⁻¹ • Λ.vertex (tail e')) : False := by
          obtain ⟨rfl, h⟩ := Λ.edge_unique e e' (Λ.γ e' * g) (by
            rw [mul_smul, mul_smul, h1, h2, smul_inv_smul, Sym2.eq_swap])
          rw [mul_smul, h1] at h
          exact (hadj e).ne h.symm
        rintro ⟨e, _ | _⟩ ⟨e', _ | _⟩ g hs h1 h2
        · refine Prod.ext (Λ.edge_unique e e' (Λ.γ e' * g * (Λ.γ e)⁻¹) ?_).1 rfl
          change head e = head e' at hs
          change g • (Λ.γ e)⁻¹ • Λ.vertex (tail e) = (Λ.γ e')⁻¹ • Λ.vertex (tail e') at h2
          replace h1 : g • Λ.vertex (head e') = Λ.vertex (head e') := hs ▸ h1
          simp only [mul_smul, inv_smul_smul, h1, h2, smul_inv_smul, hs]
        · change head e = tail e' at hs
          exact (key e' e g⁻¹ (inv_smul_eq_iff.2 (hs ▸ h1.symm)) (inv_smul_eq_iff.2 h2.symm)).elim
        · exact (key e e' g (h1.trans (congrArg _ hs)) h2).elim
        · exact Prod.ext (Λ.edge_unique e e' g (Sym2.eq_iff.2 (.inl
            ⟨h1.trans (congrArg _ hs), h2⟩))).1 rfl }
  refine ⟨L, rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun e => ⟨fun he => ?_, ?_⟩⟩
  · by_contra hn
    have hj (v) : Joined tail head (S \ {e}) r v := by
      induction h : rank v using Nat.strong_induction_on generalizing v with | _ n ih =>
      by_cases hv : v = r
      · exact hv ▸ .refl
      refine (ih _ (h ▸ hlt v hv) _ rfl).tail ⟨(par v hv).1, ⟨hparS v hv, fun h => hn
        ⟨v, hv, (par v hv).2, Prod.ext h rfl⟩⟩, ?_⟩
      have h' := hpar v hv
      cases hb : (par v hv).2 <;> rw [hb] at h'
      · exact .inr ⟨h', rfl⟩
      · exact .inl ⟨rfl, h'⟩
    exact (isMaximalTree_iff.1 hS).2.2 e he ((hj _).symm.trans (hj _))
  · rintro ⟨v, h, b, he⟩
    have he' : (par v h).1 = e := congrArg Prod.fst he
    exact he' ▸ hparS v h

end Published3.Links.QuotientGraph
