/-
Trees with an action that is free on the edges.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeTree
import Canon.Lemmas.Links2.Graph.Tree
import Canon.Published2.Graph.Action
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Logic.Equiv.Sum

/-!
# Trees with an action that is free on the edges

The proofs about words in amalgams describe a tree with an action that is free on the edges by the
two ends of every edge and, for every edge, a colouring of the vertices in two colours that changes
on this edge only.  The published definition speaks of graphs without circuits.  The colourings are
determined by the ends, and they exist exactly when the graph is such a tree.

## Main definitions

* `Published2.Links.Graph.ofEnds`: the graph given by the ends of its edges.
* `Published2.Links.Graph.freeTreeEquiv`: the two descriptions correspond.
-/

namespace Published2.Links.Graph

open Published2.Graph TreeSpelling NormalSurfaces.Haken

variable {E V : Type*}

/-- The graph with an edge for each element `e` of `E`, whose ends are `ends e false` and
`ends e true`.  The oriented edge `inl e` runs from the first end to the second, and `inr e` is its
reverse. -/
def ofEnds (ends : E → Bool → V) : LinkGraph V (E ⊕ E) where
  reverse := Sum.swap
  reverse_reverse := Sum.swap_swap
  reverse_ne e := by cases e <;> simp
  target := Sum.elim (ends · true) (ends · false)

/-- The oriented edges, as edges with a direction. -/
def dartEquiv (E : Type*) : E × Bool ≃ E ⊕ E :=
  (Equiv.prodComm E Bool).trans ((Equiv.boolProdEquivSum E).trans (Equiv.sumComm E E))

variable {ends : E → Bool → V}

theorem target_dartEquiv (s : E × Bool) :
    (ofEnds ends).target (dartEquiv E s) = ends s.1 s.2 := by
  obtain ⟨e, _ | _⟩ := s <;> rfl

theorem reverse_dartEquiv (s : E × Bool) :
    (ofEnds ends).reverse (dartEquiv E s) = dartEquiv E (flipDart s) := by
  obtain ⟨e, _ | _⟩ := s <;> rfl

theorem source_dartEquiv (s : E × Bool) :
    (ofEnds ends).source (dartEquiv E s) = ends s.1 !s.2 := by
  rw [LinkGraph.source, reverse_dartEquiv, target_dartEquiv, flipDart_fst, flipDart_snd]

/-- The walks in the sense of the proofs are the edge paths. -/
theorem isEdgePath_map_dartEquiv {x y : V} {l : List (E × Bool)} :
    IsEdgePath (ofEnds ends) x (l.map (dartEquiv E)) y ↔ IsEdgeWalk ends x l y := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, IsEdgePath, source_dartEquiv, target_dartEquiv, ih, IsEdgeWalk.cons_iff]

/-- In a tree the reduced paths from one vertex to the two ends of an edge differ by this edge. -/
theorem reduced_step {L : Type*} {Γ : LinkGraph V L} (hΓ : IsTree Γ) {x : V} {f : L} {p q : List L}
    (hp : IsEdgePath Γ x p (Γ.source f)) (hpr : IsReduced Γ p)
    (hq : IsEdgePath Γ x q (Γ.target f)) (hqr : IsReduced Γ q) :
    q = p ++ [f] ∨ p = q ++ [Γ.reverse f] := by
  rcases List.eq_nil_or_concat p with rfl | ⟨p, g, rfl⟩
  · exact .inl (eq_of_isReduced (fun _ _ => hΓ.eq_nil) hq
      ((isEdgePath_append Γ).2 ⟨_, hp, rfl, rfl⟩) hqr (.singleton f))
  rw [List.concat_eq_append] at *
  by_cases hg : g = Γ.reverse f
  · subst hg
    obtain ⟨y, hp, hy, -⟩ := (isEdgePath_append Γ).1 hp
    rw [source_reverse] at hy
    subst hy
    exact .inr (congrArg (· ++ _)
      (eq_of_isReduced (fun _ _ => hΓ.eq_nil) hp hq hpr.left_of_append hqr))
  · refine .inl (eq_of_isReduced (fun _ _ => hΓ.eq_nil) hq
      ((isEdgePath_append Γ).2 ⟨_, hp, rfl, rfl⟩) hqr ?_)
    exact List.isChain_append.2 ⟨hpr, .singleton f, by
      simpa using fun h => hg (by rw [h, Γ.reverse_reverse])⟩

variable {G : Type*} [Group G] [MulAction G E] [MulAction G V]

/-- In a tree in the sense of the proofs, an oriented edge that starts where another one ends runs
along a different edge exactly when it is not the reverse of the other one. -/
theorem fst_ne_iff (F : EdgeForest E V) {s t : E × Bool}
    (h : F.ends t.1 (!t.2) = F.ends s.1 s.2) :
    s.1 ≠ t.1 ↔ dartEquiv E t ≠ (ofEnds F.ends).reverse (dartEquiv E s) := by
  rw [reverse_dartEquiv, (dartEquiv E).injective.ne_iff]
  refine not_congr ⟨fun hst => Prod.ext hst.symm ?_, fun hst => (congrArg Prod.fst hst).symm⟩
  have h₁ := congrArg (F.colour t.1) h
  rw [← hst, F.colour_self, F.colour_self] at h₁
  simp [← h₁]

/-- In a tree in the sense of the proofs the reduced paths repeat no edge at once. -/
theorem isReducedWalk_of_isReduced (F : EdgeForest E V) {x y : V} {l : List (E × Bool)}
    (hl : IsEdgeWalk F.ends x l y) (hr : IsReduced (ofEnds F.ends) (l.map (dartEquiv E))) :
    IsReducedWalk l := by
  induction l generalizing x with
  | nil => exact .nil
  | cons s l ih =>
    cases l with
    | nil => exact .singleton _
    | cons t l =>
      obtain ⟨hst, hr⟩ := List.isChain_cons_cons.1 hr
      exact List.isChain_cons_cons.2 ⟨(fst_ne_iff F hl.2.1).2 hst, ih hl.2 hr⟩

/-- A tree in the sense of the proofs is a tree with an action that is free on the edges, provided
that it has a vertex. -/
theorem isEdgeFreeTree [Nonempty V] (T : FreeTree G E V) : IsEdgeFreeTree G (ofEnds T.ends) where
  nonempty := inferInstance
  exists_isEdgePath x y := by
    obtain ⟨l, hl⟩ := T.connected x y
    exact ⟨_, isEdgePath_map_dartEquiv.2 hl⟩
  eq_nil {x p} hp hr := by
    obtain ⟨l, rfl⟩ := (List.map_surjective_iff.2 (dartEquiv E).surjective) p
    rw [isEdgePath_map_dartEquiv] at hp
    rw [T.eq_nil_of_nodup_closed hp
      (T.nodup_of_isReducedWalk hp (isReducedWalk_of_isReduced T.toEdgeForest hp hr)), List.map_nil]
  target_smul g e := by
    cases e <;> exact T.ends_smul g _ _
  reverse_smul g e := by
    cases e <;> rfl
  smul_ne_reverse g e := by
    cases e <;> simp [ofEnds]
  eq_one_of_smul_eq g e h := by
    cases e <;> exact T.free g _ (by simpa using h)

/-- The colourings of a tree in the sense of the proofs are determined by the ends of the edges. -/
theorem freeTree_ext {T T' : FreeTree G E V} (h : T.ends = T'.ends) : T = T' := by
  have key (e : E) {x y : V} {l : List (E × Bool)} (hl : IsEdgeWalk T.ends x l y)
      (hx : T.colour e x = T'.colour e x) : T.colour e y = T'.colour e y := by
    induction l generalizing x with
    | nil => exact (show x = y from hl) ▸ hx
    | cons s l ih =>
      refine ih hl.2 ?_
      by_cases hs : s.1 = e
      · rw [← hs, T.colour_self, h, T'.colour_self]
      · rw [T.colour_other e s.1 hs, hl.1, hx, ← hl.1, h, T'.colour_other e s.1 hs, Bool.not_not]
  have hc : T.colour = T'.colour := funext fun e => funext fun x => by
    obtain ⟨l, hl⟩ := T.connected (T.ends e true) x
    exact key e hl (by rw [T.colour_self, h, T'.colour_self])
  obtain ⟨⟨ends, colour, _, _⟩, _, _, _⟩ := T
  obtain ⟨⟨ends', colour', _, _⟩, _, _, _⟩ := T'
  cases h
  cases hc
  rfl

open Classical in
/-- Every tree with an action that is free on the edges is a tree in the sense of the proofs. -/
theorem exists_freeTree (h : IsEdgeFreeTree G (ofEnds ends)) :
    ∃ T : FreeTree G E V, T.ends = ends := by
  choose r hr _ using h.existsUnique
  exact ⟨{
    ends := ends
    colour := fun e x => decide (Sum.inr e ∉ r (ends e true) x)
    colour_self := fun e b => by
      cases b with
      | false =>
        rw [eq_of_isReduced (fun _ _ => h.eq_nil) (hr (ends e true) (ends e false)).1
          (q := [Sum.inr e]) ⟨rfl, rfl⟩ (hr _ _).2 (.singleton _)]
        simp
      | true =>
        rw [h.eq_nil (hr (ends e true) (ends e true)).1 (hr _ _).2]
        simp
    colour_other := fun e f hf b => by
      have hne (c : Bool) : Sum.inr e ≠ dartEquiv E (f, c) := by
        cases c
        · exact fun k => hf (Sum.inr_injective k).symm
        · exact Sum.inr_ne_inl
      have h₁ := hr (ends e true) (ends f !b)
      have h₂ := hr (ends e true) (ends f b)
      rcases reduced_step h.toIsTree (f := dartEquiv E (f, b))
        (by rw [source_dartEquiv]; exact h₁.1) h₁.2
        (by rw [target_dartEquiv]; exact h₂.1) h₂.2 with h₃ | h₃
      · simp [h₃, hne]
      · simp [h₃, hne, reverse_dartEquiv, flipDart]
    ends_smul := fun g e b => by
      cases b
      · exact h.target_smul g (Sum.inr e)
      · exact h.target_smul g (Sum.inl e)
    connected := fun x y => by
      obtain ⟨p, hp⟩ := h.exists_isEdgePath x y
      obtain ⟨l, rfl⟩ := (List.map_surjective_iff.2 (dartEquiv E).surjective) p
      exact ⟨l, isEdgePath_map_dartEquiv.1 hp⟩
    free := fun g e he => h.eq_one_of_smul_eq g (Sum.inl e) (congrArg Sum.inl he) }, rfl⟩

/-- The trees in the sense of the proofs, on a non-empty set of vertices, are the trees with an
action that is free on the edges. -/
noncomputable def freeTreeEquiv [Nonempty V] :
    FreeTree G E V ≃ {ends : E → Bool → V // IsEdgeFreeTree G (ofEnds ends)} :=
  .ofBijective (fun T => ⟨T.ends, isEdgeFreeTree T⟩)
    ⟨fun _ _ h => freeTree_ext (congrArg Subtype.val h), fun ends => by
      obtain ⟨T, hT⟩ := exists_freeTree ends.2
      exact ⟨T, Subtype.ext hT⟩⟩

end Published2.Links.Graph
