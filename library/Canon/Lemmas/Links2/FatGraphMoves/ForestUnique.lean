/-
The contraction of a forest of a fat graph is unique.
-/
import Canon.Published2.FatGraphMoves.Collapse
import Canon.Published2.Graph.Iso

/-!
# The contraction of a forest is unique

A map of fat graphs that contracts the trees of a forest may subdivide the other edges.  If it
subdivides none, its target is determined by the forest up to isomorphism.

## Main results

* `Published2.FatGraphMoves.IsForestCollapse.existsUnique_iso`: two fat graphs that result from a
  fat graph by contracting the same forest are isomorphic, by exactly one isomorphism that respects
  the two maps.
-/

namespace Published2.FatGraphMoves.IsForestCollapse

variable {V L W K W' K' : Type*} {Γ : FatGraph V L} {Δ : FatGraph W K} {Δ' : FatGraph W' K'}
  {f : GraphMap Γ.toLinkGraph Δ.toLinkGraph} {f' : GraphMap Γ.toLinkGraph Δ'.toLinkGraph}
  {S : Set L} {i : L} {k : K} {x y : V}

/-- An edge off the forest goes to one edge if no edge is subdivided. -/
theorem exists_onEdge_eq (h : IsForestCollapse f S) (hl : ∀ i, (f.onEdge i).length ≤ 1)
    (hi : i ∉ S) : ∃ k, f.onEdge i = [k] := by
  have h0 : f.onEdge i ≠ [] := fun e => hi ((h.2.1 i).1 e)
  exact List.length_eq_one_iff.1 (le_antisymm (hl i) (List.length_pos_iff.2 h0))

/-- Every edge of the target is the image of exactly one edge if no edge is subdivided. -/
theorem existsUnique_onEdge_eq (h : IsForestCollapse f S) (hl : ∀ i, (f.onEdge i).length ≤ 1)
    (k : K) : ∃! i, f.onEdge i = [k] := by
  obtain ⟨⟨i, n⟩, hin, huniq⟩ := h.2.2.1 k
  have key : ∀ j m, (f.onEdge j)[m]? = some k → f.onEdge j = [k] := fun j m hm => by
    have hlt := (List.getElem?_eq_some_iff.1 hm).1
    have h1 := hl j
    obtain ⟨k', hk'⟩ := List.length_eq_one_iff.1 (show (f.onEdge j).length = 1 by omega)
    obtain rfl : m = 0 := by omega
    rw [hk'] at hm ⊢
    simpa using hm
  exact ⟨i, key i n hin, fun j hj =>
    congrArg Prod.fst (huniq (j, 0) (by simp [hj]))⟩

/-- An edge that goes to one edge is not in the forest. -/
theorem notMem_of_onEdge_eq (h : IsForestCollapse f S) (hi : f.onEdge i = [k]) : i ∉ S := fun e =>
  List.cons_ne_nil _ _ (hi.symm.trans ((h.2.1 i).2 e))

/-- Two vertices have the same image exactly if one tree of the forest contains both. -/
theorem onVertex_eq_iff (h : IsForestCollapse f S) :
    f.onVertex x = f.onVertex y ↔ y ∈ component Γ.toLinkGraph S x := by
  refine ⟨h.2.2.2.2.1 x y, ?_⟩
  rintro ⟨p, hp, hS⟩
  induction p generalizing x with
  | nil => exact congrArg _ hp
  | cons e p ih =>
    have he := f.isEdgePath_onEdge e
    rw [(h.2.1 e).2 (hS e List.mem_cons_self)] at he
    exact (congrArg _ hp.1.symm).trans
      (Eq.trans he (ih hp.2 fun e' he' => hS e' (List.mem_cons_of_mem _ he')))

/-- Every vertex of the target is the image of a vertex if no edge is subdivided. -/
theorem surjective_onVertex (h : IsForestCollapse f S) (hl : ∀ i, (f.onEdge i).length ≤ 1) :
    Function.Surjective f.onVertex := fun w => (h.2.2.2.1 w).2 fun i => by
  rw [List.eq_nil_of_length_eq_zero (l := (f.onEdge i).dropLast)
    (by rw [List.length_dropLast]; have := hl i; omega)]
  exact List.not_mem_nil

/-- The first edge off the forest on the boundary walk after an edge off the forest. -/
theorem exists_next (hi : i ∉ S) :
    ∃ n, (∀ m < n, Γ.facePerm^[m + 1] i ∈ S) ∧ Γ.facePerm^[n + 1] i ∉ S := by
  have := Γ.finite_links
  classical
  have hex : ∃ n, Γ.facePerm^[n + 1] i ∉ S := by
    obtain ⟨n, hn, hi'⟩ := Function.Injective.mem_periodicPts Γ.facePerm.injective i
    refine ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hn]
    exact (show Γ.facePerm^[n] i = i from hi').symm ▸ hi
  exact ⟨Nat.find hex, fun m hm => not_not.1 (Nat.find_min hex hm), Nat.find_spec hex⟩

/-- The boundary walk of the target is the one of the source without the edges of the forest. -/
theorem onEdge_iterate_eq (h : IsForestCollapse f S) (hl : ∀ i, (f.onEdge i).length ≤ 1) {n : ℕ}
    (hi : f.onEdge i = [k]) (hn : ∀ m < n, Γ.facePerm^[m + 1] i ∈ S)
    (hn' : Γ.facePerm^[n + 1] i ∉ S) : f.onEdge (Γ.facePerm^[n + 1] i) = [Δ.facePerm k] := by
  obtain ⟨k', hk'⟩ := h.exists_onEdge_eq hl hn'
  have key : ∀ (m : ℕ) (j : L), (∀ l < m, Γ.facePerm^[l] j ∈ S) →
      f.mapPath (List.iterate Γ.facePerm j (m + 1)) = f.onEdge (Γ.facePerm^[m] j) := by
    intro m
    induction m with
    | zero => intro j _; simp [GraphMap.mapPath, List.iterate]
    | succ m ih =>
      intro j hj
      have h0 := (h.2.1 j).2 (hj 0 m.succ_pos)
      have := ih (Γ.facePerm j) fun l hl => hj (l + 1) (Nat.succ_lt_succ hl)
      rw [List.iterate, GraphMap.mapPath, List.flatMap_cons, h0, List.nil_append]
      exact this
  have hc := h.2.2.2.2.2 i (n + 2)
  rw [List.iterate, GraphMap.mapPath, List.flatMap_cons, hi] at hc
  have h2 := key n (Γ.facePerm i) hn
  rw [GraphMap.mapPath] at h2
  rw [h2] at hc
  change ([k] ++ f.onEdge (Γ.facePerm^[n + 1] i)).IsChain _ at hc
  rw [hk'] at hc ⊢
  rw [(List.isChain_cons_cons.1 hc).1]

/-- The edges off the forest are the edges of the target if no edge is subdivided. -/
noncomputable def edgeEquiv (h : IsForestCollapse f S) (hl : ∀ i, (f.onEdge i).length ≤ 1) :
    {i // i ∉ S} ≃ K :=
  .ofBijective (fun i => (h.exists_onEdge_eq hl i.2).choose) ⟨fun i j e =>
    Subtype.ext ((h.existsUnique_onEdge_eq hl _).unique (h.exists_onEdge_eq hl i.2).choose_spec
      ((h.exists_onEdge_eq hl j.2).choose_spec.trans (congrArg (fun k => [k]) e.symm))),
    fun k => by
      obtain ⟨i, hi, -⟩ := h.existsUnique_onEdge_eq hl k
      have hS := h.notMem_of_onEdge_eq hi
      exact ⟨⟨i, hS⟩, List.singleton_injective
        ((h.exists_onEdge_eq hl hS).choose_spec.symm.trans hi)⟩⟩

/-- The edge to which an edge off the forest goes. -/
theorem onEdge_eq (h : IsForestCollapse f S) (hl : ∀ i, (f.onEdge i).length ≤ 1)
    (i : {i // i ∉ S}) : f.onEdge i = [h.edgeEquiv hl i] :=
  (h.exists_onEdge_eq hl i.2).choose_spec

/-- The edge to which the reverse of an edge goes. -/
theorem onEdge_reverse_eq (hi : f.onEdge i = [k]) : f.onEdge (Γ.reverse i) = [Δ.reverse k] := by
  rw [f.onEdge_reverse, hi]
  rfl

/-- The end of the edge to which an edge goes. -/
theorem target_eq (hi : f.onEdge i = [k]) : Δ.target k = f.onVertex (Γ.target i) := by
  have h := f.isEdgePath_onEdge i
  rw [hi] at h
  exact h.2

/-- **The contraction of a forest is unique.**  Let two maps of fat graphs contract the same forest
of a fat graph and subdivide no edge.  Then exactly one isomorphism of their targets respects the
maps. -/
theorem existsUnique_iso (h : IsForestCollapse f S) (h' : IsForestCollapse f' S)
    (hl : ∀ i, (f.onEdge i).length ≤ 1) (hl' : ∀ i, (f'.onEdge i).length ≤ 1) :
    ∃! φ : FatGraph.Iso Δ Δ', (∀ x, φ.onVertex (f.onVertex x) = f'.onVertex x) ∧
      ∀ i, (f.onEdge i).map φ.onEdge = f'.onEdge i := by
  have hs := h.surjective_onVertex hl
  have hs' := h'.surjective_onVertex hl'
  let v : W ≃ W' := (Setoid.quotientKerEquivOfSurjective f.onVertex hs).symm.trans
    ((Quotient.congrRight fun x y => h.onVertex_eq_iff.trans h'.onVertex_eq_iff.symm).trans
      (Setoid.quotientKerEquivOfSurjective f'.onVertex hs'))
  have hv : ∀ x, v (f.onVertex x) = f'.onVertex x := fun x => by
    have : (Setoid.quotientKerEquivOfSurjective f.onVertex hs).symm (f.onVertex x) =
        Quotient.mk _ x := (Equiv.symm_apply_eq _).2 rfl
    simp only [v, Equiv.trans_apply, this]
    rfl
  let e : K ≃ K' := (h.edgeEquiv hl).symm.trans (h'.edgeEquiv hl')
  have he : ∀ (i : L) (k : K), f.onEdge i = [k] → f'.onEdge i = [e k] := fun i k hi => by
    have h1 := h.onEdge_eq hl ⟨i, h.notMem_of_onEdge_eq hi⟩
    have h2 : (h.edgeEquiv hl).symm k = ⟨i, h.notMem_of_onEdge_eq hi⟩ :=
      (Equiv.symm_apply_eq _).2 (List.singleton_injective (hi.symm.trans h1))
    simp only [e, Equiv.trans_apply, h2]
    exact h'.onEdge_eq hl' ⟨i, h.notMem_of_onEdge_eq hi⟩
  have hmap : ∀ i, (f.onEdge i).map e = f'.onEdge i := fun i => by
    by_cases hi : i ∈ S
    · rw [(h.2.1 i).2 hi, (h'.2.1 i).2 hi, List.map_nil]
    · obtain ⟨k, hk⟩ := h.exists_onEdge_eq hl hi
      rw [he i k hk, hk, List.map_singleton]
  have hface : ∀ k, e (Δ.facePerm k) = Δ'.facePerm (e k) := fun k => by
    obtain ⟨i, hi, -⟩ := h.existsUnique_onEdge_eq hl k
    obtain ⟨n, hn, hn'⟩ := exists_next (Γ := Γ) (h.notMem_of_onEdge_eq hi)
    exact List.singleton_injective ((he _ _ (h.onEdge_iterate_eq hl hi hn hn')).symm.trans
      (h'.onEdge_iterate_eq hl' (he i k hi) hn hn'))
  have hrev : ∀ k, e (Δ.reverse k) = Δ'.reverse (e k) := fun k => by
    obtain ⟨i, hi, -⟩ := h.existsUnique_onEdge_eq hl k
    exact List.singleton_injective ((he _ _ (onEdge_reverse_eq hi)).symm.trans
      (onEdge_reverse_eq (he i k hi)))
  refine ⟨{ onVertex := v, onEdge := e, onEdge_reverse := hrev, target_onEdge := fun k => ?_
            onEdge_next := fun k => ?_ }, ⟨hv, hmap⟩, ?_⟩
  · obtain ⟨i, hi, -⟩ := h.existsUnique_onEdge_eq hl k
    rw [target_eq hi, hv, target_eq (he i k hi)]
  · have h1 := hface k
    have h2 : ∀ k, Δ.next k = Δ.reverse (Δ.facePerm k) := fun k => (Δ.reverse_reverse _).symm
    have h3 : ∀ k, Δ'.next k = Δ'.reverse (Δ'.facePerm k) := fun k => (Δ'.reverse_reverse _).symm
    rw [h2, h3, hrev, h1]
  · rintro ⟨⟨v', e', _, _⟩, _⟩ ⟨hv', hmap'⟩
    obtain rfl : v' = v := Equiv.ext fun w => by
      obtain ⟨x, rfl⟩ := hs w
      exact (hv' x).trans (hv x).symm
    obtain rfl : e' = e := Equiv.ext fun k => by
      obtain ⟨i, hi, -⟩ := h.existsUnique_onEdge_eq hl k
      have h1 := (hmap' i).trans (hmap i).symm
      rw [hi] at h1
      exact List.singleton_injective h1
    rfl

end Published2.FatGraphMoves.IsForestCollapse
