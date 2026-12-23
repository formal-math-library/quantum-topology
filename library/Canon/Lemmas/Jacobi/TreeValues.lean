import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.TreeWord
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.CycleDiagrams

/-!
# Tree tensors of small diagrams

The chord between two sites and the tripod on three sites are trees; their tree tensors are
`a_i ⊗ a_j + a_j ⊗ a_i` and `a_i ⊗ ⁅a_l, a_j⁆ + a_j ⊗ ⁅a_i, a_l⁆ + a_l ⊗ ⁅a_j, a_i⁆`. The tree
with two trivalent vertices and four legs (`strandHTree`) is a tree in which the words are
nested brackets. The empty diagram and two disjoint struts are not trees; the lollipop and the
double edge have cycles. A function to `ℕ` that decreases along the steps of the walks that do
not turn back excludes cycles, and a function on the vertices that is constant along the edges
separates the components of a graph.
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- A function to `ℕ` that decreases along every step of a walk that does not turn back excludes
cycles. -/
theorem not_hasCycle_of_rank {D : Diagram V L} (r : HalfEdge V L → ℕ)
    (hr : ∀ x y, D.Step x y → r y < r x) : ¬ D.HasCycle := by
  rintro ⟨x, hx⟩
  have key : ∀ a b, Relation.TransGen D.Step a b → r b < r a := by
    intro a b hab
    induction hab with
    | single h => exact hr _ _ h
    | tail _ h ih => exact (hr _ _ h).trans ih
  exact lt_irrefl _ (key x x hx)

/-- A graph without trivalent vertices has no cycle. -/
theorem not_hasCycle_of_isEmpty [IsEmpty V] (D : Diagram V L) : ¬ D.HasCycle := by
  refine not_hasCycle_of_rank (fun _ => 0) ?_
  rintro x (⟨v, -⟩ | l) ⟨h1, h2⟩
  · exact isEmptyElim v
  · rcases hp : D.pair x with ⟨v, -⟩ | l'
    · exact isEmptyElim v
    · rw [hp] at h1 h2
      exact absurd (congrArg Sum.inr (Sum.inr.inj h1)) h2

/-- A function on the vertices that takes the same value at the two ends of every edge takes the
same value on linked vertices. -/
theorem Linked.apply_eq {D : Diagram V L} {α : Type*} (f : V ⊕ L → α)
    (hf : ∀ x, f (vertexOf (D.pair x)) = f (vertexOf x)) {a b : V ⊕ L} (h : D.Linked a b) :
    f a = f b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl⟩ := hbc
    rw [ih, hf]

/-- A graph is connected when every vertex is linked to one of them. -/
theorem connected_of_linked {D : Diagram V L} (a : V ⊕ L) (h : ∀ b, D.Linked b a) :
    D.Connected :=
  ⟨⟨a⟩, fun b c => (h b).trans (h c).symm⟩

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- A diagram without vertices is not a tree. -/
theorem not_isTree_of_isEmpty (D : TangleDiagram S) [IsEmpty D.V] [IsEmpty D.L] : ¬ D.IsTree :=
  fun h => (isEmpty_sum.mpr ⟨inferInstance, inferInstance⟩ : IsEmpty (D.V ⊕ D.L)).elim
    h.1.1.some

end TangleDiagram

namespace SmallDiagram

open TangleDiagram Diagram

variable {S : Type} [DecidableEq S]

/-- The leg `0` of a chord lies at its first site. -/
theorem strandChord_site_zero (a b : S) : (strandChord a b).site (0 : Fin 2) = a := by
  refine site_eq_of_mem (strandChord a b) ?_
  change (0 : Fin 2) ∈ (if a = a then [0] else []) ++ (if a = b then [1] else [])
  rw [if_pos rfl]
  exact List.mem_append_left _ (List.mem_singleton.mpr rfl)

/-- The leg `1` of a chord lies at its second site. -/
theorem strandChord_site_one (a b : S) : (strandChord a b).site (1 : Fin 2) = b := by
  refine site_eq_of_mem (strandChord a b) ?_
  change (1 : Fin 2) ∈ (if b = a then [0] else []) ++ (if b = b then [1] else [])
  rw [if_pos rfl]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- A chord is a tree. -/
theorem strandChord_isTree (a b : S) : (strandChord a b).IsTree := by
  refine ⟨connected_of_linked (Sum.inr (0 : Fin 2)) ?_, not_hasCycle_of_isEmpty (V := Empty) _⟩
  rintro (v | l)
  · exact v.elim
  · have h : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
    rcases h l with rfl | rfl
    · exact Linked.refl _ _
    · exact Linked.symm (Relation.ReflTransGen.single ⟨Sum.inr (0 : Fin 2), rfl, rfl⟩)

/-- The tree tensor of the chord between the sites `a` and `b` is `a ⊗ b + b ⊗ a`. -/
theorem strandChord_treeTensor (R : Type*) [CommRing R] (a b : S) :
    (strandChord a b).treeTensor R =
      Finsupp.single a (1 : R) ⊗ₜ[R] FreeLieAlgebra.of R b +
        Finsupp.single b (1 : R) ⊗ₜ[R] FreeLieAlgebra.of R a := by
  have h0 : (strandChord a b).graph.pair (Sum.inr (0 : Fin 2)) = Sum.inr (1 : Fin 2) := rfl
  have h1 : (strandChord a b).graph.pair (Sum.inr (1 : Fin 2)) = Sum.inr (0 : Fin 2) := rfl
  have e : (strandChord a b).treeTensor R = ∑ l : Fin 2,
      Finsupp.single ((strandChord a b).site l) (1 : R) ⊗ₜ[R]
        (strandChord a b).graph.word R (strandChord a b).site (Sum.inr l) := rfl
  rw [e, Fin.sum_univ_two, word_of_pair_eq_inr _ _ h0, word_of_pair_eq_inr _ _ h1,
    strandChord_site_zero, strandChord_site_one]

/-- The leg `0` of a tripod lies at its first site. -/
theorem strandTripod_site_zero (a b c : S) : (strandTripod a b c).site (0 : Fin 3) = a := by
  refine site_eq_of_mem (strandTripod a b c) ?_
  change (0 : Fin 3) ∈ (if a = a then [0] else []) ++ ((if a = b then [1] else []) ++
    (if a = c then [2] else []))
  rw [if_pos rfl]
  exact List.mem_append_left _ (List.mem_singleton.mpr rfl)

/-- The leg `1` of a tripod lies at its second site. -/
theorem strandTripod_site_one (a b c : S) : (strandTripod a b c).site (1 : Fin 3) = b := by
  refine site_eq_of_mem (strandTripod a b c) ?_
  change (1 : Fin 3) ∈ (if b = a then [0] else []) ++ ((if b = b then [1] else []) ++
    (if b = c then [2] else []))
  rw [if_pos rfl]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))

/-- The leg `2` of a tripod lies at its third site. -/
theorem strandTripod_site_two (a b c : S) : (strandTripod a b c).site (2 : Fin 3) = c := by
  refine site_eq_of_mem (strandTripod a b c) ?_
  change (2 : Fin 3) ∈ (if c = a then [0] else []) ++ ((if c = b then [1] else []) ++
    (if c = c then [2] else []))
  rw [if_pos rfl]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

/-- A tripod is a tree. -/
theorem strandTripod_isTree (a b c : S) : (strandTripod a b c).IsTree := by
  refine ⟨connected_of_linked (Sum.inl ()) ?_, ?_⟩
  · rintro (v | l)
    · exact Linked.refl _ _
    · exact Relation.ReflTransGen.single ⟨Sum.inr l, rfl, rfl⟩
  · refine not_hasCycle_of_rank (fun x => Sum.elim (fun _ => 0) (fun _ => 1) x) ?_
    rintro (⟨v, i⟩ | l) (⟨w, j⟩ | l') ⟨h1, h2⟩
    · exact absurd h1 Sum.inl_ne_inr
    · have h3 : l' = i := Sum.inr.inj h1
      exact absurd (by rw [h3]; rfl) h2
    · exact Nat.zero_lt_one
    · exact absurd h1 Sum.inr_ne_inl

/-- The tree tensor of the tripod whose legs in the slots `0, 1, 2` lie at the sites `a, b, c`:
every leg sees the bracket of the next-but-one and of the next leg. -/
theorem strandTripod_treeTensor (R : Type*) [CommRing R] (a b c : S) :
    (strandTripod a b c).treeTensor R =
      Finsupp.single a (1 : R) ⊗ₜ[R] ⁅FreeLieAlgebra.of R c, FreeLieAlgebra.of R b⁆ +
        Finsupp.single b (1 : R) ⊗ₜ[R] ⁅FreeLieAlgebra.of R a, FreeLieAlgebra.of R c⁆ +
          Finsupp.single c (1 : R) ⊗ₜ[R] ⁅FreeLieAlgebra.of R b, FreeLieAlgebra.of R a⁆ := by
  have hn := (strandTripod_isTree a b c).2
  have hl : ∀ l : Fin 3, (strandTripod a b c).graph.pair (Sum.inr l) = Sum.inl ((), l) :=
    fun _ => rfl
  have hv : ∀ i : Fin 3, (strandTripod a b c).graph.pair (Sum.inl ((), i)) = Sum.inr i :=
    fun _ => rfl
  have hw : ∀ i : Fin 3, (strandTripod a b c).graph.word R (strandTripod a b c).site
      (Sum.inl ((), i)) = FreeLieAlgebra.of R ((strandTripod a b c).site i) :=
    fun i => word_of_pair_eq_inr _ _ (hv i)
  have e : (strandTripod a b c).treeTensor R = ∑ l : Fin 3,
      Finsupp.single ((strandTripod a b c).site l) (1 : R) ⊗ₜ[R]
        (strandTripod a b c).graph.word R (strandTripod a b c).site (Sum.inr l) := rfl
  rw [e, Fin.sum_univ_three, word_of_pair_eq_inl hn _ (hl 0), word_of_pair_eq_inl hn _ (hl 1),
    word_of_pair_eq_inl hn _ (hl 2)]
  simp only [hw, zero_add, Fin.reduceAdd]
  rw [strandTripod_site_zero, strandTripod_site_one, strandTripod_site_two]

/-- The graph of the tree with two trivalent vertices and four legs: the slots `0` of the two
vertices are joined, the slots `1` and `2` of the vertex `0` are joined to the legs `0` and `1`,
and the slots `1` and `2` of the vertex `1` to the legs `2` and `3`. -/
def hTreeGraph : Diagram (Fin 2) (Fin 4) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 0)
    * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 1) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 2)
    * Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- The tree with two trivalent vertices and four legs at the sites `a, b, c, d`: an edge joins
the two vertices, the first vertex carries the legs at `a` and `b`, the second one the legs at
`c` and `d`, in the cyclic orders edge, `a`, `b` and edge, `c`, `d`. -/
def strandHTree (a b c d : S) : TangleDiagram S where
  V := Fin 2
  L := Fin 4
  graph := hTreeGraph
  legs s := (if s = a then [0] else []) ++ ((if s = b then [1] else []) ++
    ((if s = c then [2] else []) ++ (if s = d then [3] else [])))
  legs_nodup s := by split_ifs <;> decide
  legs_disjoint s t hst := by
    intro x hx hx'
    fin_cases x
    · have h1 : s = a := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = a := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = b := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = b := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = c := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = c := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
    · have h1 : s = d := by
        by_contra h
        split_ifs at hx <;> simp_all
      have h2 : t = d := by
        by_contra h
        split_ifs at hx' <;> simp_all
      exact hst (h1.trans h2.symm)
  legs_cover l := by
    fin_cases l
    · exact ⟨a, by simp⟩
    · exact ⟨b, by simp⟩
    · exact ⟨c, by simp⟩
    · exact ⟨d, by simp⟩
  linked_leg v := by
    fin_cases v
    · exact ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (0, 1), rfl, by decide⟩⟩
    · exact ⟨2, Relation.ReflTransGen.single ⟨Sum.inl (1, 1), rfl, by decide⟩⟩

/-- The graph of the tree with two trivalent vertices is connected and has no cycle. -/
theorem hTreeGraph_connected_and_not_hasCycle : hTreeGraph.Connected ∧ ¬ hTreeGraph.HasCycle := by
  constructor
  · have h10 : hTreeGraph.Linked (Sum.inl 1) (Sum.inl 0) :=
      Linked.symm (Relation.ReflTransGen.single ⟨Sum.inl (0, 0), by decide, by decide⟩)
    refine connected_of_linked (Sum.inl 0) ?_
    have hv : ∀ v : Fin 2, hTreeGraph.Linked (Sum.inl v) (Sum.inl 0) := by
      intro v
      fin_cases v
      · exact Linked.refl _ _
      · exact h10
    rintro (v | l)
    · exact hv v
    · fin_cases l
      · exact Relation.ReflTransGen.single ⟨Sum.inr 0, by decide, by decide⟩
      · exact Relation.ReflTransGen.single ⟨Sum.inr 1, by decide, by decide⟩
      · exact Linked.trans (Relation.ReflTransGen.single ⟨Sum.inr 2, by decide, by decide⟩) h10
      · exact Linked.trans (Relation.ReflTransGen.single ⟨Sum.inr 3, by decide, by decide⟩) h10
  · have hr : ∀ x y : HalfEdge (Fin 2) (Fin 4), vertexOf y = vertexOf (hTreeGraph.pair x) →
        y ≠ hTreeGraph.pair x →
        Sum.elim (fun p : Fin 2 × Fin 3 => if p.2 = 0 then 1 else 0) (fun _ : Fin 4 => 2) y <
          Sum.elim (fun p : Fin 2 × Fin 3 => if p.2 = 0 then 1 else 0) (fun _ : Fin 4 => 2) x := by
      decide
    exact not_hasCycle_of_rank _ fun x y h => hr x y h.1 h.2

/-- The words of the tree with two trivalent vertices seen from its four legs, for a colouring
`c` of the legs: nested brackets of the three other colours. -/
theorem hTreeGraph_word (R : Type*) [CommRing R] {X : Type*} (c : Fin 4 → X) :
    hTreeGraph.word R c (Sum.inr 0) =
        ⁅⁅FreeLieAlgebra.of R (c 3), FreeLieAlgebra.of R (c 2)⁆, FreeLieAlgebra.of R (c 1)⁆ ∧
      hTreeGraph.word R c (Sum.inr 1) =
        ⁅FreeLieAlgebra.of R (c 0), ⁅FreeLieAlgebra.of R (c 3), FreeLieAlgebra.of R (c 2)⁆⁆ ∧
      hTreeGraph.word R c (Sum.inr 2) =
        ⁅⁅FreeLieAlgebra.of R (c 1), FreeLieAlgebra.of R (c 0)⁆, FreeLieAlgebra.of R (c 3)⁆ ∧
      hTreeGraph.word R c (Sum.inr 3) =
        ⁅FreeLieAlgebra.of R (c 2), ⁅FreeLieAlgebra.of R (c 1), FreeLieAlgebra.of R (c 0)⁆⁆ := by
  have hn := hTreeGraph_connected_and_not_hasCycle.2
  have p0 : hTreeGraph.pair (Sum.inr 0) = Sum.inl (0, 1) := by decide
  have p1 : hTreeGraph.pair (Sum.inr 1) = Sum.inl (0, 2) := by decide
  have p2 : hTreeGraph.pair (Sum.inr 2) = Sum.inl (1, 1) := by decide
  have p3 : hTreeGraph.pair (Sum.inr 3) = Sum.inl (1, 2) := by decide
  have q0 : hTreeGraph.pair (Sum.inl (0, 0)) = Sum.inl (1, 0) := by decide
  have q1 : hTreeGraph.pair (Sum.inl (1, 0)) = Sum.inl (0, 0) := by decide
  have r01 : hTreeGraph.pair (Sum.inl (0, 1)) = Sum.inr 0 := by decide
  have r02 : hTreeGraph.pair (Sum.inl (0, 2)) = Sum.inr 1 := by decide
  have r11 : hTreeGraph.pair (Sum.inl (1, 1)) = Sum.inr 2 := by decide
  have r12 : hTreeGraph.pair (Sum.inl (1, 2)) = Sum.inr 3 := by decide
  have w01 := word_of_pair_eq_inr (R := R) hTreeGraph c r01
  have w02 := word_of_pair_eq_inr (R := R) hTreeGraph c r02
  have w11 := word_of_pair_eq_inr (R := R) hTreeGraph c r11
  have w12 := word_of_pair_eq_inr (R := R) hTreeGraph c r12
  have w00 := word_of_pair_eq_inl (R := R) hn c q1
  have w10 := word_of_pair_eq_inl (R := R) hn c q0
  simp only [zero_add] at w00 w10
  rw [w01, w02] at w00
  rw [w11, w12] at w10
  have v0 := word_of_pair_eq_inl (R := R) hn c p0
  have v1 := word_of_pair_eq_inl (R := R) hn c p1
  have v2 := word_of_pair_eq_inl (R := R) hn c p2
  have v3 := word_of_pair_eq_inl (R := R) hn c p3
  simp only [Fin.reduceAdd] at v0 v1 v2 v3
  rw [w10, w02] at v0
  rw [w01, w10] at v1
  rw [w00, w12] at v2
  rw [w11, w00] at v3
  exact ⟨v0, v1, v2, v3⟩

/-- The tree with two trivalent vertices and four legs is a tree. -/
theorem strandHTree_isTree (a b c d : S) : (strandHTree a b c d).IsTree :=
  hTreeGraph_connected_and_not_hasCycle

/-- The tree tensor of the tree with two trivalent vertices whose first vertex carries the legs
at `a, b` and whose second vertex carries the legs at `c, d`. -/
theorem strandHTree_treeTensor (R : Type*) [CommRing R] (a b c d : S) :
    (strandHTree a b c d).treeTensor R =
      Finsupp.single a (1 : R) ⊗ₜ[R]
          ⁅⁅FreeLieAlgebra.of R d, FreeLieAlgebra.of R c⁆, FreeLieAlgebra.of R b⁆ +
        Finsupp.single b (1 : R) ⊗ₜ[R]
          ⁅FreeLieAlgebra.of R a, ⁅FreeLieAlgebra.of R d, FreeLieAlgebra.of R c⁆⁆ +
        Finsupp.single c (1 : R) ⊗ₜ[R]
          ⁅⁅FreeLieAlgebra.of R b, FreeLieAlgebra.of R a⁆, FreeLieAlgebra.of R d⁆ +
        Finsupp.single d (1 : R) ⊗ₜ[R]
          ⁅FreeLieAlgebra.of R c, ⁅FreeLieAlgebra.of R b, FreeLieAlgebra.of R a⁆⁆ := by
  have s0 : (strandHTree a b c d).site (0 : Fin 4) = a := by
    refine site_eq_of_mem (strandHTree a b c d) ?_
    change (0 : Fin 4) ∈ (if a = a then [0] else []) ++ ((if a = b then [1] else []) ++
      ((if a = c then [2] else []) ++ (if a = d then [3] else [])))
    rw [if_pos rfl]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  have s1 : (strandHTree a b c d).site (1 : Fin 4) = b := by
    refine site_eq_of_mem (strandHTree a b c d) ?_
    change (1 : Fin 4) ∈ (if b = a then [0] else []) ++ ((if b = b then [1] else []) ++
      ((if b = c then [2] else []) ++ (if b = d then [3] else [])))
    rw [if_pos rfl]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
  have s2 : (strandHTree a b c d).site (2 : Fin 4) = c := by
    refine site_eq_of_mem (strandHTree a b c d) ?_
    change (2 : Fin 4) ∈ (if c = a then [0] else []) ++ ((if c = b then [1] else []) ++
      ((if c = c then [2] else []) ++ (if c = d then [3] else [])))
    rw [if_pos rfl]
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_singleton.mpr rfl)))
  have s3 : (strandHTree a b c d).site (3 : Fin 4) = d := by
    refine site_eq_of_mem (strandHTree a b c d) ?_
    change (3 : Fin 4) ∈ (if d = a then [0] else []) ++ ((if d = b then [1] else []) ++
      ((if d = c then [2] else []) ++ (if d = d then [3] else [])))
    rw [if_pos rfl]
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
  obtain ⟨w0, w1, w2, w3⟩ := hTreeGraph_word R (strandHTree a b c d).site
  have e : (strandHTree a b c d).treeTensor R = ∑ l : Fin 4,
      Finsupp.single ((strandHTree a b c d).site l) (1 : R) ⊗ₜ[R]
        hTreeGraph.word R (strandHTree a b c d).site (Sum.inr l) := rfl
  rw [e, Fin.sum_univ_four, w0, w1, w2, w3, s0, s1, s2, s3]

/-- The lollipop has a cycle: its loop. -/
theorem lollipop_hasCycle (a : S) : (lollipop a).graph.HasCycle :=
  show lollipopGraph.HasCycle from
    ⟨Sum.inl ((), 0), Relation.TransGen.single ⟨by decide, by decide⟩⟩

/-- The double edge has a cycle: its two parallel edges. -/
theorem doubleEdge_hasCycle (a b : S) : (doubleEdge a b).graph.HasCycle :=
  show doubleEdgeGraph.HasCycle from
    ⟨Sum.inl (0, 0), Relation.TransGen.head (b := Sum.inl (1, 1)) ⟨by decide, by decide⟩
      (Relation.TransGen.single ⟨by decide, by decide⟩)⟩

/-- Two disjoint struts are not a tree: the legs `0` and `1` lie in different components. -/
theorem not_isTree_twoStruts : ¬ twoStruts.IsTree := by
  intro h
  have hf : ∀ x : HalfEdge Empty (Fin 4),
      Sum.elim (fun _ : Empty => true) (fun l : Fin 4 => decide (l = 0 ∨ l = 2))
          (vertexOf (twoStruts.graph.pair x)) =
        Sum.elim (fun _ : Empty => true) (fun l : Fin 4 => decide (l = 0 ∨ l = 2))
          (vertexOf x) := by
    rintro (⟨v, -⟩ | l)
    · exact v.elim
    · revert l
      decide
  have h01 := Linked.apply_eq (D := twoStruts.graph) _ hf
    (h.1.2 (Sum.inr (0 : Fin 4)) (Sum.inr (1 : Fin 4)))
  exact absurd h01 (by decide)

end SmallDiagram

end Jacobi

end
