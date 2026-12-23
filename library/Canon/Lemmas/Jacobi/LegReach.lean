import Canon.Jacobi.TangleDiagram
import Canon.Lemmas.Jacobi.Linked

/-!
# Deciding whether a vertex of a uni-trivalent graph is joined to a leg

The relation `Jacobi.Diagram.Linked` is the reflexive and transitive closure of adjacency, which
cannot be evaluated as it stands. For a finite graph this file computes, by a breadth-first
search from the legs, the set of the vertices that are joined to some leg, and so makes the
statement that a vertex lies in a component with a leg decidable.

## Main definitions

* `Jacobi.Diagram.legReach D n`: the vertices joined to a leg by a chain of at most `n` edges.
* `Jacobi.Diagram.decidableLinkedLeg`: whether a vertex is joined to some leg can be decided.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

/-- One step of the search: the vertices in `s` together with the vertices that an edge joins to
a vertex in `s`. -/
def legStep (D : Diagram V L) (s : Finset (V ⊕ L)) : Finset (V ⊕ L) :=
  Finset.univ.filter fun a =>
    a ∈ s ∨ ∃ x : HalfEdge V L, vertexOf x = a ∧ vertexOf (D.pair x) ∈ s

/-- The vertices, trivalent or univalent, that are joined to some leg by a chain of at most `n`
edges. -/
def legReach (D : Diagram V L) : ℕ → Finset (V ⊕ L)
  | 0 => Finset.univ.filter fun a => a.isRight = true
  | n + 1 => D.legStep (D.legReach n)

/-- A vertex lies in the set after one step of the search exactly when it was in the set or
an edge joins it to a vertex of the set. -/
theorem mem_legStep (D : Diagram V L) (s : Finset (V ⊕ L)) (a : V ⊕ L) :
    a ∈ D.legStep s ↔ a ∈ s ∨ ∃ x : HalfEdge V L, vertexOf x = a ∧ vertexOf (D.pair x) ∈ s := by
  simp [legStep]

/-- The search only adds vertices. -/
theorem subset_legStep (D : Diagram V L) (s : Finset (V ⊕ L)) : s ⊆ D.legStep s :=
  fun a ha => (D.mem_legStep s a).mpr (Or.inl ha)

/-- Every leg is found at once. -/
theorem inr_mem_legReach (D : Diagram V L) (n : ℕ) (l : L) : Sum.inr l ∈ D.legReach n := by
  induction n with
  | zero => simp [legReach]
  | succ n ih => exact D.subset_legStep _ ih

/-- A vertex found by the search is joined to a leg. -/
theorem exists_linked_of_mem_legReach (D : Diagram V L) :
    ∀ (n : ℕ) (a : V ⊕ L), a ∈ D.legReach n → ∃ l : L, D.Linked a (Sum.inr l) := by
  intro n
  induction n with
  | zero =>
    intro a ha
    rcases a with v | l
    · simp [legReach] at ha
    · exact ⟨l, Linked.refl D _⟩
  | succ n ih =>
    intro a ha
    rcases (D.mem_legStep _ a).mp ha with h | ⟨x, rfl, hx⟩
    · exact ih a h
    · obtain ⟨l, hl⟩ := ih _ hx
      exact ⟨l, (D.linked_pair x).trans hl⟩

/-- Once a step of the search adds nothing, no later step does. -/
theorem legReach_eq_of_stable (D : Diagram V L) {n : ℕ}
    (h : D.legReach (n + 1) = D.legReach n) : ∀ m, n ≤ m → D.legReach m = D.legReach n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    calc D.legReach (m + 1) = D.legStep (D.legReach m) := rfl
      _ = D.legStep (D.legReach n) := by rw [ih]
      _ = D.legReach (n + 1) := rfl
      _ = D.legReach n := h

/-- As long as the search goes on, each step finds a new vertex. -/
theorem card_legReach_ge (D : Diagram V L) :
    ∀ n : ℕ, (∀ i < n, D.legReach (i + 1) ≠ D.legReach i) →
      Fintype.card L + n ≤ (D.legReach n).card := by
  intro n
  induction n with
  | zero =>
    intro _
    have : (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ L)) ⊆ D.legReach 0 := by
      intro a ha
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp ha
      exact D.inr_mem_legReach 0 l
    have h2 := Finset.card_le_card this
    rwa [Finset.card_map, Finset.card_univ] at h2
  | succ n ih =>
    intro h
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 : D.legReach n ⊂ D.legReach (n + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨D.subset_legStep _, (h n (Nat.lt_succ_self n)).symm⟩
    have h3 := Finset.card_lt_card h2
    omega

/-- The search is over after as many steps as there are trivalent vertices. -/
theorem legReach_card_succ (D : Diagram V L) :
    D.legReach (Fintype.card V + 1) = D.legReach (Fintype.card V) := by
  by_contra hne
  have key : ∀ i < Fintype.card V + 1, D.legReach (i + 1) ≠ D.legReach i := by
    intro i hi heq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · apply hne
      rw [D.legReach_eq_of_stable heq (Fintype.card V + 1) (by omega),
        D.legReach_eq_of_stable heq (Fintype.card V) (by omega)]
    · subst h
      exact hne heq
  have h1 := D.card_legReach_ge (Fintype.card V + 1) key
  have h2 := Finset.card_le_univ (D.legReach (Fintype.card V + 1))
  rw [Fintype.card_sum] at h2
  omega

/-- A vertex joined to a leg is found by the search. -/
theorem mem_legReach_of_linked (D : Diagram V L) {a : V ⊕ L} {l : L}
    (h : D.Linked a (Sum.inr l)) : a ∈ D.legReach (Fintype.card V) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact D.inr_mem_legReach _ l
  | head hab _ ih =>
    obtain ⟨x, rfl, rfl⟩ := hab
    rw [← D.legReach_card_succ]
    exact (D.mem_legStep _ _).mpr (Or.inr ⟨x, rfl, ih⟩)

/-- A vertex is joined to some leg exactly when the search finds it. -/
theorem exists_linked_iff_mem_legReach (D : Diagram V L) (a : V ⊕ L) :
    (∃ l : L, D.Linked a (Sum.inr l)) ↔ a ∈ D.legReach (Fintype.card V) :=
  ⟨fun ⟨_, hl⟩ => D.mem_legReach_of_linked hl, D.exists_linked_of_mem_legReach _ a⟩

/-- Whether a vertex of a finite graph is joined to some leg by a chain of edges can be decided,
by the search from the legs. -/
def decidableLinkedLeg (D : Diagram V L) (a : V ⊕ L) :
    Decidable (∃ l : L, D.Linked a (Sum.inr l)) :=
  decidable_of_iff _ (D.exists_linked_iff_mem_legReach a).symm

end Diagram

end Jacobi
