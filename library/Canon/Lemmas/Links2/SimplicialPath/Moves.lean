/-
Elementary moves of vertex lists and homotopy of walks.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Published2.EdgePathGroupoid
import Canon.Published2.SimplicialPath
import Mathlib.Logic.Relation

/-!
# Elementary moves and homotopy

Two edge paths of a simplicial complex with the same ends are homotopic in its two-skeleton exactly
when a sequence of elementary moves and their inverses leads from the list of vertices of the one to
that of the other.

## Main results

* `Published2.SimplicialPath.eqvGen_support_iff`
-/

open SimpleGraph Relation

namespace Published2.SimplicialPath

variable {V : Type*} {K : AbstractSimplicialComplex V} {u v w : V}

/-- The closed paths that bound a two-cell of the two-skeleton. -/
theorem mem_cells_iff {c : (twoSkeleton K).Walk u u} : c ∈ (twoSkeleton K).cells u ↔
    c.length = 3 ∧ ∃ s ∈ K, ∀ w ∈ c.support, w ∈ s :=
  Iff.rfl

/-- A vertex list that goes to a vertex and back may be shortened. -/
theorem eqvGen_backtrack (l r : List V) {a b : V} (h : (twoSkeleton K).Adj a b) :
    EqvGen (ElementaryMove K) (l ++ a :: b :: a :: r) (l ++ a :: r) := by
  obtain ⟨-, s, hs, ha, hb⟩ := h
  exact .trans _ _ _ (.rel _ _ (.triangle l r hs ha hb ha)) (.rel _ _ (.repetition l r a))

/-- Homotopic walks have vertex lists that are joined by elementary moves. -/
theorem eqvGen_support_of_walkHomotopic {p q : (twoSkeleton K).Walk u v}
    (h : WalkHomotopic (twoSkeleton K).cells p q) :
    EqvGen (ElementaryMove K) p.support q.support := by
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ ih ih' => exact .trans _ _ _ ih ih'
  | backtrack p h q =>
    rw [Walk.support_append_eq_support_dropLast_append,
      Walk.support_append_eq_support_dropLast_append, Walk.support_cons, Walk.support_cons,
      ← Walk.cons_tail_support q]
    exact eqvGen_backtrack _ _ h
  | @cell a _ p c hc q =>
    obtain ⟨h3, s, hs, hmem⟩ := mem_cells_iff.1 hc
    cases c with
    | nil => simp at h3
    | @cons _ b _ h1 c =>
    cases c with
    | nil => simp at h3
    | @cons _ d _ h2 c =>
    cases c with
    | nil => simp at h3
    | @cons _ e _ h4 c =>
    cases c with
    | cons _ _ => simp at h3
    | nil =>
    rw [Walk.support_append_eq_support_dropLast_append p,
      Walk.support_append_eq_support_dropLast_append p]
    simp only [Walk.cons_append, Walk.nil_append, Walk.support_cons]
    rw [← Walk.cons_tail_support q]
    exact .trans _ _ _ (.rel _ _ (.triangle _ _ hs (hmem a (by simp)) (hmem b (by simp))
      (hmem d (by simp)))) (eqvGen_backtrack _ _ h4.symm)

open Classical in
/-- The class of the edge path from a vertex to another vertex, or to itself. -/
noncomputable def step (K : AbstractSimplicialComplex V) (u w : V) :
    Option (EdgePathClass (twoSkeleton K) u w) :=
  if h : u = w then some (h ▸ .mk .nil)
  else if h' : (twoSkeleton K).Adj u w then some (.mk h'.toWalk) else none

/-- The class of the edge path from `u` along a list of vertices, with its end. -/
noncomputable def track (K : AbstractSimplicialComplex V) : ∀ u : V, List V →
    Option (Σ v, EdgePathClass (twoSkeleton K) u v)
  | u, [] => some ⟨u, .mk .nil⟩
  | u, w :: l => (step K u w).bind fun c => (track K w l).map fun d => ⟨d.1, c.comp d.2⟩

theorem step_self (u : V) : step K u u = some (.mk .nil) := by
  simp [step]

theorem step_of_adj (h : (twoSkeleton K).Adj u w) : step K u w = some (.mk h.toWalk) := by
  simp [step, h.1, h]

/-- The step between two vertices of a simplex, and the step through a third one. -/
theorem exists_step {s : Finset V} (hs : s ∈ K) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    ∃ c d, step K u v = some c ∧ step K v w = some d ∧ step K u w = some (c.comp d) := by
  by_cases huv : u = v
  · subst huv
    by_cases huw : u = w
    · subst huw
      exact ⟨_, _, step_self u, step_self u, step_self u⟩
    · have h : (twoSkeleton K).Adj u w := ⟨huw, s, hs, hu, hw⟩
      exact ⟨_, _, step_self u, step_of_adj h, step_of_adj h⟩
  · have h : (twoSkeleton K).Adj u v := ⟨huv, s, hs, hu, hv⟩
    by_cases hvw : v = w
    · subst hvw
      exact ⟨_, _, step_of_adj h, step_self v, by rw [EdgePathClass.comp_nil, step_of_adj h]⟩
    · have h' : (twoSkeleton K).Adj v w := ⟨hvw, s, hs, hv, hw⟩
      refine ⟨_, _, step_of_adj h, step_of_adj h', ?_⟩
      by_cases huw : u = w
      · subst huw
        rw [step_self]
        exact congrArg some (Quot.sound (WalkHomotopic.step_back h).symm)
      · have h'' : (twoSkeleton K).Adj u w := ⟨huw, s, hs, hu, hw⟩
        rw [step_of_adj h'']
        refine congrArg some (Quot.sound (WalkHomotopic.of_append_reverse_nil ?_).symm)
        refine .of_mem (mem_cells_iff.2 ⟨rfl, s, hs, ?_⟩)
        simp [hu, hv, hw, Adj.toWalk]

/-- The track along the rest of a list matters only through the track from its first vertex. -/
theorem track_append_congr {m m' : List V} (h : ∀ x, track K x m = track K x m') (l : List V) :
    ∀ u, track K u (l ++ m) = track K u (l ++ m') := by
  induction l with
  | nil => exact h
  | cons w l ih => exact fun u => by rw [List.cons_append, List.cons_append, track, track, ih]

theorem track_self_cons (v : V) (r : List V) : track K v (v :: r) = track K v r := by
  simp [track, step_self, EdgePathClass.nil_comp]

theorem track_cons_cons {s : Finset V} (hs : s ∈ K) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (r : List V) : track K u (v :: w :: r) = track K u (w :: r) := by
  obtain ⟨c, d, hc, hd, h⟩ := exists_step hs hu hv hw
  rw [track, track, track, hc, hd, h]
  simp only [Option.bind_some, Option.map_map]
  congr 1
  funext e
  simp [EdgePathClass.comp_assoc]

/-- The first vertex of a list and the track from there. -/
noncomputable def trackOf (K : AbstractSimplicialComplex V) :
    List V → Option (Σ u, Option (Σ v, EdgePathClass (twoSkeleton K) u v))
  | [] => none
  | u :: l => some ⟨u, track K u l⟩

/-- An elementary move keeps the first vertex and the track. -/
theorem trackOf_eq_of_elementaryMove {p q : List V} (h : ElementaryMove K p q) :
    trackOf K p = trackOf K q := by
  cases h with
  | repetition l r v =>
    cases l with
    | nil => simp only [List.nil_append, trackOf, track_self_cons]
    | cons x l =>
      have h (y : V) : track K y (v :: v :: r) = track K y (v :: r) := by
        rw [track, track_self_cons, track]
      simp only [List.cons_append, trackOf, track_append_congr h]
  | @triangle l r _ hs a b c hu hv hw =>
    cases l with
    | nil => simp only [List.nil_append, trackOf, track_cons_cons hs hu hv hw]
    | cons x l =>
      have h (y : V) : track K y (a :: b :: c :: r) = track K y (a :: c :: r) := by
        rw [track, track_cons_cons hs hu hv hw]
        rfl
      simp only [List.cons_append, trackOf, track_append_congr h]

/-- The track along the list of vertices of a walk is the class of the walk. -/
theorem track_support_tail (p : (twoSkeleton K).Walk u v) :
    track K u p.support.tail = some ⟨v, .mk p⟩ := by
  induction p with
  | nil => rfl
  | @cons u w v h p ih =>
    rw [Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support p, track, ih, step_of_adj h]
    rfl

/-- Two edge paths of a simplicial complex with the same ends are homotopic in its two-skeleton
exactly when their lists of vertices are joined by elementary moves and their inverses. -/
theorem eqvGen_support_iff {p q : (twoSkeleton K).Walk u v} :
    EqvGen (ElementaryMove K) p.support q.support ↔ WalkHomotopic (twoSkeleton K).cells p q := by
  refine ⟨fun h => ?_, eqvGen_support_of_walkHomotopic⟩
  have h1 : trackOf K p.support = trackOf K q.support := by
    generalize p.support = l at h
    generalize q.support = m at h
    induction h with
    | rel _ _ h => exact trackOf_eq_of_elementaryMove h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [← Walk.cons_tail_support p, ← Walk.cons_tail_support q, trackOf, trackOf, track_support_tail,
    track_support_tail] at h1
  have h2 : EdgePathClass.mk p = EdgePathClass.mk q := by simpa using h1
  exact (Equivalence.eqvGen_iff ⟨.refl, .symm, .trans⟩).1 (Quot.eqvGen_exact h2)

end Published2.SimplicialPath
