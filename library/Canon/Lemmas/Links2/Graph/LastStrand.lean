import Canon.Lemmas.Links2.Graph.Subdivision

/-!
# The strands that end at one point

* `GraphMap.lastStrand f hf e`: the last strand of an edge.
* `GraphMap.otherStrand f s h`: at a cut of an edge, the strand that comes from the other side.
-/

namespace Published2.GraphMap

/-- A map that carries a permutation of a finite set to another one carries cycles to cycles. -/
theorem sameCycle_of_semiconj {α β : Type*} [Finite α] {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    {g : α → β} (h : Function.Semiconj g σ τ) {a b : α} (hab : σ.SameCycle a b) :
    τ.SameCycle (g a) (g b) := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
  exact (h.iterate_right n a).symm

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- The last strand of an oriented edge, if no edge is taken to a vertex. -/
def lastStrand (hf : ∀ e, f.onEdge e ≠ []) (e : L) : f.Strand :=
  ⟨e, (f.onEdge e).length - 1, Nat.sub_lt (List.length_pos_iff.2 (hf e)) Nat.one_pos⟩

/-- At the end of a strand that is not the last one of its edge, the strand that ends there too and
comes from the other side: the next piece of the edge, reversed. -/
def otherStrand (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) : f.Strand :=
  f.subdivision.reverse ⟨s.edge, s.index + 1, h⟩

/-- A strand is the last one of its edge if and only if no further piece follows. -/
theorem eq_lastStrand (hf : ∀ e, f.onEdge e ≠ []) (s : f.Strand)
    (h : ¬ s.index + 1 < (f.onEdge s.edge).length) : f.lastStrand hf s.edge = s := by
  have := s.index_lt
  exact Strand.ext rfl (by dsimp only [lastStrand]; omega)

/-- After the last strand of an edge no further piece follows. -/
theorem not_lt_lastStrand (hf : ∀ e, f.onEdge e ≠ []) (e : L) :
    ¬ (f.lastStrand hf e).index + 1 < (f.onEdge (f.lastStrand hf e).edge).length := by
  dsimp only [lastStrand]
  omega

/-- The strand from the other side is not the last one of its edge either. -/
theorem otherStrand_lt (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    (f.otherStrand s h).index + 1 < (f.onEdge (f.otherStrand s h).edge).length := by
  have := f.length_onEdge_reverse s.edge
  dsimp only [otherStrand, subdivision]
  omega

/-- From the other side the strand itself is the one on the other side. -/
theorem otherStrand_otherStrand (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    f.otherStrand (f.otherStrand s h) (f.otherStrand_lt s h) = s := by
  have := f.length_onEdge_reverse s.edge
  exact Strand.ext (Γ.reverse_reverse _) (by dsimp only [otherStrand, subdivision]; omega)

/-- The end of a strand that is not the last one of its edge is a cut. -/
theorem target_of_lt (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    f.subdivision.target s = .inr (Quot.mk _ ⟨⟨s.edge, s.index + 1, h⟩, Nat.succ_pos _⟩) :=
  dif_pos h

/-- The last strand of an edge ends at the end of the edge. -/
theorem target_of_not_lt (s : f.Strand) (h : ¬ s.index + 1 < (f.onEdge s.edge).length) :
    f.subdivision.target s = .inl (Γ.target s.edge) :=
  dif_neg h

/-- The two strands from the two sides end at one cut. -/
theorem target_otherStrand (s : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length) :
    f.subdivision.target (f.otherStrand s h) = f.subdivision.target s :=
  (f.source_subdivision_of_pos _ (Nat.succ_pos _)).trans (f.target_of_lt s h).symm

/-- At a cut of an edge two strands end. -/
theorem eq_or_eq_otherStrand (s t : f.Strand) (h : s.index + 1 < (f.onEdge s.edge).length)
    (hst : f.subdivision.target s = f.subdivision.target t) : t = s ∨ t = f.otherStrand s h := by
  rw [f.target_of_lt s h] at hst
  by_cases h' : t.index + 1 < (f.onEdge t.edge).length
  · rw [f.target_of_lt t h'] at hst
    refine ((f.mk_eq_mk_iff).1 hst).imp (fun e => ?_) fun e => Strand.ext e.1 ?_
    · have e := Strand.ext_iff.1 (congrArg Subtype.val e)
      exact Strand.ext e.1 (Nat.succ_injective e.2)
    · have := e.2
      dsimp only [otherStrand, subdivision] at this ⊢
      omega
  · rw [f.target_of_not_lt t h'] at hst
    cases hst

/-- There are finitely many strands if there are finitely many edges. -/
theorem finite_strand [Finite L] : Finite f.Strand :=
  Finite.of_injective (β := Σ e, Fin (f.onEdge e).length) (fun s => ⟨s.edge, s.index, s.index_lt⟩)
    fun s t h => by
      obtain ⟨e, i, hi⟩ := s
      obtain ⟨e', i', hi'⟩ := t
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact Strand.ext rfl (congrArg Fin.val (eq_of_heq h))

end Published2.GraphMap
