/-
The graphs that see two gauge fixings of the interval.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SecondGauge
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Graphs

/-!
# Graphs with two vertices on the interval with two `A`-ends

Take the interaction with a triple edge on the interval with both ends in the `A`-representation,
for the two gauge fixings with the representatives `dt` and `d (t ^ 2)`.  On the composite field of
the word `1, 2, 5` at the right end and the residual coordinates of `B₃` and `B₄` there is one graph
for each order of the two vertices and each monomial with coefficient `dt`.

## Main definitions

* `FurtherTheorems.BVBFVGluing.GaugeDependence.data`: the Feynman rules of the two gauge fixings.
* `FurtherTheorems.BVBFVGluing.GaugeDependence.marks`: the composite field and the two coordinates.
* `FurtherTheorems.BVBFVGluing.GaugeDependence.graph`: the graph.

## Main results

* `FurtherTheorems.BVBFVGluing.GaugeDependence.isGraph_iff`: there is no other graph.
* `FurtherTheorems.BVBFVGluing.GaugeDependence.perm_map_ends`: its edges.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing.GaugeDependence

open BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV
open FieldTheoryResults.BVBFV.IntervalWitness (basesTwo)
open QuantisationTheory.BVBFV.TwoVertexNeeded (choice joins joins_iff)

/-- The interval with both ends in the `A`-representation. -/
abbrev space : PolarisedManifold 0 := interval Set.univ

/-- The interaction with a triple edge. -/
abbrev interaction : Interaction 0 space.M (Fin 6) := TwoVertexNeeded.interaction

/-- The gauge fixings with the representatives `dt` and `d (t ^ 2)`. -/
def gauge : Bool → GaugeFixing space
  | true => gaugeA
  | false => SecondGauge.gauge

/-- Their Feynman rules in the same bases of classes. -/
abbrev data (g : Bool) : GaugeData 0 space.M space.N :=
  (transportedBases basesTwo (gauge g)).gaugeData

/-- The residual coordinate of the constant one. -/
abbrev constantIndex (g : Bool) : (data g).Res := ⟨(1 : Fin 2), (0 : Fin 1)⟩

/-- The composite field of the word `1, 2, 5` at the right end, and two residual coordinates. -/
abbrev marks (g : Bool) : List ((data g).variables (Fin 6)).Point :=
  [⟨Sum.inr (true, ⟨[1, 2, 5], List.cons_ne_nil _ _⟩, 0), SecondGauge.rightMark⟩,
    ⟨Sum.inl (false, 3, constantIndex g), (1 : ℝ)⟩, ⟨Sum.inl (false, 4, constantIndex g), (1 : ℝ)⟩]

/-- The insertions of a choice of two monomials. -/
abbrev Insertion (g : Bool) (τ : Fin 2 → interaction.Monomial) : Type :=
  HalfEdge interaction (data g) τ (marks g)

variable {g : Bool} {τ : Fin 2 → interaction.Monomial}

/-- The insertion stands at a vertex with coefficient `dt`. -/
def atLength : Insertion g τ → Bool
  | Sum.inl h => Option.isSome (show Option (Fin 2 × Fin 2) from τ h.1)
  | Sum.inr _ => false

/-- The test for an insertion that may carry a residual coordinate. -/
def carries (h : Insertion g τ) : Fin (marks g).length → Bool
  | 0 => false
  | 1 => decide (h.field = Sum.inr 3)
  | 2 => decide (h.field = Sum.inr 4)

/-- The graph that joins every insertion, preferably to one at the vertex with coefficient `dt`, or
else lets it carry its coordinate. -/
def graph (g : Bool) (τ : Fin 2 → interaction.Monomial) (h : Insertion g τ) :
    Insertion g τ ⊕ Fin (marks g).length :=
  match ((insertionList interaction (data g) τ (marks g)).filter atLength ++
    insertionList interaction (data g) τ (marks g)).find? (joins h) with
  | some h' => Sum.inl h'
  | none => Sum.inr (if h.field = Sum.inr 3 then 1 else 2)

/-- The test is that of carrying a coordinate. -/
theorem carries_iff (h : Insertion g τ) (a : Fin (marks g).length) :
    carries h a = true ↔ h.CanBeLeaf a := by
  have key : ∀ i : Fin 6, h.field = Sum.inr i ↔ ∃ (i' : Fin 6) (r : (data g).Res),
      (h.field = Sum.inl i' ∧ (Sum.inl (false, i, constantIndex g) :
        CompositeIndex (Fin 6) (data g).Res) = Sum.inl (true, i', r)) ∨
      (h.field = Sum.inr i' ∧ (Sum.inl (false, i, constantIndex g) :
        CompositeIndex (Fin 6) (data g).Res) = Sum.inl (false, i', r)) := fun i => by
    constructor
    · exact fun e => ⟨i, _, Or.inr ⟨e, rfl⟩⟩
    · rintro ⟨i', r, ⟨-, e⟩ | ⟨e, e'⟩⟩
      · cases e
      · cases e'
        exact e
  rcases (show ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 by decide) a with rfl | rfl | rfl
  · refine ⟨fun e => absurd e Bool.false_ne_true, ?_⟩
    rintro ⟨i, r, ⟨-, e⟩ | ⟨-, e⟩⟩ <;> cases e
  · exact decide_eq_true_iff.trans (key 3)
  · exact decide_eq_true_iff.trans (key 4)

/-- The test of a graph at one insertion. -/
def fits (Γ : Insertion g τ → Insertion g τ ⊕ Fin (marks g).length) (h : Insertion g τ) : Bool :=
  match Γ h with
  | Sum.inl h' => decide (Γ h' = Sum.inl h) && joins h h'
  | Sum.inr a => carries h a

/-- The insertion has no choice but that of the graph. -/
def isForced (Γ : Insertion g τ → Insertion g τ ⊕ Fin (marks g).length) (h : Insertion g τ) :
    Bool :=
  decide (∀ h', joins h h' = true → Γ h = Sum.inl h') &&
    decide (∀ a, carries h a = true → Γ h = Sum.inr a)

/-- Every insertion or its partner has no choice. -/
theorem graph_data : ∀ (g o : Bool) (z : Fin 2 × Fin 2) (h : Insertion g (choice o z)),
    fits (graph g (choice o z)) h = true ∧ (isForced (graph g (choice o z)) h = true ∨
      Sum.elim (isForced (graph g (choice o z))) (fun _ => false) (graph g (choice o z) h) =
        true) := by
  decide +kernel

/-- Every residual coordinate is carried once. -/
theorem card_leaf : ∀ (g o : Bool) (z : Fin 2 × Fin 2) (a : Fin 2),
    (Finset.univ.filter fun h => graph g (choice o z) h = Sum.inr a.succ).card = 1 := by
  decide +kernel

/-- **There is one graph** for each order and each monomial with coefficient `dt`. -/
theorem isGraph_iff (g o : Bool) (z : Fin 2 × Fin 2)
    (Γ : Insertion g (choice o z) → Insertion g (choice o z) ⊕ Fin (marks g).length) :
    IsGraph interaction (data g) (choice o z) (marks g) Γ ↔ Γ = graph g (choice o z) := by
  obtain ⟨Γ₀, hΓ₀⟩ : ∃ Γ₀, Γ₀ = graph g (choice o z) := ⟨_, rfl⟩
  have hdata := graph_data g o z
  rw [← hΓ₀] at hdata ⊢
  have hfit : ∀ h h', Γ₀ h = Sum.inl h' → Γ₀ h' = Sum.inl h ∧ joins h h' = true := fun h h' e => by
    simpa [fits, e] using (hdata h).1
  constructor
  · intro hΓ
    have hforced : ∀ h, isForced Γ₀ h = true → Γ h = Γ₀ h := fun h hf => by
      simp only [isForced, Bool.and_eq_true, decide_eq_true_eq] at hf
      rcases hh : Γ h with h' | a
      · exact (hf.1 h' ((joins_iff h h').2 (hΓ.1 h h' hh).2)).symm
      · exact (hf.2 a ((carries_iff h a).2 (hΓ.2.1 h a hh))).symm
    funext h
    rcases (hdata h).2 with hf | hf
    · exact hforced h hf
    · rcases hh : Γ₀ h with h' | a
      · rw [hh] at hf
        exact (hΓ.1 h' h ((hforced h' hf).trans (hfit h h' hh).1)).1
      · rw [hh] at hf
        exact absurd hf Bool.false_ne_true
  · rintro rfl
    refine ⟨fun h h' e => ⟨(hfit h h' e).1, (joins_iff _ _).1 (hfit h h' e).2⟩,
      fun h a e => (carries_iff _ _).1 (by simpa [fits, e] using (hdata h).1), fun a ha => ?_⟩
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ (0 : Fin 3) from fun h0 =>
      Option.some_ne_none _ ((congrArg (fun a => CompositeIndex.block? ((marks g).get a).1)
        h0).symm.trans ha))
    obtain ⟨h, hh⟩ := Finset.card_eq_one.1 (card_leaf g o z b)
    have hmem : ∀ h', Γ h' = Sum.inr b.succ ↔ h' = h := fun h' => by
      simpa [hΓ₀] using Finset.ext_iff.1 hh h'
    exact ⟨h, (hmem h).2 rfl, fun h' e => (hmem h').1 e⟩

/-- The ends of the edge at an insertion: the `A`-end at a vertex, the `B`-end at a vertex or at the
right end of the interval; nothing for a residual coordinate. -/
def ends (Γ : Insertion g τ → Insertion g τ ⊕ Fin (marks g).length) (h : Insertion g τ) :
    Option (Fin 2 × Option (Fin 2)) :=
  match h, Γ h with
  | Sum.inl a, Sum.inl (Sum.inl a') => some (a.1, some a'.1)
  | Sum.inl a, Sum.inl (Sum.inr _) => some (a.1, none)
  | _, _ => none

/-- The insertions with a factor. -/
abbrev slots (g o : Bool) (z : Fin 2 × Fin 2) : List (Insertion g (choice o z)) :=
  (insertionList interaction (data g) (choice o z) (marks g)).filter
    (HalfEdge.hasFactor (graph g (choice o z)))

/-- The vertex with the constant coefficient. -/
abbrev constantVertex (o : Bool) : Fin 2 := bif o then 0 else 1

/-- The vertex with coefficient `dt`. -/
abbrev lengthVertex (o : Bool) : Fin 2 := bif o then 1 else 0

/-- The number of edges towards the constant vertex. -/
abbrev backward (z : Fin 2 × Fin 2) : ℕ := z.1 + z.2

/-- **The edges of the graph**: three between the vertices and three to the right end. -/
theorem perm_map_ends : ∀ (g o : Bool) (z : Fin 2 × Fin 2),
    ((slots g o z).map (ends (graph g (choice o z)))).Perm
      (List.replicate (3 - backward z) (some (constantVertex o, some (lengthVertex o))) ++
        List.replicate (backward z) (some (lengthVertex o, some (constantVertex o))) ++
        List.replicate (backward z) (some (constantVertex o, none)) ++
        List.replicate (3 - backward z) (some (lengthVertex o, none)) ++
        List.replicate 2 none) := by
  decide +kernel

/-- The graph has six edges. -/
theorem edgeCount_graph : ∀ (g o : Bool) (z : Fin 2 × Fin 2),
    edgeCount interaction (data g) (choice o z) (marks g) (graph g (choice o z)) = 6 := by
  decide +kernel

/-- **The two orders have opposite signs.** -/
theorem graphSign_graph : ∀ (g o : Bool) (z : Fin 2 × Fin 2),
    graphSign (graph g (choice o z)) = bif o then 1 else -1 := by
  decide +kernel

end FurtherTheorems.BVBFVGluing.GaugeDependence

end
