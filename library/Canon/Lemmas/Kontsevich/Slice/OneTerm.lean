/-
Isolated chords under the pairing of Jacobi diagrams along a concatenation of skeletons.
-/
import Canon.Kontsevich.SliceSpace
import Canon.Lemmas.Jacobi.ComposeLaws

/-!
# Isolated chords and concatenation

A diagram with an isolated chord, placed beside any diagram on another skeleton and read on a
concatenation of the two skeletons, still has an isolated chord: the stretch between the ends of
the chord lies on one piece, and nothing is joined to it. So the pairing
`Jacobi.TangleSpace.compose` sends the one-term relations, in each argument, to one-term
relations.

* `Kontsevich.linked_sum_inl`, `Kontsevich.linked_sum_inr`: a vertex linked to a vertex of a
  summand of a disjoint union of graphs lies in that summand.
* `Kontsevich.legs_beside_left`, `Kontsevich.legs_beside_right`: the legs of two diagrams side
  by side.
* `Kontsevich.HasIsolatedChord.join_beside_left`, `…_right`: isolated chords are kept.
* `Kontsevich.compose_mem_oneTerm_left`, `…_right`: the pairing and the one-term relations.
-/

noncomputable section

namespace Kontsevich

open SliceSpace (HasIsolatedChord oneTerm)

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.TangleSpace

/-- In a disjoint union of two graphs, a vertex linked to a vertex of the first graph is a vertex
of the first graph, linked to it there. -/
theorem linked_sum_inl {V L W M : Type*} {D : Diagram V L} {E : Diagram W M} {a : V ⊕ L}
    {b : (V ⊕ W) ⊕ (L ⊕ M)} (h : (D.sum E).Linked (Sum.map Sum.inl Sum.inl a) b) :
    ∃ b₀, b = Sum.map Sum.inl Sum.inl b₀ ∧ D.Linked a b₀ := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl _ _⟩
  | tail _ hbc ih =>
    obtain ⟨b₀, rfl, hb₀⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hbc
    obtain ⟨x', rfl⟩ := (sumEquiv V W L M).surjective x
    rcases x' with x₀ | y₀
    · rw [vertexOf_sumEquiv_inl] at hx
      have hb : vertexOf x₀ = b₀ :=
        (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩) hx
      refine ⟨vertexOf (D.pair x₀), ?_, hb₀.trans (hb ▸ D.linked_pair x₀)⟩
      rw [sum_pair_inl, vertexOf_sumEquiv_inl]
    · rw [vertexOf_sumEquiv_inr] at hx
      exfalso
      generalize vertexOf y₀ = w at hx
      rcases w with v | l <;> rcases b₀ with v' | l' <;> simp at hx

/-- In a disjoint union of two graphs, a vertex linked to a vertex of the second graph is a
vertex of the second graph, linked to it there. -/
theorem linked_sum_inr {V L W M : Type*} {D : Diagram V L} {E : Diagram W M} {a : W ⊕ M}
    {b : (V ⊕ W) ⊕ (L ⊕ M)} (h : (D.sum E).Linked (Sum.map Sum.inr Sum.inr a) b) :
    ∃ b₀, b = Sum.map Sum.inr Sum.inr b₀ ∧ E.Linked a b₀ := by
  induction h with
  | refl => exact ⟨a, rfl, Linked.refl _ _⟩
  | tail _ hbc ih =>
    obtain ⟨b₀, rfl, hb₀⟩ := ih
    obtain ⟨x, hx, rfl⟩ := hbc
    obtain ⟨x', rfl⟩ := (sumEquiv V W L M).surjective x
    rcases x' with x₀ | y₀
    · rw [vertexOf_sumEquiv_inl] at hx
      exfalso
      generalize vertexOf x₀ = w at hx
      rcases w with v | l <;> rcases b₀ with v' | l' <;> simp at hx
    · rw [vertexOf_sumEquiv_inr] at hx
      have hb : vertexOf y₀ = b₀ :=
        (Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩) hx
      refine ⟨vertexOf (E.pair y₀), ?_, hb₀.trans (hb ▸ E.linked_pair y₀)⟩
      rw [sum_pair_inr, vertexOf_sumEquiv_inr]

variable {S₁ S₂ S : Type}

/-- The legs of two diagrams on two skeletons, placed side by side, on a component of the first
skeleton: the legs of the first diagram there. -/
theorem legs_beside_left (D : TangleDiagram S₁) (E : TangleDiagram S₂) (s : S₁) :
    (D.beside E).legs (Sum.inl s) = (D.legs s).map (Sum.inl : D.L → D.L ⊕ E.L) :=
  (List.append_nil _).trans (congrArg _ (List.flatMap_singleton ..))

/-- The legs of two diagrams on two skeletons, placed side by side, on a component of the second
skeleton: the legs of the second diagram there. -/
theorem legs_beside_right (D : TangleDiagram S₁) (E : TangleDiagram S₂) (s : S₂) :
    (D.beside E).legs (Sum.inr s) = (E.legs s).map (Sum.inr : E.L → D.L ⊕ E.L) :=
  (List.nil_append _).trans (congrArg _ (List.flatMap_singleton ..))

/-- A diagram with an isolated chord, placed beside a diagram on another skeleton, has an isolated
chord on every skeleton made of the pieces of the two. -/
theorem SliceSpace.HasIsolatedChord.join_beside_left {c : S → List (S₁ ⊕ S₂)} (hc : IsCutting c)
    {D : TangleDiagram S₁} (E : TangleDiagram S₂) (h : HasIsolatedChord D) :
    HasIsolatedChord ((D.beside E).join c hc) := by
  obtain ⟨s, l₁, u, l₂, p, q, hlegs, hpair, hclosed⟩ := h
  obtain ⟨σ, hσ⟩ := hc.cover (Sum.inl s)
  obtain ⟨A, B, hAB⟩ := flatMap_legs_of_mem (D.beside E) c hσ
  have hbes := legs_beside_left D E s
  let i : D.L → (D.beside E).L := Sum.inl
  refine ⟨σ, A ++ l₁.map i, u.map i, l₂.map i ++ B, i p, i q, ?_, ?_, ?_⟩
  · change (c σ).flatMap (D.beside E).legs = _
    rw [hAB, hbes, hlegs]
    change A ++ (l₁ ++ p :: (u ++ q :: l₂)).map i ++ B = _
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact (List.append_assoc ..).symm
  · have h := beside_pair_inl D E (Sum.inr p)
    rw [hpair] at h
    exact h
  · intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨b₀, hb₀, hlink⟩ := linked_sum_inl (D := D.graph) (E := E.graph) (a := Sum.inr x) hy'
    rcases b₀ with v | y₀
    · exact absurd hb₀ (by simp)
    · obtain rfl : y' = Sum.inl y₀ := Sum.inr.inj hb₀
      exact List.mem_map.2 ⟨y₀, hclosed x hx y₀ hlink, rfl⟩

/-- A diagram with an isolated chord, placed beside a diagram on another skeleton, has an isolated
chord on every skeleton made of the pieces of the two. -/
theorem SliceSpace.HasIsolatedChord.join_beside_right {c : S → List (S₁ ⊕ S₂)} (hc : IsCutting c)
    (D : TangleDiagram S₁) {E : TangleDiagram S₂} (h : HasIsolatedChord E) :
    HasIsolatedChord ((D.beside E).join c hc) := by
  obtain ⟨s, l₁, u, l₂, p, q, hlegs, hpair, hclosed⟩ := h
  obtain ⟨σ, hσ⟩ := hc.cover (Sum.inr s)
  obtain ⟨A, B, hAB⟩ := flatMap_legs_of_mem (D.beside E) c hσ
  have hbes := legs_beside_right D E s
  let i : E.L → (D.beside E).L := Sum.inr
  refine ⟨σ, A ++ l₁.map i, u.map i, l₂.map i ++ B, i p, i q, ?_, ?_, ?_⟩
  · change (c σ).flatMap (D.beside E).legs = _
    rw [hAB, hbes, hlegs]
    change A ++ (l₁ ++ p :: (u ++ q :: l₂)).map i ++ B = _
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact (List.append_assoc ..).symm
  · have h := beside_pair_inr D E (Sum.inr p)
    rw [hpair] at h
    exact h
  · intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨b₀, hb₀, hlink⟩ := linked_sum_inr (D := D.graph) (E := E.graph) (a := Sum.inr x) hy'
    rcases b₀ with v | y₀
    · exact absurd hb₀ (by simp)
    · obtain rfl : y' = Sum.inr y₀ := Sum.inr.inj hb₀
      exact List.mem_map.2 ⟨y₀, hclosed x hx y₀ hlink, rfl⟩

variable {κ₁ : S₁ → SiteKind} {κ₂ : S₂ → SiteKind} {κ : S → SiteKind} {c : S → List (S₁ ⊕ S₂)}

/-- The pairing along a concatenation of skeletons takes a one-term relation in the first
argument to a one-term relation. -/
theorem compose_mem_oneTerm_left (hc : IsConcatenation κ₁ κ₂ κ c) {x : TangleSpace ℂ κ₁}
    (hx : x ∈ oneTerm κ₁) (y : TangleSpace ℂ κ₂) :
    compose ℂ κ₁ κ₂ κ c hc x y ∈ oneTerm κ := by
  refine Submodule.span_induction (p := fun x _ => compose ℂ κ₁ κ₂ κ c hc x y ∈ oneTerm κ)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    induction y using TangleSpace.induction_on with
    | h0 => rw [map_zero]; exact Submodule.zero_mem _
    | hof E =>
      rw [compose_of_of]
      exact Submodule.subset_span ⟨_, hD.join_beside_left hc.toIsCutting E, rfl⟩
    | hadd y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | hsmul r y hy => rw [map_smul]; exact Submodule.smul_mem _ r hy
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro x z _ _ hx hz
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hz
  · intro r x _ hx
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hx

/-- The pairing along a concatenation of skeletons takes a one-term relation in the second
argument to a one-term relation. -/
theorem compose_mem_oneTerm_right (hc : IsConcatenation κ₁ κ₂ κ c) (x : TangleSpace ℂ κ₁)
    {y : TangleSpace ℂ κ₂} (hy : y ∈ oneTerm κ₂) :
    compose ℂ κ₁ κ₂ κ c hc x y ∈ oneTerm κ := by
  refine Submodule.span_induction (p := fun y _ => compose ℂ κ₁ κ₂ κ c hc x y ∈ oneTerm κ)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨E, hE, rfl⟩
    induction x using TangleSpace.induction_on with
    | h0 => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | hof D =>
      rw [compose_of_of]
      exact Submodule.subset_span ⟨_, hE.join_beside_right hc.toIsCutting D, rfl⟩
    | hadd x z hx hz => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hz
    | hsmul r x hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    rw [map_smul]
    exact Submodule.smul_mem _ r hy

end Kontsevich

end
