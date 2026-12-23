/-
The relations of diagrams with a two-legged series in their edges.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Series

/-!
# The relations of diagrams with a two-legged series in their edges

Identified diagrams stay so with a series in their edges, and the antisymmetry and the relation
`IHX` hold.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

variable (k : Type*) [Field k] [CharZero k]
  (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
  {S : Type} (κ : S → SiteKind) (N : ℕ) {D E : TangleDiagram S}

/-- Identified diagrams with the series in their edges. -/
theorem edgeInserted_iso (h : TangleDiagram.Iso κ D E) :
    edgeInserted k β κ N E = edgeInserted k β κ N D := by
  obtain ⟨f, g, hg, hl⟩ := h
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  have hc' : E.graph.IsSpreadByDegree (halfEdgeEquiv f g ∘ c) :=
    hc.transfer (Equiv.sumCongr f g)
      (fun a b => by rw [hg]; exact linked_map_sumCongr_iff D.graph f g a b)
      fun i => Linked.of_eq (by
        rcases h : c i with ⟨v, a⟩ | m <;> simp [vertexOf, h, halfEdgeEquiv])
  rw [edgeInserted_eq k β κ N hc, edgeInserted_eq k β κ N hc', cutValue_of_iso _ _ f g hg hl]

/-- The antisymmetry relation for the series in the edges. -/
theorem edgeInserted_swapSlots (D : TangleDiagram S) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    edgeInserted k β κ N (D.swapSlots v i j) = - edgeInserted k β κ N D := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  have hs : ∀ x : HalfEdge D.V D.L, vertexOf x = vertexOf (Equiv.swap (Sum.inl (v, i))
      (Sum.inl (v, j)) x) := fun x => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rfl
  have hc' : (D.swapSlots v i j).graph.IsSpreadByDegree
      (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) ∘ c) :=
    hc.transfer (Equiv.refl _) (D.linked_swapSlots_iff v i j) fun m => Linked.of_eq (hs (c m))
  rw [edgeInserted_eq k β κ N hc, edgeInserted_eq k β κ N hc', ← smul_neg]
  exact congrArg _ (cutValue_swapSlots c _ _ v hij)

/-- The relation `IHX` for the series in the edges. -/
theorem edgeInserted_ihx (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    edgeInserted k β κ N D = edgeInserted k β κ N (D.ihxSwap v w 1 hD (by decide)) +
      edgeInserted k β κ N (D.ihxSwap v w 2 hD (by decide)) := by
  obtain ⟨n, c₀, hc₀⟩ := D.graph.exists_isSpreadByDegree
  -- Move the half-edges off the edge of the relation.
  let m : HalfEdge D.V D.L → HalfEdge D.V D.L := fun x =>
    if x = Sum.inl (v, 0) then Sum.inl (v, 1) else if x = Sum.inl (w, 0) then Sum.inl (w, 1) else x
  have hm : ∀ x, vertexOf (m x) = vertexOf x := fun x => by
    simp only [m]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rfl
  have hm' : ∀ x, m x ≠ Sum.inl (v, 0) ∧ m x ≠ Sum.inl (w, 0) := fun x => by
    simp only [m]
    split_ifs with h1 h2
    · simp
    · simp
    · exact ⟨h1, h2⟩
  have hc : D.graph.IsSpreadByDegree (m ∘ c₀) :=
    hc₀.transfer (Equiv.refl _) (fun _ _ => Iff.rfl) fun i => Linked.of_eq (hm _).symm
  have hl : D.graph.Linked (Sum.inl v) (Sum.inl w) := by
    have h := D.graph.linked_pair (Sum.inl (v, 0))
    rwa [hD] at h
  have hs : ∀ (j : Fin 3) (x : HalfEdge D.V D.L), D.graph.Linked (vertexOf x)
      (vertexOf (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) x)) := fun j x => by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact hl
    · rw [h2]; exact hl.symm
    · exact Linked.refl _ _
  have hc' : ∀ (j : Fin 3) (hj : j ≠ 0), (D.ihxSwap v w j hD hj).graph.IsSpreadByDegree
      (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)) ∘ (m ∘ c₀)) := fun j hj =>
    hc.transfer (Equiv.refl _) (D.linked_ihxSwap_iff v w j hD hj) fun i =>
      (D.linked_ihxSwap_iff v w j hD hj _ _).mpr (hs j _)
  rw [edgeInserted_eq k β κ N hc, edgeInserted_eq k β κ N (hc' 1 (by decide)),
    edgeInserted_eq k β κ N (hc' 2 (by decide)), ← smul_add]
  exact congrArg _ (cutValue_ihx (m ∘ c₀) _ _ hD hvw (fun i _ => (hm' _).1) fun i _ => (hm' _).2)

end Jacobi

end
