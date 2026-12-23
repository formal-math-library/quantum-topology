/-
There is exactly one edge substitution for a two-legged series.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Completed

/-!
# The edge substitution exists and is unique

The edge substitution of a two-legged series `β` is `Jacobi.edgeMap`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- The gluing for equal kinds of the sites. -/
theorem gluingPairing_heq {S Y : Type} {κ κ' : S ⊕ Y → SiteKind} (h : κ = κ')
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))
    (hy' : ∀ y, κ' (Sum.inr y) = SiteKind.asterisk ∨
      (κ' (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))
    (F : TangleDiagram (S ⊕ Y)) (z : TangleSpace k (fun _ : Y => SiteKind.asterisk)) :
    HEq (gluingPairing k κ hy (of k κ F) z) (gluingPairing k κ' hy' (of k κ' F) z) := by
  subst h
  rfl

variable (k β) in
/-- The series in the edges of a diagram. -/
theorem substitutedEdges_eq (D : TangleDiagram Unit) {n : ℕ} (c : Fin n → HalfEdge D.V D.L)
    (hc : D.graph.IsSpreadByDegree c) (N : ℕ) :
    substitutedEdges k β D c N = edgeInserted k β (fun _ => SiteKind.asterisk) N D := by
  rw [edgeInserted_eq k β _ N hc]
  have e : (fun _ => SiteKind.asterisk) = cutKinds (fun _ : Unit => SiteKind.asterisk) n
      SiteKind.asterisk := funext fun s => by rcases s with s | s <;> rfl
  rw [substitutedEdges, seriesAtCuts, cutValue]
  congr 1
  exact eq_of_heq (gluingPairing_heq e (fun _ => Or.inl rfl) (cutKinds_inr _) (D.cutEdges c) _)

variable (hβ : IsTwoLegged k β)

/-- **The edge substitution of a two-legged series.** -/
theorem isEdgeInsertion_iff
    {Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} :
    IsEdgeInsertion k β Ψ ↔ Ψ = edgeMap hβ := by
  constructor
  · intro h
    refine eq_edgeMap hβ h.1 fun D N => ?_
    obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
    exact (h.2 D c hc N).trans (substitutedEdges_eq k β D c hc N)
  · rintro rfl
    exact ⟨fun N => ⟨N, fun x hx => edgeMap_mem_degreeGE hβ hx⟩, fun D n c hc N =>
      (component_edgeMap_of hβ D N).trans (substitutedEdges_eq k β D c hc N).symm⟩

include hβ in
/-- **There is exactly one edge substitution** of a two-legged series. -/
theorem existsUnique_isEdgeInsertion : ∃! Ψ, IsEdgeInsertion k β Ψ :=
  ⟨edgeMap hβ, (isEdgeInsertion_iff hβ).mpr rfl, fun _ h => (isEdgeInsertion_iff hβ).mp h⟩

end Jacobi

end
