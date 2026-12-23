/-
The map of closed diagrams that corresponds to the edge substitution.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Exists
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.EdgeSubstitution.Symmetrized
import Canon.Lemmas.Jacobi.EdgeSubstitution.Unique
import Canon.Lemmas.Jacobi.GlueStrut

/-!
# Lescop's automorphism of closed diagrams

The map of diagrams on the circle that corresponds, under the symmetrization, to a two-legged series
put into the edges of open diagrams, puts the series into the edges of closed diagrams.  So it is
the substitution of the series for chords.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} (hβ : IsTwoLegged k β)

/-- **The symmetrization carries the one insertion into edges to the other.** -/
theorem closedEdgeMap_completedSymmetrization
    (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    closedEdgeMap hβ (completedSymmetrization k x) = completedSymmetrization k (edgeMap hβ x) := by
  refine GradedCompletion.ext fun N => ?_
  rw [closedEdgeMap, component_ofParts, completedSymmetrization, component_mapL, edgeMap,
    component_ofParts, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [component_mapL]
  exact (symmetrizationAt_insertEdges _ _ β N _ _ _).symm

include hβ in
/-- **Lescop's automorphism is the substitution for chords.** -/
theorem isLescopAutomorphism_iff
    {ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))} :
    IsLescopAutomorphism k β ψ ↔ IsPerChordSubstitution k β ψ := by
  constructor
  · rintro ⟨Ψ, hΨ, h⟩
    obtain rfl := (isEdgeInsertion_iff hβ).mp hΨ
    have e : ψ = closedEdgeMap hβ := LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := (completedSymmetrization_bijective k).2 y
      rw [h, closedEdgeMap_completedSymmetrization]
    rw [e]
    exact isPerChordSubstitution_closedEdgeMap hβ
  · intro h
    rw [IsPerChordSubstitution.unique (isPerChordSubstitution_closedEdgeMap hβ) h]
    exact ⟨edgeMap hβ, (isEdgeInsertion_iff hβ).mpr rfl,
      closedEdgeMap_completedSymmetrization hβ⟩

include hβ in
/-- **The substitution of `β` for chords is `χ ∘ Ψ ∘ χ⁻¹`**, where `χ` is the symmetrization and `Ψ`
is Lescop's map, written out: it is continuous and puts `β` into edges of open diagrams, as often
into each component as its degree says, whichever edges these are. -/
theorem isPerChordSubstitution_iff_exists_edges
    {ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))} :
    IsPerChordSubstitution k β ψ ↔
      ∃ Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
          GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)),
        (∀ N, ∃ M, ∀ x ∈ degreeGE _ M, Ψ x ∈ degreeGE _ N) ∧
        (∀ (D : TangleDiagram Unit) {n : ℕ} (c : Fin n → HalfEdge D.V D.L),
          (∀ a, 2 * Nat.card {i // D.graph.Linked a (vertexOf (c i))} =
            Nat.card {b // D.graph.Linked a b}) →
          ∀ N, component _ N (Ψ (ofHomogeneous _ D.degree ⟨of k _ D, of_mem_degreePart k _ D⟩)) =
            substitutedEdges k β D c N) ∧
        ∀ x, ψ (completedSymmetrization k x) = completedSymmetrization k (Ψ x) :=
  (isLescopAutomorphism_iff hβ).symm.trans
    ⟨fun ⟨Ψ, h, e⟩ => ⟨Ψ, h.1, h.2, e⟩, fun ⟨Ψ, h₁, h₂, e⟩ => ⟨Ψ, ⟨h₁, h₂⟩, e⟩⟩

include hβ in
/-- **There is exactly one Lescop automorphism** of a two-legged series. -/
theorem existsUnique_isLescopAutomorphism : ∃! ψ, IsLescopAutomorphism k β ψ := by
  obtain ⟨ψ, hψ⟩ := exists_isPerChordSubstitution hβ
  exact ⟨ψ, (isLescopAutomorphism_iff hβ).mpr hψ, fun _ h =>
    hψ.unique ((isLescopAutomorphism_iff hβ).mp h)⟩

include hβ in
/-- A two-legged series begins with a multiple of the strut. -/
theorem IsTwoLegged.exists_component_one :
    ∃ r : k, component _ 1 β = r • of k _ SmallDiagram.strut := by
  have h : Submodule.span k {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧
      Fintype.card D.L = 2 ∧ D.degree = 1 ∧ x = of k (fun _ : Unit => SiteKind.asterisk) D} ≤
      Submodule.span k {of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, -, hL, hD, rfl⟩
    have hV : Fintype.card D.V = 0 := by
      rcases D.card_of_degree_eq_one hD with h | h
      · exact h.1
      · omega
    exact Submodule.mem_span_singleton.mpr ⟨1, (one_smul _ _).trans
      (of_iso (SmallDiagram.iso_strut_of_card _ D hV hL)).symm⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h (hβ 1))
  exact ⟨r, hr.symm⟩

include hβ in
/-- A two-legged series is `r s + ⋯`, `s` the strut. -/
theorem IsTwoLegged.sub_smul_openStrut_mem {r : k}
    (h : component _ 1 β = r • of k _ SmallDiagram.strut) :
    β - r • openStrut k ∈ degreeGE (degreePart k (fun _ : Unit => SiteKind.asterisk)) 2 := by
  refine mem_degreeGE.mpr fun d hd => ?_
  rw [component_sub', map_smul, component_openStrut]
  interval_cases d
  · rw [hβ.component_zero, if_neg zero_ne_one, smul_zero, sub_zero]
  · rw [h, if_pos rfl, sub_self]

end Jacobi

end
