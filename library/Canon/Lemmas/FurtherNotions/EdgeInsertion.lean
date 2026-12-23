/-
Edge insertion on open diagrams is the substitution for chords on the circle.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Lescop

/-!
# Edge insertion and the substitution for chords

## Main results

* `Jacobi.isEdgeInsertion_iff_isPerChordSubstitution`: under the symmetrization, Lescop's map of
  open diagrams is the substitution for chords.
-/

noncomputable section

namespace Jacobi

open TangleSpace

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- Let `ψ` be the map of diagrams on the circle that the symmetrization `χ` makes of a map `Ψ` of
open diagrams, `ψ ∘ χ = χ ∘ Ψ`.  Then `Ψ` is Lescop's map for a two-legged series `β` exactly if `ψ`
puts `β` in the place of every chord of a chord diagram. -/
theorem isEdgeInsertion_iff_isPerChordSubstitution (hβ : IsTwoLegged k β)
    {Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    {ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (h : ∀ x, ψ (completedSymmetrization k x) = completedSymmetrization k (Ψ x)) :
    IsEdgeInsertion k β Ψ ↔ IsPerChordSubstitution k β ψ := by
  refine ⟨fun hΨ => (isLescopAutomorphism_iff hβ).1 ⟨Ψ, hΨ, h⟩, fun hψ => ?_⟩
  obtain ⟨Ψ', hΨ', h'⟩ := (isLescopAutomorphism_iff hβ).2 hψ
  convert hΨ'
  exact LinearMap.ext fun x => (completedSymmetrization_bijective k).1 ((h x).symm.trans (h' x))

end Jacobi
