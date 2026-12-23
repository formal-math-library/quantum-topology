/-
The presentation of the group of the standard surface of the proofs.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.Generation
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Published2.SurfacePresentation

/-!
# The presentation of the group of the standard surface

`Canon.StandardSurface.presentation g` maps the group with generators `(i, 0)`, `(i, 1)`, for
`i < g`, and the product of their commutators as relator to the fundamental group of the standard
surface of genus `g`, by the classes of the standard loops.  It is the official presentation
`Published2.SurfacePresentation.presentation` by these classes, up to the names of the generators.

## Main results

* `Published2.Links.Surface.isPresentation_loops`: the standard loops present the group.
* `Published2.Links.Surface.exists_presentation_eq`: the two presentations agree.
-/

noncomputable section

namespace Published2.Links.Surface

open Canon.StandardSurface Canon.SurfaceWord FiniteTypeFoundations

/-- The standard loops of the standard surface of genus `g` generate its fundamental group, and all
relations between them follow from the product of the commutators. -/
theorem isPresentation_loops (g : ℕ) :
    (FreeGroup.lift (Sum.elim (fun i => (loops g).standard g (i, 0))
      fun i => (loops g).standard g (i, 1))).IsPresentation {SurfaceGroup.relator g} := by
  have h : JohnsonKernel.loopMarking g = FreeGroup.lift (Sum.elim
      (fun i => (loops g).standard g (i, 0)) fun i => (loops g).standard g (i, 1)) :=
    congrArg FreeGroup.lift (funext fun u => by rcases u with i | i <;> rfl)
  rw [← h, ← Goldman.surfaceRelator_eq_relator]
  exact JohnsonKernel.loopMarking_surjective_ker

/-- **The presentations agree.**  Up to the names of the generators, the presentation of the
fundamental group of the standard surface by its standard loops is the official one. -/
theorem exists_presentation_eq (g : ℕ) : ∃ e : PresentedGroup {orientableWord g} ≃* SurfaceGroup g,
    (∀ i, e (PresentedGroup.of (i, 0)) = PresentedGroup.of (Sum.inl i) ∧
      e (PresentedGroup.of (i, 1)) = PresentedGroup.of (Sum.inr i)) ∧
    ∀ z, presentation g z =
      SurfacePresentation.presentation _ _ (isPresentation_loops g) (e z) := by
  set p := SurfacePresentation.presentation _ _ (isPresentation_loops g)
  have h0 : ∀ l, presentation g (PresentedGroup.of l) = (loops g).standard g l := fun _ =>
    FreeGroup.lift_apply_of
  have h1 : ∀ l, p (PresentedGroup.of l) = Sum.elim (fun i => (loops g).standard g (i, 0))
      (fun i => (loops g).standard g (i, 1)) l := fun _ => FreeGroup.lift_apply_of
  exact ⟨(MulEquiv.ofBijective (presentation g) (bijective_presentation g)).trans p.symm,
    fun i => ⟨p.symm_apply_eq.2 ((h0 _).trans (h1 (.inl i)).symm),
      p.symm_apply_eq.2 ((h0 _).trans (h1 (.inr i)).symm)⟩, fun z => (p.apply_symm_apply _).symm⟩

end Published2.Links.Surface
