import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Rules

/-!
# Germ colourings are official colourings

The proof of the invariance of the state sum describes a colouring of a projection by the change of
the colours near each point of the surface (`SurfaceKnot.Family.IsGermColouring`). Wherever the
projection is generic these are exactly the official colourings of the sheets of the broken surface
diagram, and the bijection of the proof between colourings of legs and germ colourings compares two
descriptions of the same official colouring.

## Main definitions

* `Published2.Links.SurfaceKnot.germEquiv`: official colourings as germ colourings.

## Main results

* `Published2.Links.SurfaceKnot.isGermColouring_iff`: germ colourings are official colourings.
* `Published2.Links.SurfaceKnot.colouringEquivGerm_eq`: the bijection of the proof.
-/

noncomputable section

open Set Quandles

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  {e : Family A} {t : ℝ} {X : Type*} [Quandle X]

/-- **Germ colourings.** For every family of surfaces and every time at which the projection is
generic, a function on the surface is a germ colouring exactly when it gives the colours of an
official colouring of the broken surface diagram. -/
theorem isGermColouring_iff (hgen : (member e t).HasGenericProjection) (c : M → X) :
    e.IsGermColouring t c ↔ ∃ C : (member e t).Colouring X, C.colour = c := by
  have hfin : {a | ¬ e.IsImmersedAt t a}.Finite := finite_branch_rest e hgen
  refine ⟨fun hc => ?_, fun h =>
    ((obeysRules_iff hgen c).2 h).isGermColouring (isRegularAt hgen) hfin⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (Surface A) := ⟨fun a => isEmptyElim (c a)⟩
    exact ⟨⟨c, fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a⟩, rfl⟩
  · obtain ⟨R, hR⟩ := e.exists_isBelow (isCompact_singleton (x := t))
    obtain ⟨K, hK⟩ := hc.exists_colouring (isRegularAt hgen) hfin (hR t rfl)
    exact ⟨colouringEquiv e hgen (hR t rfl) K, funext fun a =>
      (colour_colouringEquiv e hgen (hR t rfl) K a).trans (Family.Colouring.colour_eq (hK a))⟩

/-- Official colourings as germ colourings, by their colours. -/
def germEquiv (hgen : (member e t).HasGenericProjection) :
    (member e t).Colouring X ≃ {c : M → X // e.IsGermColouring t c} :=
  Equiv.ofBijective (fun C => ⟨C.colour, (isGermColouring_iff hgen C.colour).2 ⟨C, rfl⟩⟩)
    ⟨fun C C' h => by
      cases C
      cases C'
      congr
      exact congrArg Subtype.val h,
    fun c => ((isGermColouring_iff hgen c.1).1 c.2).imp fun _ h => Subtype.ext h⟩

/-- **The bijection between colourings of legs and germ colourings.** At every time at which the
projection is generic the bijection of the proof takes a colouring of legs to the germ colouring
that gives the same official colouring. -/
theorem colouringEquivGerm_eq [Nonempty X] {R : ℝ} (hgen : (member e t).HasGenericProjection)
    (hR : ∀ a, e.level t a ≤ R) (H : e.Ambient) (h : e.IsRegularAt t)
    (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) :
    h.colouringEquivGerm (X := X) H hR hfin = (colouringEquiv e hgen hR).trans (germEquiv hgen) :=
  Equiv.ext fun K => Subtype.ext (funext fun a => (colour_colouringEquiv e hgen hR K a).symm)

end Published2.Links.SurfaceKnot
