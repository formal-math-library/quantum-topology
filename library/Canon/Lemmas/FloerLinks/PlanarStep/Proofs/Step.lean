/-
The isotopy steps of movies are planar events.
-/
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly
import Canon.Lemmas.FloerLinks.PlanarStep.Motion
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent

/-!
# Isotopy steps as planar events

Along an isotopy step the diagram of the first link is carried by homeomorphisms of the plane, so
the step is one planar event between the drawing of the first link and the same diagram, moved, on
the last link, and the map of this event is that of the constant isotopy.

## Main results

* `FloerLinks.PlanarStep.holdsOnSteps_isotopy`: what holds of planar events holds of isotopy
  steps.
* `FloerLinks.PlanarStep.hasStepMaps_isotopy`: isotopy steps have maps.
-/

noncomputable section

open FoamCat Knot Set
open scoped Manifold ContDiff

namespace FloerLinks.PlanarStep

/-- What holds of planar events holds of isotopy steps, if links in general position can be
drawn. -/
theorem holdsOnSteps_isotopy {N : ℕ} {P : ∀ ⦃X Y : DrawnLink⦄, LinkCobordism X.link Y.link → Prop}
    (hP : MovieExist.HoldsOnPlanarEvents P N)
    (hdraw : ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), D.IsProjectionOf L →
      ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
        D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L h) :
    MovieExist.HoldsOnSteps P .isotopy := by
  intro X Y F G E s hs hreal _
  obtain ⟨kind, rest⟩ := s
  simp only [MovieStep.kind] at hs
  subst hs
  obtain ⟨Φ, e, htr, hreg, -⟩ : IsIsotopyStep F G E (MoveKind.isotopy, rest) := hreal
  obtain ⟨D, h, hu, hap, hD⟩ := hdraw F.n F.link F.diagram F.isProjectionOf
  obtain ⟨Γ, φ, hΓ, hΓ0, hφ, hφc, hφ0, hΓF⟩ := exists_planeMotion htr.1 hreg
  have hdraws : ∀ t ∈ Icc (0 : ℝ) 1, Draws D (Φ t) (h.trans (Γ t)) := fun t ht =>
    draws_motion (htr.2.1.symm ▸ hD) (fun i => (htr.1 i).continuous) hreg hΓ hΓ0 hφ hφc hφ0
      hΓF ht
  let A : DrawnLink := ⟨D, hu, hap, F.n, F.link, h, hD⟩
  let B : DrawnLink := ⟨D, hu, hap, F.n, Φ 1, h.trans (Γ 1), hdraws 1 ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨T, hT⟩ := E.exists_sameFrames_of_isSliceAt (M₀ := A.link) (M₁ := B.link)
    E.toSlab.slice_zero (htr.isSliceAt_toSlab ⟨zero_le_one, le_rfl⟩)
  obtain ⟨C, hC, -⟩ := exists_isotopyMap_refl (N := N) hu
  refine ⟨A, B, T, hT, hP T _ ⟨PlaneIsotopy.refl, Equiv.refl _, C, Φ, fun t => h.trans (Γ t),
    hC.isIsotopyMap, rfl, ⟨htr.1, fun t ht x => ?_⟩, ?_, hdraws, fun x _ => hΓ0 (h x),
    fun x _ => rfl⟩⟩
  · rw [← hT.carrier_eq]
    exact htr.2.2.2 t ht x
  · exact hΓ.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))

/-- Isotopy steps have maps, if links in general position can be drawn. -/
theorem hasStepMaps_isotopy (N : ℕ) (k : Type) [CommRing k]
    (hdraw : ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (P : Diagram.PlaneDiagram n), P.IsProjectionOf L →
      ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
        D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L h) :
    MovieExist.HasStepMaps N k .isotopy :=
  holdsOnSteps_isotopy MovieExist.holdsOnPlanarEvents_hasMovieMap hdraw

end FloerLinks.PlanarStep

end
