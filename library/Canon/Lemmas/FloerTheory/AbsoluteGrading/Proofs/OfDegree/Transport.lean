/-
Torsion of generators along pointed diffeomorphisms.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusTransport

/-!
# Torsion along pointed diffeomorphisms

An orientation preserving diffeomorphism of pointed diagrams keeps relative degrees, so a
generator has torsion when its image has.

## Main results

* `FloerTheory.AbsoluteGrading.hasDegreeDifference_iff_of_isPointedDiffeomorphism`: relative degrees.
* `FloerTheory.AbsoluteGrading.isTorsionAt_of_isPointedDiffeomorphism`: the source has torsion.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **Relative degrees along a pointed diffeomorphism** are kept. -/
theorem hasDegreeDifference_iff_of_isPointedDiffeomorphism {D D' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e)
    (h : D'.d = D.d) {x x' : D.Generator} {y y' : D'.Generator} {q q' : Fin D.d → D.Surface}
    (hx : x.1 = SymmetricProductSpace.mk q)
    (hy : y.1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i)))
    (hx' : x'.1 = SymmetricProductSpace.mk q')
    (hy' : y'.1 = SymmetricProductSpace.mk fun i => e (q' (Fin.cast h i))) (m : ℤ) :
    D'.HasDegreeDifference y y' m ↔ D.HasDegreeDifference x x' m := by
  obtain ⟨g', k', d', hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨hor, hl, hu, hw⟩ := he
  dsimp only at h
  subst h
  let σ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T := Diffeomorph.refl 𝓘(ℂ) T ∞
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq (σ := ⇑σ) σ.injective
    (γ := (D.pushforward e hor).lower) (D.pushforward e hor).lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq (σ := ⇑σ) σ.injective
    (γ := (D.pushforward e hor).upper) (D.pushforward e hor).upper_disjoint hud' hu
  have hgy : ∀ {x : D.Generator} {q : Fin D.d → D.Surface}, x.1 = SymmetricProductSpace.mk q →
      (Transport.generatorMap ha hb (D.pushGenerator e hor x)).1 =
        SymmetricProductSpace.mk fun i => e (q i) := fun {x q} hx => by
    refine (Transport.coe_generatorMap ha hb _).trans ?_
    show Transport.symMap σ (SymFamily.symmetricMap e x.1) = _
    rw [hx, SymFamily.symmetricMap_mk, Transport.symMap_mk]
    rfl
  rw [← Subtype.ext ((hgy hx).trans hy.symm), ← Subtype.ext ((hgy hx').trans hy'.symm)]
  refine (hasDegreeDifference_iff_of_biholomorphism (σ := σ) (D := D.pushforward e hor)
    (D' := ⟨g', k', D.d, hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
      hwn', hlc', huc'⟩)
    hl hu ?_ (Transport.generatorMap ha hb) (fun _ z q hz => ?_) _ _ m).trans
      (D.hasDegreeDifference_pushforward_iff e hor x x' m)
  · show σ '' range (⇑e ∘ D.w) = _
    rw [range_comp, hw]
    exact image_id _
  · rw [Transport.coe_generatorMap, hz, Transport.symMap_mk]
    rfl

/-- **Torsion comes back along a pointed diffeomorphism.** -/
theorem isTorsionAt_of_isPointedDiffeomorphism {D D' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e)
    (h : D'.d = D.d) {x : D.Generator} {y : D'.Generator} {q : Fin D.d → D.Surface}
    (hx : x.1 = SymmetricProductSpace.mk q)
    (hy : y.1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i)))
    (ht : IsTorsionAt D' y) : IsTorsionAt D x := fun m hm =>
  ht m ((hasDegreeDifference_iff_of_isPointedDiffeomorphism he h hx hy hx hy m).2 hm)

end FloerTheory.AbsoluteGrading

end
