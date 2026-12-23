/-
Isotopies of the torus on the surface with the torus in the place of a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions

/-!
# Motions of the torus on the sewn surface

An isotopy of the torus with the disc at the puncture at rest, continued by the identity, is an
isotopy of the surface with the torus in the place of a disc.  Its end carries circles off the disc,
with one more on the torus, to the same circles with the image of the last one.

## Main definition

* `FurtherProofs.FloerNaturality.NeckPlace.torusMotion`: the end of the isotopy.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.isTrivial_torusMotion`: it is isotopic to the identity.
* `FurtherProofs.FloerNaturality.NeckPlace.family_addCircle`: the images of the circles.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FloerTheory.AbsoluteGrading FurtherProofs.NeckTriangles
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}

/-- An isotopy of the torus with the disc at rest, continued by the identity. -/
theorem IsTorusMotion.exists_isotopy {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    (hσ : IsTorusMotion σ) : ∃ Φ : ℝ → ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ModelSurface c => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ t, ∀ x ∈ (oldMap c).target, Φ t x = x) ∧
      Φ 1 = extendTorusDiffeomorph hσ.eq_self hc := by
  obtain ⟨Ψ, hΨ, h0, h1, h2⟩ := id hσ
  refine ⟨fun t => extendTorusDiffeomorph (h2 t) hc, fun ⟨t, q⟩ => ?_, fun x => ?_,
    fun t x hx => extendTorusMap_oldMap (h2 t) hx, Diffeomorph.ext fun x => ?_⟩
  · rcases mem_oldMap_target_or c q with hq | hq
    · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((isOpen_univ.prod (oldMap c).open_target).mem_nhds ⟨trivial, hq⟩)
          fun p hp => extendTorusMap_oldMap (h2 p.1) hp.2)
    · have h3 := (contMDiffOn_real (contMDiffOn_newMap c).2).contMDiffAt
        ((newMap c).open_target.mem_nhds hq)
      have h4 := (contMDiffOn_real (contMDiffOn_newMap c).1).contMDiffAt
        ((newMap c).open_source.mem_nhds
          (mapsTo_newMap_source hc (Ψ t).injective (h2 t) ((newMap c).map_target hq)))
      exact (h4.comp (t, q) ((hΨ _).comp (t, q) (contMDiffAt_fst.prodMk
        (h3.comp (t, q) contMDiffAt_snd)))).congr_of_eventuallyEq (eventually_of_mem
          ((isOpen_univ.prod (newMap c).open_target).mem_nhds ⟨trivial, hq⟩)
            fun p hp => if_pos hp.2)
  · rcases mem_oldMap_target_or c x with hx | hx
    · exact extendTorusMap_oldMap (h2 0) hx
    · refine (if_pos hx).trans ?_
      rw [h0, (newMap c).right_inv hx]
  · exact congrArg (fun g => extendTorusMap c g x) (funext h1)

namespace NeckPlace

variable {E : PointedDiagram} (N : NeckPlace E) {c : BoundaryCoordinates E.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) (hσ : IsTorusMotion σ)

/-- The end of an isotopy of the torus, continued by the identity. -/
def torusMotion : SurfaceMotion (N.model hc) where
  map := extendTorusDiffeomorph hσ.eq_self hc.target
  isOrientationPreservingOn := (torusMarking hc.target hσ.eq_self).isOrientationPreservingOn
  comp_w := funext fun k => extendTorusDiffeomorph_oldMap hσ.eq_self hc.target
    (hc.mem_oldMap_source fun h => disjoint_left.1 N.disjoint h.1 (.inr ⟨k, rfl⟩))

/-- It is isotopic to the identity. -/
theorem isTrivial_torusMotion : (N.torusMotion hc hσ).IsTrivial := by
  obtain ⟨Φ, hΦ, h0, h1, h2⟩ := hσ.exists_isotopy hc.target
  refine ⟨Φ, ⟨hΦ, h0, fun _ _ h => (h trivial).elim, fun t => ?_⟩, h2⟩
  rintro _ ⟨k, rfl⟩
  exact h1 t _ ((oldMap c).map_source
    (hc.mem_oldMap_source fun h => disjoint_left.1 N.disjoint h.1 (.inr ⟨k, rfl⟩)))

/-- The images of circles off the disc with one more on the torus. -/
theorem family_addCircle {a : CircleFamily E} (ha : N.Misses a) {δ : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source) :
    (N.torusMotion hc hσ).family (N.addCircle hc a δ) = N.addCircle hc a (σ ∘ δ) := by
  have h₀ : ∀ δ, N.addCircle hc a δ (Fin.last _) = newMap c ∘ δ := fun δ =>
    Fin.snoc_last (α := fun _ => Circle → ModelSurface c) _ _
  have h₁ : ∀ δ i, N.addCircle hc a δ (Fin.castSucc i) = oldMap c ∘ a i := fun δ i =>
    Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) _ _ i
  refine funext (Fin.lastCases ?_ fun i => ?_)
  · simp only [SurfaceMotion.family, h₀]
    exact funext fun t => extendTorusDiffeomorph_newMap hσ.eq_self hc.target
      (mem_newMap_source hc.target (hδ t))
  · simp only [SurfaceMotion.family, h₁]
    exact funext fun t => extendTorusDiffeomorph_oldMap hσ.eq_self hc.target
      (hc.mem_oldMap_source fun h => ha i t h.1)

end NeckPlace

end FurtherProofs.FloerNaturality
