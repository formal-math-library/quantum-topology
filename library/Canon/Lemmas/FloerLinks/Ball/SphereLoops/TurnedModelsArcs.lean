/-
Values that forget the turns of models of turned arcs forget the turns of all turned arcs.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedMeridian
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedModels

/-!
# All turned arcs from models

The turns of an arc are forgotten exactly when the meridians of its component are, and this
depends only on the isotopy class of the link with the component.  So one model of each class
suffices.

## Main results

* `FloerLinks.SphereLoops.hasTurnedArcs_of_models`.
-/

open scoped Manifold ContDiff
open Knot Metric Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}

/-- **Models of turned arcs suffice.** -/
theorem hasTurnedArcs_of_models (hM : HasTurnedModels Ψ) : HasTurnedArcs Ψ := by
  intro L i a b hL f hfix hturn
  obtain ⟨N, g, a', b', hN, f', hfix', hturn', hid⟩ := hM L i
  refine (map_eq_id_iff_meridiansForgotten hL f hfix hturn 0).2 ?_
  have hg : Link.IsLinkFamily fun t => (g.toFun t).toSphere := fun j =>
    contMDiff_stereoInv.comp (g.contMDiff' j)
  have h0 : g.toFun 0 = L := by
    obtain ⟨ε, hε, hs⟩ := g.start'
    exact hs 0 hε
  have hmove := meridiansForgotten_congr (Ψ := Ψ) hg (i := i) (θ := fun _ => (0 : ℝ))
    contDiff_const
  rw [h0] at hmove
  obtain ⟨σ, φ, hσ⟩ := g.isReparametrization'
  have hrep : N.toSphere.IsReparametrization (g.toFun 1).toSphere :=
    ⟨σ, φ, fun m => ⟨(hσ m).1, (hσ m).2.1, (hσ m).2.2.1, fun s =>
      congrArg stereoInv ((hσ m).2.2.2 s)⟩⟩
  exact hmove.2 (MeridiansForgotten.of_isReparametrization hrep
    (congrArg stereoInv ((g.endParam_spec i).2.2.2 0))
    ((map_eq_id_iff_meridiansForgotten hN f' hfix' hturn' _).1 hid))

end FloerLinks.SphereLoops

end
