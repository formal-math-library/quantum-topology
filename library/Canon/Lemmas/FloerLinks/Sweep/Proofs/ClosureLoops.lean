/-
Staged loops on drawn closures of braid words give turned models.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.ClosureModels
import Canon.Lemmas.FloerLinks.Sweep.Proofs.WindowChain

/-!
# Turned models from carried staged loops

A full turn has the value of a staged loop of swung arcs.  If the staged loop, its axes exchanged
cyclically, moves a link on which the closure of a word is drawn and is a carried step that marks
every crossing and tracks every arc, then this value is the identity.

## Main definitions and results

* `FloerLinks.Sweep.HasStagedLoops`: carried staged loops for all closed braids.
* `FloerLinks.Sweep.hasTurnedModels_of_stagedLoops`: they give models of turned arcs.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat Knot Set CategoryTheory
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Every closed braid with a component in the outermost slot has a turned arc with a radius on
the corresponding component of a link drawn by the closure, and a staged loop of the arc that is
homotopic to its full turn and is carried with all crossings marked and all arcs tracked. -/
def HasStagedLoops (N n : ℕ) (k : Type) [CommRing k] : Prop :=
  ∀ (r : ℕ) (w : List (Fin (r - 1) × Bool)) (f : Fin n → Fin r)
    (B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    Braid.IsClosedBraidFrom w f B → ∀ c, (f c : ℕ) = 0 →
    ∃ (L M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (a b : ℝ) (ρ : ℝ → ℝ)
      (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hu : (diagram w).IsUncoloured) (ha : CrossingsApart (diagram w))
      (hd : Draws (diagram w) M h),
      IsTurnedArc L i a b ∧ IsArcRadius L i a b ρ ∧ (∀ j θ, M j θ = cycleMap (L j θ)) ∧
        (∃ θ, planeProj (M i θ) = h (node w 0 (f c))) ∧
        ∃ g : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) ∧ (∀ t z, 1 ≤ ‖g t z‖) ∧
          (∀ z, g 0 z = 1) ∧ (∀ z, g 1 z = 1) ∧
          (∀ t z, ∀ s : ℝ, 0 ≤ s → g t z ≠ -(s • turnDirection t)) ∧
          ∃ (Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hQ : Link.IsLinkFamily Q)
            (h0 : Q 0 = M) (h1 : Q 1 = M),
            (∀ t j θ, OffArc i a b j θ → Q t j θ = cycleMap (L j θ)) ∧
            (∀ t, ∀ θ ∈ Icc a b, Q t i θ = cycleMap (swungPoint (g t (L i θ 2)) (L i θ))) ∧
            ∃ (P : Type) (π : P → (diagram w).Piece), (∀ p, IsArcPiece p → ∃ q, π q = p) ∧
              IsCarriedIsotopy N k ⟨diagram w, h, hu, ha, hd⟩ ⟨diagram w, h, hu, ha, hd⟩ id id π π
                (Link.Isotopy.alongTo hQ h0 h1)

/-- **Models of turned arcs from carried staged loops.** -/
theorem hasTurnedModels_of_stagedLoops {N n : ℕ} {k : Type} [CommRing k] (hN : 1 ≤ N)
    (hM : Ball.HasOneMovieMap N k) (hL : Ball.HasLinkMaps N k) (hS : HasStagedLoops N n k) :
    HasTurnedModels (Ball.linkFunctor hL n) := by
  refine hasTurnedModels_of_closureModels fun r w f B hB c hc => ?_
  obtain ⟨L, M, i, a, b, ρ, h, hu, ha, hd, hL', hρ, hcycle, hθ, g, hg, hg1, hstart, hend, hopp,
    Q, hQ, h0, h1, hoff, hon, P, π, hπ, hcarried⟩ := hS r w f B hB c hc
  obtain ⟨e, hfix, hturn⟩ := hL'.exists_fullTurn hρ
  refine ⟨L, M, i, a, b, h, hL', hcycle, hd, hθ, e, hfix, hturn, ?_⟩
  refine hL'.map_eq_id_of_cycled (Ψ := Ball.linkFunctor hL n) hfix hturn hg hg1 hstart hend hopp
    hQ h0 h1 hoff hon ?_
  rw [Link.IsotopyFunctor.segTo_eq_map]
  exact map_eq_id_of_isCarriedIsotopy hN hM hL hπ hcarried

end FloerLinks.Sweep
