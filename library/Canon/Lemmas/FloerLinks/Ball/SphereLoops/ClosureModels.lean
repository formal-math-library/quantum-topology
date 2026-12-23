/-
Turned arcs on drawn closures of braid words give models on all components of all links.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.DrawnClosure
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedGraphsRotated
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedModels

/-!
# Models of turned arcs from drawn closures

By Alexander's theorem a component of a link is carried to the component of a closed braid that
passes the outermost position, and a link on which the closure is drawn is such a closed braid.
So it is enough to have, for each word, a turned arc through that position whose link, its axes
exchanged cyclically, is drawn by the closure.

## Main definitions and results

* `FloerLinks.SphereLoops.HasClosureModels`: such links for all closed braids.
* `FloerLinks.SphereLoops.hasTurnedModels_of_closureModels`: they give models.
-/

open scoped Manifold ContDiff
open Knot Set CategoryTheory GlFoam GlFoam.BraidDrawing FoamCat

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L L' L'' : Link (𝓡 3) E₃ n}

/-- Isotopies one after the other renumber one after the other. -/
theorem endPerm_trans (f : Link.Isotopy L L') (g : Link.Isotopy L' L'') (i : Fin n) :
    (f.trans g).endPerm i = g.endPerm (f.endPerm i) := by
  have h1 := ((f.trans g).endParam_spec i).2.2.2 0
  have h2 : (f.trans g).toFun 1 = f.follow g 1 := by
    show (if (1 : ℝ) ≤ 1 / 2 then f.toFun (2 * 1) else f.follow g (2 * 1 - 1)) = _
    rw [if_neg (by norm_num)]
    norm_num
  rw [h2, Link.Isotopy.follow_apply, (g.endParam_spec _).2.2.2] at h1
  exact (L''.injective h1).1.symm

variable {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- For every closed braid with a component in the outermost slot there is a turned arc, on the
component through that position of a link that is drawn by the closure after the cyclic exchange
of the axes, whose full turn the values forget. -/
def HasClosureModels : Prop :=
  ∀ (r : ℕ) (w : List (Fin (r - 1) × Bool)) (f : Fin n → Fin r) (B : Link (𝓡 3) E₃ n),
    Braid.IsClosedBraidFrom w f B → ∀ c, (f c : ℕ) = 0 →
      ∃ (L M : Link (𝓡 3) E₃ n) (i : Fin n) (a b : ℝ) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
        IsTurnedArc L i a b ∧ (∀ j θ, M j θ = cycleMap (L j θ)) ∧ Draws (diagram w) M h ∧
          (∃ θ, planeProj (M i θ) = h (node w 0 (f c))) ∧
          ∃ e : Link.Isotopy L L, FixesOffArc e i a b ∧
            (∀ t, ∀ θ ∈ Icc a b,
              e.toFun t i θ = Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L i θ)) ∧
            Ψ.map e = 𝟙 _

variable {Ψ}

/-- **Models from drawn closures.** -/
theorem hasTurnedModels_of_closureModels (hM : HasClosureModels Ψ) : HasTurnedModels Ψ := by
  intro K i
  obtain ⟨r, w, f, B, g₁, hB, hzero⟩ := K.exists_isotopy_closedBraid_slot_zero i
  obtain ⟨L, M, i₀, a, b, h, hL, hcycle, hd, ⟨θ, hθ⟩, hturn⟩ := hM r w f B hB _ hzero
  obtain ⟨g₂, hg₂⟩ := exists_isotopy_of_draws hB hd
  have hLM : L.IsotopicB M := ⟨diagonalMotion.move L, diagonalMotion.isLinkFamily_move L,
    diagonalMotion.move_eq_self L diagonalTurn_zero,
    Link.ext fun j t => (diagonalTurn_one _).trans (hcycle j t).symm⟩
  obtain ⟨g₃, hg₃⟩ := Link.exists_isotopy_endPerm (σ := Equiv.refl (Fin n)) hLM.symm
  refine ⟨L, (g₁.trans g₂).trans g₃, a, b, ?_⟩
  rw [endPerm_trans, endPerm_trans, hg₂ _ i₀ θ hθ, hg₃]
  exact ⟨hL, hturn⟩

end FloerLinks.SphereLoops

end
