/-
Framings of links given by tubes in the proofs.
-/
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Links2.Proofs.Knot.OpenTubeFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.CoreLoops
import Canon.Published2.TubeFraming

/-!
# Framings given by tubes

In the proofs open tubes about the components of a link of `ℝ³` frame the link by their transversal
velocities, `Canon.Link.IsOpenTubeFamily.framedTubes`, and one component framed in this way is
`Canon.Link.IsOpenTubeFamily.framedKnot`.  These are the official framed links given by the same
tubular neighbourhood.

## Main statements

* `Published2.Links.TubeFraming.ofPeriodOneFramed_framedTubes`
* `Published2.Links.TubeFraming.ofPeriodOneFramed_framedKnot`
-/

open scoped Manifold

namespace Published2.Links.TubeFraming

open Published2.TubeFraming OpenTubeFamily

variable {n : ℕ} {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The transversal velocity does not depend on the period in which a tube is read. -/
theorem fderiv_tubeEquiv_symm (hτ : L.IsOpenTubeFamily τ) (e : Fin n ≃ Fin L.numComponents)
    (i : Fin n) (t : ℝ) :
    fderiv ℝ (((tubeEquiv L e).symm ⟨τ, hτ⟩).toFun i) (t, 0) (0, 1) =
      Canon.Link.tubeVector τ (e i) ((2 * Real.pi)⁻¹ * t) := by
  have h : ((tubeEquiv L e).symm ⟨τ, hτ⟩).toFun i =
      τ (e i) ∘ ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ) := rfl
  rw [h, fderiv_comp _ ((hτ.smooth _).differentiable (by simp) _)
    (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
  simp [Canon.Link.tubeVector]

/-- **Framings given by tubes.**  A link of `ℝ³` framed by its tubes in the sense of the proofs,
read in period `2π` with its components numbered by `e`, is the official framed link given by the
tubular neighbourhood with the same maps. -/
theorem ofPeriodOneFramed_framedTubes (hτ : L.IsOpenTubeFamily τ)
    (e : Fin n ≃ Fin L.numComponents) :
    Knot.FramedLink.ofPeriodOneFramed hτ.framedTubes e =
      framedLink ((tubeEquiv L e).symm ⟨τ, hτ⟩) :=
  Knot.FramedLink.ext' (fun _ _ => rfl) fun i t => (fderiv_tubeEquiv_symm hτ e i t).symm

/-- The `i`-th component, framed by its tube in the sense of the proofs, is the `i`-th component of
the official framed link. -/
theorem ofPeriodOneFramed_framedKnot (hτ : L.IsOpenTubeFamily τ)
    (e : Fin n ≃ Fin L.numComponents) (i : Fin n) :
    Knot.FramedLink.ofPeriodOneFramed (hτ.framedKnot (e i)) (Equiv.refl (Fin 1)) =
      component (framedLink ((tubeEquiv L e).symm ⟨τ, hτ⟩)) i :=
  Knot.FramedLink.ext' (fun _ _ => rfl) fun _ t => (fderiv_tubeEquiv_symm hτ e i t).symm

end Published2.Links.TubeFraming
