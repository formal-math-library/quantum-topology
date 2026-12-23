/-
Smooth knots as links in the proofs.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TurnedFieldCrossing
import Canon.Published2.SmoothKnot

/-!
# Smooth knots as links

In the proofs a regular closed curve in `ℝ³` without double points is read as a link of one
component, `Canon.Link.ofCurve`.  It is the official link of the smooth embedding of the circle that
runs along the curve, and all these official links come from such curves.

## Main statements

* `Published2.Links.SmoothKnot.exists_ofPeriodOne_ofCurve_eq`
* `Published2.Links.SmoothKnot.exists_toLink_eq`
-/

open Function
open scoped Manifold ContDiff Real

namespace Published2.Links.SmoothKnot

/-- **Smooth knots as links.**  The link of one component given in the proofs by a regular closed
curve `γ` of period one is the official link of a smooth embedding `δ` of the circle, the one with
`δ (exp (2πit)) = γ t`. -/
theorem exists_ofPeriodOne_ofCurve_eq {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hp : Periodic γ 1) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) :
    ∃ (δ : Circle → EuclideanSpace ℝ (Fin 3)) (h₁ : ContMDiff (𝓡 1) (𝓡 3) ∞ δ)
      (h₂ : Injective δ) (h₃ : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 3) δ z)),
      (∀ t, δ (Circle.exp (2 * π * t)) = γ t) ∧
        Knot.Link.ofPeriodOne (Canon.Link.ofCurve γ hγ hp hd hinj) (Equiv.refl (Fin 1)) =
          SmoothKnot.toLink δ h₁ h₂ h₃ := by
  set L := Knot.Link.ofPeriodOne (Canon.Link.ofCurve γ hγ hp hd hinj) (Equiv.refl (Fin 1))
  have h (t : ℝ) : Manifold.circleDescent (L 0) (Circle.exp t) = L 0 t :=
    Manifold.circleDescent_exp (L.periodic 0) t
  have h₁ := Manifold.contMDiff_circleDescent (L.contMDiff 0) (L.periodic 0)
  refine ⟨Manifold.circleDescent (L 0), h₁, Manifold.injective_circleDescent fun s t hst =>
    (L.injective hst).2, fun z => ?_, fun t => ?_, Knot.Link.ext fun i t => ?_⟩
  · rw [← Circle.exp_arg z]
    refine Manifold.injective_mfderiv_of_comp_circleExp (h₁.mdifferentiableAt (by simp)) ?_
    rw [show Manifold.circleDescent (L 0) ∘ Circle.exp = L 0 from funext h]
    exact L.mfderiv_ne_zero 0 _
  · rw [h]
    exact congrArg γ (inv_mul_cancel_left₀ (by positivity) t)
  · rw [Subsingleton.elim i 0]
    exact (h t).symm

/-- Every official link of a smooth knot `δ` in `ℝ³` is the link given in the proofs by the closed
curve `t ↦ δ (exp (2πit))`. -/
theorem exists_toLink_eq {δ : Circle → EuclideanSpace ℝ (Fin 3)} (h₁ : ContMDiff (𝓡 1) (𝓡 3) ∞ δ)
    (h₂ : Injective δ) (h₃ : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 3) δ z)) :
    ∃ hγ hp hd hinj, SmoothKnot.toLink δ h₁ h₂ h₃ =
      Knot.Link.ofPeriodOne (Canon.Link.ofCurve (fun t => δ (Circle.exp (2 * π * t))) hγ hp hd hinj)
        (Equiv.refl (Fin 1)) := by
  set L := (SmoothKnot.toLink δ h₁ h₂ h₃).toPeriodOne
  let i : Fin L.numComponents := (0 : Fin 1)
  exact ⟨L.smooth i, L.periodic i, L.deriv_ne_zero i, fun s t h => (L.eq_imp i i s t h).2,
    (Knot.Link.ofPeriodOne_toPeriodOne _).symm⟩

end Published2.Links.SmoothKnot
