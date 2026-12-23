import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedPair
import Canon.Lemmas.FurtherNotions.SkeinFloer.TangentCocycles

/-!
# The symplectic form of the twisted character variety is the cup product

A tangent vector of the twisted character variety at the class of `ρ` is the derivative of a family
of representations, and gives the cocycle `γ ↦ dρ(γ) ρ(γ)⁻¹` with values in `Ad ρ`.

## Main results

* `FurtherTheory.LagrangianFloer.TwistedCharacterVariety.form_eq_iff_exists_cupProduct`: the
  symplectic form is the cup product of these cocycles, followed by the trace form and evaluated on
  the surface.
-/

open CharacterVariety Manifold
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer.TwistedCharacterVariety

open FarTopology.SkeinFloer hiding Coord

variable {n : ℕ}

/-- **The symplectic form of the twisted character variety is the cup product of cocycles**,
followed by the trace form.  Two directions of a holomorphic family `ρ` of representations give the
cocycles `a γ = dρ(γ) ρ(γ)⁻¹` and `b`, and `(γ, δ) ↦ tr (a γ * Ad ρ(γ) (b δ))` is a `2`-cocycle.  On
the free group of the surface without a point it is the coboundary of a function `h`, and the value
of `h` at the loop around the point is that of the `2`-cocycle on the closed surface. -/
theorem form_eq_iff_exists_cupProduct {m : ℕ}
    {ρ : Coord m → TwistedRep (MulEquiv.refl (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))))} {t : Coord m}
    (hρ : ContDiffAt ℂ ω (fun t => (ρ t).matrices) t) (v w : Coord m) (c : ℂ) :
    form n (mk (ρ t))
        ![mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t v,
          mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t w] = c ↔
      ∃ h : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) → ℂ, h (Surface.surfaceRelator (n + 1)) = c ∧
        ∀ γ δ, h (γ * δ) - h γ - h δ =
          (fderiv ℂ (fun t => ((ρ t).1 γ).1) t v * ((ρ t).1 γ)⁻¹.1 *
            (((ρ t).1 γ).1 * (fderiv ℂ (fun t => ((ρ t).1 δ).1) t w * ((ρ t).1 δ)⁻¹.1) *
              ((ρ t).1 γ)⁻¹.1)).trace := by
  have hR := analyticAt_apply (R := fun t => (ρ t).1) (.refl _) hρ.analyticAt
  have key : ∀ h : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) → ℂ,
      (∀ γ δ, h (γ * δ) - h γ - h δ =
        traceCup (ρ t).1 (familyCocycle (fun t => (ρ t).1) t v)
          (familyCocycle (fun t => (ρ t).1) t w) γ δ) →
      form n (mk (ρ t))
        ![mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t v,
          mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t w] =
        h (Surface.surfaceRelator (n + 1)) := fun h hh =>
    ((FurtherNotions.isTwistedCharacterVariety_form n).2.2 m ρ t hρ |>.2 v w).trans
      (FurtherNotions.twistedSurfaceForm_eq_of_traceCup (.refl _) hR (fun t => (ρ t).2) hh)
  constructor
  · rintro rfl
    obtain ⟨h, hh⟩ := exists_traceCup_eq (.refl _) hR v w
    exact ⟨h, (key h fun γ δ => (congrFun₂ hh γ δ).symm).symm,
      fun γ δ => (congrFun₂ hh γ δ).symm⟩
  · rintro ⟨h, rfl, hh⟩
    exact key h hh

end FurtherTheory.LagrangianFloer.TwistedCharacterVariety

end
