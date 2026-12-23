/-
Curves in `ℝ × ℂ` and their images under smooth maps into a 3-manifold.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Curves in the open solid torus

The open solid torus is parametrized by `ℝ × ℂ`.  This file collects the facts about curves
`t ↦ (c₁ t, c₂ t)` in `ℝ × ℂ` and about maps of `ℝ × ℂ` into a 3-manifold that are used to build
knots from tubular neighbourhoods: the image of a regular curve under a smooth map with injective
differential is a regular curve, and for maps into `ℝ³` smoothness and the differential may be
computed in the sense of calculus.

The lemmas live in the namespace `Knot.Tube`; they do not depend on the definition of a tube.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The derivative of `θ ↦ e^{iθ}`. -/
theorem hasDerivAt_cexp_mul_I (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I))
      (Complex.exp (θ * Complex.I) * Complex.I) θ := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
  simpa using h

/-- The curve `θ ↦ e^{iθ}` is smooth. -/
theorem contDiff_cexp_mul_I : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (θ * Complex.I) := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => (θ : ℂ) * Complex.I :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact h.cexp

/-- A curve `t ↦ (c₁ t, c₂ t)` in `ℝ × ℂ` with non-zero velocity is carried by a smooth map with
injective differential to a curve in `M` whose differential does not vanish. -/
theorem mfderiv_comp_ne_zero {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
    {c₁ : ℝ → ℝ} {c₂ : ℝ → ℂ} {a : ℝ} {b : ℂ} {t : ℝ} (h₁ : HasDerivAt c₁ a t)
    (h₂ : HasDerivAt c₂ b t) (hab : a ≠ 0 ∨ b ≠ 0)
    (hinj : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (c₁ t, c₂ t))) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (c₁ t, c₂ t)) t ≠ 0 := by
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (c₁ t, c₂ t) :=
    (hf.mdifferentiable (by simp)) _
  have hd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c₁ t := h₁.differentiableAt.mdifferentiableAt
  have hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ t := h₂.differentiableAt.mdifferentiableAt
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t => (c₁ t, c₂ t)) t :=
    hd₁.prodMk hd₂
  have hcm : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t => (c₁ t, c₂ t)) t =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c₁ t).prod (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ t) :=
    mfderiv_prodMk hd₁ hd₂
  intro h0
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun t => (c₁ t, c₂ t)) t =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (c₁ t, c₂ t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun t => (c₁ t, c₂ t)) t) :=
    mfderiv_comp t hfd hcd
  have h0' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ fun t => (c₁ t, c₂ t)) t = 0 := h0
  rw [h1, hcm] at h0'
  have h2 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (c₁ t, c₂ t))
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c₁ t) (1 : ℝ), (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ t) (1 : ℝ)) = 0 :=
    congrArg (fun φ => φ (1 : ℝ)) h0'
  have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c₁ t) (1 : ℝ) = a := by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c₁ t = fderiv ℝ c₁ t := mfderiv_eq_fderiv
    exact (congrArg (fun φ : ℝ →L[ℝ] ℝ => φ (1 : ℝ)) e).trans h₁.deriv
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ t) (1 : ℝ) = b := by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ t = fderiv ℝ c₂ t := mfderiv_eq_fderiv
    exact (congrArg (fun φ : ℝ →L[ℝ] ℂ => φ (1 : ℝ)) e).trans h₂.deriv
  rw [h3, h4] at h2
  have h5 : (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (c₁ t, c₂ t)) (a, b) =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (c₁ t, c₂ t)) 0 := by
    rw [h2, map_zero]
  have h6 : ((a, b) : ℝ × ℂ) = 0 := hinj h5
  rcases hab with ha | hb
  · exact ha (congrArg Prod.fst h6)
  · exact hb (congrArg Prod.snd h6)

/-- A smooth curve `t ↦ (c₁ t, c₂ t)` in `ℝ × ℂ` is carried by a smooth map to a smooth curve
in `M`. -/
theorem contMDiff_comp_curve {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {c₁ : ℝ → ℝ} {c₂ : ℝ → ℂ}
    (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => f (c₁ t, c₂ t)) :=
  hf.comp (h₁.contMDiff.prodMk h₂.contMDiff)

/-- A map of `ℝ × ℂ` into `ℝ³` that is smooth in the sense of calculus is smooth as a map of
manifolds. -/
theorem contMDiff_of_contDiff {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hF.contMDiff

/-- For a map of `ℝ × ℂ` into `ℝ³` the differential as a map of manifolds is the derivative in
the sense of calculus. -/
theorem mfderiv_eq_fderiv_of_euclidean (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) F p = fderiv ℝ F p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_eq_fderiv

end Tube

end Knot
