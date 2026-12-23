/-
The diffeomorphisms of space times time that translate every level.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Translations of the levels

For a smooth function `β` of the height and a vector `e` of a normed space `F`, the map
`(x, t) ↦ (x + β t • e, t)` is a diffeomorphism of `F × ℝ`.  It translates the level `t` by
`β t • e`, so it is a translation of the space if `β` is constant, and it fixes the levels at which
`β` vanishes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The diffeomorphism `(x, t) ↦ (x + β t • e, t)` of `F × ℝ`. -/
def heightShear (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (e : F) :
    (F × ℝ) ≃ₘ[ℝ] (F × ℝ) where
  toFun p := (p.1 + β p.2 • e, p.2)
  invFun p := (p.1 - β p.2 • e, p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := ((contDiff_fst.add ((hβ.comp contDiff_snd).smul contDiff_const)).prodMk
    contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.sub ((hβ.comp contDiff_snd).smul contDiff_const)).prodMk
    contDiff_snd).contMDiff

@[simp] theorem heightShear_apply (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (e : F) (p : F × ℝ) :
    heightShear β hβ e p = (p.1 + β p.2 • e, p.2) := rfl

@[simp] theorem heightShear_symm_apply (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (e : F) (p : F × ℝ) :
    (heightShear β hβ e).symm p = (p.1 - β p.2 • e, p.2) := rfl

/-- The differential of the translation of the levels keeps horizontal vectors. -/
theorem fderiv_heightShear_horizontal (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (e : F) (p : F × ℝ)
    (v : F) : fderiv ℝ (heightShear β hβ e) p (v, 0) = (v, 0) := by
  have hb : HasFDerivAt (fun q : F × ℝ => β q.2 • e) _ p :=
    ((((hβ.differentiable (by simp)).differentiableAt (x := p.2)).hasDerivAt.hasFDerivAt).comp p
      hasFDerivAt_snd).smul_const e
  rw [show fderiv ℝ (heightShear β hβ e) p = _ from
    ((hasFDerivAt_fst.add hb).prodMk hasFDerivAt_snd).fderiv]
  simp

end Published3
