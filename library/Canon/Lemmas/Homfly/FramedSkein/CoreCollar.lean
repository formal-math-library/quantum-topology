/-
The collar of the boundary of the solid torus with the core along the second circle.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Canon.Lemmas.Skein.LensSpace.ShellCollar

/-!
# The boundary of the solid torus, the core along the second circle

The thickened annulus `(S¹ × ℝ) × ℝ` is an open solid torus: its meridian discs are the planes of
the last two coordinates, its core is the circle through their centres.  Its boundary torus is
parametrised so that the curve `(0, 1)` runs along the core and the curve `(1, 0)` is a meridian.

## Main results

* `Homfly.FramedAnnulus.coreCollar`: the collar of the boundary in this parametrisation.
* `Homfly.FramedAnnulus.isCollarOfEnd_coreCollar`: it is an end collar.
* `Homfly.FramedAnnulus.coreCollar_eq`: it is the shell after a turn of the torus.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Skein TorusPlacement

/-- The collar of the boundary of the solid torus for which `(0, 1)` runs along the core and
`(1, 0)` is a meridian: the point `(x, y)` of the torus at the height `t` goes to the point
`exp t • x` of the meridian disc over the point `y` of the core. -/
def coreCollar (p : (Circle × Circle) × ℝ) : (Circle × ℝ) × ℝ :=
  ((p.1.2, Real.exp p.2 * (p.1.1 : ℂ).re), Real.exp p.2 * (p.1.1 : ℂ).im)

/-- The turn of the torus which takes `(1, 0)` to `(0, -1)` and `(0, 1)` to `(1, 0)`. -/
def coreTurn : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- The collar is the shell after a turn of the torus. -/
theorem coreCollar_eq : coreCollar = Lens.shell ∘ thickMatrix coreTurn := by
  funext p
  simp [coreCollar, coreTurn, thickMatrix, Lens.shell]

/-- The collar is an end collar of the solid torus. -/
theorem isCollarOfEnd_coreCollar :
    IsCollarOfEnd Surface.torusOrientation (thickenedOrientation annulusOrientation)
      coreCollar := by
  let f := Torus.slDiffeo Surface.torusOrientation coreTurn
  let Φ : Diffeomorph ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Circle × Circle) (Circle × Circle) ∞ :=
    ⟨f.1.toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩
  rw [coreCollar_eq]
  exact Lens.isCollarOfEnd_shell.comp_prodMap Φ f.2.1.1.2.2

end Homfly.FramedAnnulus
