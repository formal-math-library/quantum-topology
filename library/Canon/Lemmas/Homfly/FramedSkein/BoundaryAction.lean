/-
The actions on the skein of the solid torus are gluings along the shell.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.FramedSkein.CoreCollarAction

/-!
# The actions along the shell

The shell puts the first circle of the boundary torus along the core of the solid torus.  The action
with the core in the direction `(0, 1)` is the gluing along the shell after a turn of the torus, and
its twist by `(m, n) ↦ (-n, m)` is the gluing along the shell itself.

* `Homfly.FramedAnnulus.coreAction_eq_comp`.
* `Homfly.FramedAnnulus.boundaryAction_eq_collarAction`.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open TorusPlacement TorusAlgebra Skein

variable {K : Type*} [Field K] (v s : Kˣ)

/-- With the core in the direction `(0, 1)` the action is the gluing along the shell after a turn of
the torus. -/
theorem coreAction_eq_comp :
    coreAction v s = (FramedSkein.collarAction _ _ _ Lens.isCollarOfEnd_shell).comp
      (mappingClassMap _ _ _ coreTurn) :=
  collarAction_coreCollar _ _ _

/-- The twisted action is the gluing along the shell collar. -/
theorem boundaryAction_eq_collarAction :
    boundaryAction v s = FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have h : coreTurn * γ = 1 := by
    refine Subtype.ext ?_
    show (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, -1; 1, 0] = 1
    simp [Matrix.one_fin_two]
  refine LinearMap.ext fun x => ?_
  rw [boundaryAction, coreAction_eq_comp]
  refine congrArg (FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell)
    (((map_thickMatrix_product coreTurn γ x).symm.trans ?_).trans (map_thickMatrix_id x))
  rw [h]

end Homfly.FramedAnnulus
