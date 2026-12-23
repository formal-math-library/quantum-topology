/-
The tube around the core of the solid torus in the directions of longitude and positive meridian.
-/
import Canon.Lemmas.Skein.LensSpace.Shell

/-!
# The tube around the core

The thickened torus parametrises the complement of the core of the open solid torus: the first
circle runs along the core, the second around it from the annulus upwards, and the line points to
the core.  The second circle is then the meridian of linking number `+1` with the core.

## Main definitions and results

* `FurtherTheory.AlgebraicCable.tube`, with `contMDiff_tube`, `injective_tube`, `preserves_tube`.
* `FurtherTheory.AlgebraicCable.tube_eq_shell`: it is `Skein.Lens.shell` after a half turn.
-/

noncomputable section

namespace FurtherTheory.AlgebraicCable

open scoped Manifold ContDiff
open Skein Function

/-- The point of the open solid torus at the place `l` of the core, in the direction `m` of the
meridian disc and at the distance `e ^ (-t)` from the core, for `((l, m), t)` in the thickened
torus.  The directions turn from the annulus upwards. -/
def tube (x : (Circle × Circle) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1, Real.exp (-x.2) * (x.1.2 : ℂ).re), Real.exp (-x.2) * (x.1.2 : ℂ).im)

/-- The half turn of the thickened torus that reverses the second circle and the line. -/
def halfTurn (x : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  ((x.1.1, x.1.2⁻¹), -x.2)

/-- The tube is the shell after the half turn. -/
theorem tube_eq_shell : tube = Lens.shell ∘ halfTurn := by
  funext x
  simp [tube, halfTurn, Lens.shell]

/-- The half turn is smooth. -/
theorem contMDiff_halfTurn : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ halfTurn :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_inv (𝓡 1) ∞).comp (contMDiff_snd.comp contMDiff_fst))).prodMk contMDiff_snd.neg

/-- The half turn is injective. -/
theorem injective_halfTurn : Injective halfTurn :=
  Involutive.injective fun x => by simp [halfTurn]

/-- The half turn preserves the orientation. -/
theorem preserves_halfTurn : (thickenedOrientation Surface.torusOrientation).Preserves
    (thickenedOrientation Surface.torusOrientation) halfTurn := by
  intro q
  obtain ⟨p, rfl⟩ := Lens.surjective_torusCover q
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun q => !₂[q 0, -q 1, -q 2]
      map_add' := fun q q' => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r q => by ext i; fin_cases i <;> simp }
  have hL : 0 < LinearMap.det L := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, L]
  refine Manifold.Orientation.PreservesAt.of_comp_right (Lens.preserves_torusCover p) ?_
    (contMDiff_halfTurn.mdifferentiableAt (by simp))
    (Lens.contMDiff_torusCover.mdifferentiableAt (by simp))
  rw [show halfTurn ∘ Lens.torusCover = Lens.torusCover ∘ LinearMap.toContinuousLinearMap L from
    funext fun p => by simp [halfTurn, L, Lens.torusCover_apply, Circle.exp_neg]]
  exact Manifold.Orientation.PreservesAt.comp (Lens.preserves_torusCover _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [(LinearMap.toContinuousLinearMap L).fderiv]; exact hL))
    (Lens.contMDiff_torusCover.mdifferentiableAt (by simp))
    (((LinearMap.toContinuousLinearMap L).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- The tube is smooth. -/
theorem contMDiff_tube : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ tube :=
  tube_eq_shell ▸ Lens.contMDiff_shell.comp contMDiff_halfTurn

/-- The tube is injective. -/
theorem injective_tube : Injective tube :=
  tube_eq_shell ▸ Lens.injective_shell.comp injective_halfTurn

/-- The tube preserves the orientation. -/
theorem preserves_tube : (thickenedOrientation Surface.torusOrientation).Preserves
    (thickenedOrientation annulusOrientation) tube := by
  rw [tube_eq_shell]
  exact fun x => Manifold.Orientation.PreservesAt.comp (Lens.preserves_shell (halfTurn x))
    (preserves_halfTurn x) (Lens.contMDiff_shell.mdifferentiableAt (by simp))
    (contMDiff_halfTurn.mdifferentiableAt (by simp))

end FurtherTheory.AlgebraicCable

end
