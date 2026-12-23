/-
The tube around a cable of the core is glued from the boundary of the solid torus.
-/
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Tube
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction
import Canon.Lemmas.Homfly.FramedSkein.Cables.Reversal

/-!
# Cables of the core as curves glued to the boundary

The neighbourhood of the curve of class `m L + n M` on a torus around the core, with `M` the
meridian of linking number `+1`, is embedded in the solid torus by the tube.  The induced map of
skeins is the action of the decorated curve of slope `(m, -n)` on the empty link, for the twisted
action, in which `(0, 1)` is the opposite meridian.

## Main results

* `FurtherTheory.AlgebraicCable.map_tube_eq_boundaryAction`: the twisted action.
* `FurtherTheory.AlgebraicCable.map_tube_eq_coreAction`: the action with the core along `(0, 1)`.
-/

noncomputable section

namespace FurtherTheory.AlgebraicCable

open scoped Manifold ContDiff
open Skein Function Homfly Homfly.FramedAnnulus Homfly.TorusPlacement Homfly.Cables

variable (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)

/-- The neighbourhood of the cable is embedded smoothly. -/
theorem contMDiff_tube_slopeEmbedding :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (tube ∘ slopeEmbedding γ) :=
  contMDiff_tube.comp (contMDiff_slopeEmbedding γ)

/-- The embedding of the neighbourhood of the cable is injective. -/
theorem injective_tube_slopeEmbedding : Injective (tube ∘ slopeEmbedding γ) :=
  injective_tube.comp (injective_slopeEmbedding γ)

/-- The embedding of the neighbourhood of the cable preserves the orientations. -/
theorem preserves_tube_slopeEmbedding :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      (tube ∘ slopeEmbedding γ) := fun x =>
  Manifold.Orientation.PreservesAt.comp (preserves_tube (slopeEmbedding γ x))
    (preserves_slopeEmbedding γ x) (contMDiff_tube.mdifferentiableAt (by simp))
    ((contMDiff_slopeEmbedding γ).mdifferentiableAt (by simp))

/-- The matrix with the signs of its mixed entries changed: conjugation by the reflection. -/
def conjugate : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    simpa [Matrix.det_fin_two] using h⟩

/-- The tube after the embedding of a slope is the shell after that of the reflected slope, up to
a half turn of the thickened annulus. -/
theorem tube_slopeEmbedding (p : (Circle × ℝ) × ℝ) :
    tube (slopeEmbedding γ p) =
      Lens.shell (slopeEmbedding (conjugate γ) (flipUp (flipAcross p))) := by
  simp [tube_eq_shell, halfTurn, slopeEmbedding, thickMatrix, conjugate, flipUp, flipAcross,
    axisAnnulus, Circle.exp_neg, mul_comm]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The map which the neighbourhood of the cable induces is the shell of the decoration along the
reflected slope. -/
theorem map_tube_eq_shellMap {γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h₀ : γ' 0 0 = γ 0 0)
    (h₁ : γ' 1 0 = -γ 1 0) (x : FramedSkeinAlgebra annulusOrientation a z δ) :
    FramedSkein.map a z δ (contMDiff_tube_slopeEmbedding γ) (injective_tube_slopeEmbedding γ)
        (preserves_tube_slopeEmbedding γ) x =
      shellMap a z δ (TorusAlgebra.decorate a z δ γ' x) := by
  rw [TorusAlgebra.decorate_congr (γ := conjugate γ) (γ' := γ') h₀ h₁]
  have h := LinearMap.congr_fun (FramedSkein.hom_ext
    (f := FramedSkein.map a z δ (contMDiff_tube_slopeEmbedding γ)
      (injective_tube_slopeEmbedding γ) (preserves_tube_slopeEmbedding γ))
    (g := (shellMap a z δ).comp ((TorusAlgebra.decorate a z δ (conjugate γ)).comp
      ((FramedSkein.map a z δ contMDiff_flipUp injective_flipUp preserves_flipUp).comp
        (Cables.flip a z δ)))) fun n b hb => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Cables.flip,
        FramedSkein.map_mk, FramedSkein.map_mk, FramedSkein.map_mk,
        TorusAlgebra.decorate_mk_bands, shellMap, FramedSkein.map_mk]
      congr 1
      funext i p
      exact tube_slopeEmbedding γ (b i p)) x
  rw [h, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_flipUp_eq,
    Cables.flip_flip]

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The map which the neighbourhood of the cable induces is the twisted action of the decorated
curve of slope `(m, -n)` on the empty link. -/
theorem map_tube_eq_boundaryAction {γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = -γ 1 0) (x : AnnulusAlgebra v s) :
    FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation annulusOrientation) _ _ _ (contMDiff_tube_slopeEmbedding γ)
        (injective_tube_slopeEmbedding γ) (preserves_tube_slopeEmbedding γ) x =
      boundaryAction v s (TorusAlgebra.decorate _ _ _ γ' x) 1 := by
  rw [boundaryAction_eq_collarAction]
  exact (map_tube_eq_shellMap γ _ _ _ h₀ h₁ x).trans (collarAction_shell_one _ _ _ _).symm

/-- The map which the neighbourhood of the cable induces is the action of the decorated curve of
slope `(n, m)` on the empty link, when the core lies in the direction `(0, 1)` and `(1, 0)` is the
meridian of linking number `+1`. -/
theorem map_tube_eq_coreAction {γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 1 0) (h₁ : γ' 1 0 = γ 0 0) (x : AnnulusAlgebra v s) :
    FramedSkein.map (o := thickenedOrientation annulusOrientation)
        (o' := thickenedOrientation annulusOrientation) _ _ _ (contMDiff_tube_slopeEmbedding γ)
        (injective_tube_slopeEmbedding γ) (preserves_tube_slopeEmbedding γ) x =
      coreAction v s (TorusAlgebra.decorate _ _ _ γ' x) 1 := by
  have h : coreAction v s (TorusAlgebra.decorate _ _ _ γ' x) =
      FramedSkein.collarAction _ _ _ Lens.isCollarOfEnd_shell
        (TorusAlgebra.decorate _ _ _ (coreTurn * γ') x) := by
    rw [coreAction_eq_comp]
    exact congrArg (FramedSkein.collarAction _ _ _ Lens.isCollarOfEnd_shell)
      (TorusAlgebra.mappingClassMap_decorate coreTurn γ' x)
  have hγ : ∀ i j, (coreTurn * γ') i j = coreTurn i 0 * γ' 0 j + coreTurn i 1 * γ' 1 j :=
    fun i j => by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]
  refine (map_tube_eq_shellMap γ _ _ _ ?_ ?_ x).trans (collarAction_shell_one _ _ _ _).symm
  · rw [hγ, h₁]
    simp [coreTurn]
  · rw [hγ, h₀]
    simp [coreTurn]

end FurtherTheory.AlgebraicCable

end
