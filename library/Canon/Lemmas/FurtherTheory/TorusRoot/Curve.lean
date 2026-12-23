/-
The involution of a spectral curve on the square torus.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.TorusRoot.SpectralCurve

/-!
# A spectral curve of genus one with a translation as its involution

## Main results

* `FurtherTheory.TorusRoot.isInversion`: its involution.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold ContDiff

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open SquareTorus

attribute [local instance] riemannSurface

/-- The translation is the involution of the curve. -/
theorem isInversion : IsInversion x ℓ translation where
  contMDiff := contMDiff_translation
  involutive q := by
    obtain ⟨z, rfl⟩ : ∃ z, proj z = q := ⟨_, proj_lift q⟩
    rw [translation_proj, translation_proj, show z + 1 / 2 + 1 / 2 = z + 1 by ring, proj_add,
      proj_one, add_zero]
  map_x := x_add_half
  map_ℓ q := by
    rw [ℓ, ℓ, translation, add_sub_right_comm, x_add_half]

end FurtherTheory.TorusRoot

end
