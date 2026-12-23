import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Shears as isotopies

The translations of the real line, taken together over all times, form a diffeomorphism of
`ℝ × ℝ` which keeps the time: the shear `(t, x) ↦ (t, x + t * c)`. The same shear in the first
coordinate of a product `ℝ × N` slides the product along its first factor.
-/

open scoped Manifold ContDiff

namespace Manifold

/-- The shear `(t, x) ↦ (t, x + t * c)` of the plane, as a diffeomorphism: at time `t` it is the
translation of the real line by `t * c`. -/
noncomputable def shear (c : ℝ) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (ℝ × ℝ) where
  toFun p := (p.1, p.2 + p.1 * c)
  invFun p := (p.1, p.2 - p.1 * c)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add (contMDiff_fst.mul contMDiff_const))
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub (contMDiff_fst.mul contMDiff_const))

/-- The value of the shear of the plane. -/
theorem shear_apply (c : ℝ) (p : ℝ × ℝ) : shear c p = (p.1, p.2 + p.1 * c) :=
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) (N : Type*) [TopologicalSpace N] [ChartedSpace G N]

/-- The shear `(t, (x, y)) ↦ (t, (x + t * c, y))` of `ℝ × (ℝ × N)`, as a diffeomorphism: at time
`t` it slides the product `ℝ × N` along its first factor by `t * c`. -/
noncomputable def shearProd (c : ℝ) :
    (ℝ × (ℝ × N)) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J), 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)⟯
      (ℝ × (ℝ × N)) where
  toFun p := (p.1, (p.2.1 + p.1 * c, p.2.2))
  invFun p := (p.1, (p.2.1 - p.1 * c, p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk
    ((((contMDiff_fst.comp contMDiff_snd).add (contMDiff_fst.mul contMDiff_const))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    ((((contMDiff_fst.comp contMDiff_snd).sub (contMDiff_fst.mul contMDiff_const))).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- The value of the shear of `ℝ × (ℝ × N)`. -/
theorem shearProd_apply (c : ℝ) (p : ℝ × (ℝ × N)) :
    shearProd J N c p = (p.1, (p.2.1 + p.1 * c, p.2.2)) :=
  rfl

end Manifold
