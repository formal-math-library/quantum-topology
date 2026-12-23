/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Analysis.Complex.Basic

/-!
# The action of a group on the functions on it by translation

A group `G` acts on the algebra of the complex functions on `G` by `(g · f)(x) = f(g⁻¹ x)`.
The modules with a compatible action of `G` over this algebra are the vector bundles over `G`
with an action of `G` covering the left translations; such a bundle is determined by its fibre
at the identity.
-/

namespace KTheory

/-- The action of a group `G` on the algebra of the complex functions on `G` by left
translation: `(g · f)(x) = f(g⁻¹ x)`. -/
def translationAction (G : Type*) [Group G] : G →* ((G → ℂ) →ₐ[ℂ] (G → ℂ)) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_one' := by
    ext f x
    change f (1⁻¹ * x) = f x
    rw [inv_one, one_mul]
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- The translate by `g` of a function `f` on the group is the function `x ↦ f (g⁻¹ x)`. -/
@[simp]
theorem translationAction_apply {G : Type*} [Group G] (g : G) (f : G → ℂ) (x : G) :
    translationAction G g f x = f (g⁻¹ * x) :=
  rfl

end KTheory
