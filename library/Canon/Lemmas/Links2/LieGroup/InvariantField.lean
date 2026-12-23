/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/GroupLieAlgebra.lean
  Copyright (c) 2024 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
/-
Left translations of a Lie group and left-invariant vector fields.
-/
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Left translations of a Lie group

For a group with a multiplication of class `C¹` the differential at the identity of the left
translation by `g` is a linear isomorphism of the tangent space at the identity with the tangent
space at `g`, and the left-invariant vector fields are continuous.

## Main definitions and results

* `Published2.LieGroup.translationEquiv`: the differential at the identity of the left
  translation by `g`, as a linear isomorphism.
* `Published2.LieGroup.continuous_mulInvariantVectorField`: left-invariant vector fields are
  continuous.
-/

open Bundle
open scoped Manifold

noncomputable section

namespace Published2.LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 1 G]

/-- A left translation of a Lie group is differentiable. -/
theorem mdifferentiable_mul_left (g : G) : MDifferentiable I I (g * · : G → G) :=
  (contMDiff_mul_left (I := I) (n := 1)).mdifferentiable one_ne_zero

/-- The chain rule for two left translations: the differential of the translation by `g * h` is
the composite of those of the translations by `h` and by `g`. -/
theorem mfderiv_mul_left_mul_left (g h : G) {k l : G} (hl : h * k = l) (v : TangentSpace I k) :
    (mfderiv I I (g * · : G → G) l (mfderiv I I (h * · : G → G) k v : E) : E) =
      mfderiv I I (g * h * · : G → G) k v := by
  subst hl
  have hcomp : (g * h * · : G → G) = (g * ·) ∘ (h * ·) := funext fun x => mul_assoc g h x
  rw [hcomp, mfderiv_comp k (mdifferentiable_mul_left g _) (mdifferentiable_mul_left h k)]
  rfl

omit [LieGroup I 1 G] in
/-- The differential of the translation by the identity is the identity. -/
theorem mfderiv_mul_left_of_eq_one {g : G} (hg : g = 1) (k : G) (v : TangentSpace I k) :
    (mfderiv I I (g * · : G → G) k v : E) = v := by
  have h : (g * · : G → G) = id := funext fun x => by rw [hg, one_mul, id]
  rw [h, mfderiv_id]
  rfl

/-- The differential at the identity of the left translation by `g`, as a linear isomorphism of
the tangent space at the identity with the tangent space at `g`.  The inverse is the differential
at `g` of the translation by `g⁻¹`. -/
def translationEquiv (g : G) : GroupLieAlgebra I G ≃ₗ[ℝ] TangentSpace I g where
  toFun v := mulInvariantVectorField v g
  map_add' v w := by
    exact congrFun (mulInvariantVectorField_add v w) g
  map_smul' c v := congrFun (mulInvariantVectorField_smul c v) g
  invFun w := mfderiv I I (g⁻¹ * · : G → G) g w
  left_inv v := by
    exact (mfderiv_mul_left_mul_left (I := I) g⁻¹ g (mul_one g) v).trans
      (mfderiv_mul_left_of_eq_one (inv_mul_cancel g) 1 v)
  right_inv w := by
    exact (mfderiv_mul_left_mul_left (I := I) g g⁻¹ (inv_mul_cancel g) w).trans
      (mfderiv_mul_left_of_eq_one (mul_inv_cancel g) g w)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left-invariant vector fields of a Lie group are continuous. -/
theorem continuous_mulInvariantVectorField (v : GroupLieAlgebra I G) :
    Continuous fun g : G => (⟨g, mulInvariantVectorField v g⟩ : TangentBundle I G) := by
  let fg : G → TangentBundle I G := fun g ↦ TotalSpace.mk' E g 0
  have sfg : CMDiff 0 fg := contMDiff_zeroSection _ _
  let fv : G → TangentBundle I G := fun _ ↦ TotalSpace.mk' E 1 v
  have sfv : CMDiff 0 fv := contMDiff_const
  let F₁ : G → (TangentBundle I G × TangentBundle I G) := fun g ↦ (fg g, fv g)
  have S₁ : CMDiff 0 F₁ := sfg.prodMk sfv
  let F₂ : (TangentBundle I G × TangentBundle I G) → TangentBundle (I.prod I) (G × G) :=
    (equivTangentBundleProd I G I G).symm
  have S₂ : CMDiff 0 F₂ := contMDiff_equivTangentBundleProd_symm
  let F₃ : TangentBundle (I.prod I) (G × G) → TangentBundle I G :=
    tangentMap% (fun (p : G × G) ↦ p.1 * p.2)
  have S₃ : CMDiff 0 F₃ :=
    ContMDiff.contMDiff_tangentMap (contMDiff_mul I 1) (m := 0) (by simp)
  let S := (S₃.comp S₂).comp S₁
  convert! S.continuous with g
  · simp [F₁, F₂, F₃, fg, fv]
  · simp only [Function.comp_apply, tangentMap, F₃, F₂, F₁, fg, fv]
    rw [mfderiv_prod_eq_add_apply ((contMDiff_mul I 1).mdifferentiableAt one_ne_zero)]
    simp +instances [mulInvariantVectorField]

end Published2.LieGroup
