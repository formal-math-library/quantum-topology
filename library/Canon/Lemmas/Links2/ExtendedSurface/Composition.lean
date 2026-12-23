/-
The laws of the composition of morphisms of extended surfaces.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Published2.ExtendedSurface.Basic

/-!
# The laws of the composition of morphisms of extended surfaces

The gluing defect vanishes when one of the two morphisms carries the Lagrangian subspace of one
end to that of the other, and it is a cocycle: so the composition of weighted classes of bordisms
is associative and the unweighted cylinders are its units.

## Main results

* `Published2.ExtendedSurface.gluingDefect_mk`: the defect of classes of bordisms.
* `Published2.ExtendedSurface.gluingDefect_eq_zero_left`,
  `Published2.ExtendedSurface.gluingDefect_eq_zero_right`: two cases in which it vanishes.
* `Published2.ExtendedSurface.gluingDefect_comp`: the cocycle identity.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

namespace Published2.ExtendedSurface

variable {R S T U : ExtendedSurface}

/-- The gluing defect of two classes of bordisms, in terms of the two bordisms. -/
theorem gluingDefect_mk (W₁ : BordismB S.surface T.surface) (W₂ : BordismB T.surface U.surface)
    (n₁ n₂ : ℤ) :
    gluingDefect (⟨BordismB.Hom.mk W₁, n₁⟩ : Hom S T) (⟨BordismB.Hom.mk W₂, n₂⟩ : Hom T U) =
      T.intersectionForm.maslovIndexB (W₁.pushLagrangian S.lagrangian) T.lagrangian
        (W₂.pullLagrangian U.lagrangian) :=
  rfl

/-- The gluing defect vanishes when the first bordism carries the Lagrangian subspace of its
source to that of its target. -/
theorem gluingDefect_eq_zero_left (W : BordismB S.surface T.surface) (n : ℤ) (g : Hom T U)
    (h : W.pushLagrangian S.lagrangian = T.lagrangian) :
    gluingDefect (⟨BordismB.Hom.mk W, n⟩ : Hom S T) g = 0 := by
  obtain ⟨g, k⟩ := g
  obtain ⟨V, rfl⟩ := g.exists_rep
  rw [gluingDefect_mk, h]
  exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem _ T.intersectionForm_apply_eq_zero
    fun _ hx _ _ _ => hx

/-- The gluing defect vanishes when the second bordism carries the Lagrangian subspace of its
target back to that of its source. -/
theorem gluingDefect_eq_zero_right (f : Hom S T) (W : BordismB T.surface U.surface) (n : ℤ)
    (h : W.pullLagrangian U.lagrangian = T.lagrangian) :
    gluingDefect f (⟨BordismB.Hom.mk W, n⟩ : Hom T U) = 0 := by
  obtain ⟨f, k⟩ := f
  obtain ⟨V, rfl⟩ := f.exists_rep
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [gluingDefect_mk, h]
  exact LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _
    T.intersectionForm_apply_eq_zero

/-- **The cocycle identity of the gluing defect.** -/
theorem gluingDefect_comp (f : Hom R S) (g : Hom S T) (h : Hom T U) :
    gluingDefect f g + gluingDefect (f.comp g) h = gluingDefect g h + gluingDefect f (g.comp h) := by
  obtain ⟨f, a⟩ := f
  obtain ⟨g, b⟩ := g
  obtain ⟨h, c⟩ := h
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  have h₁₂ := isGluing_glue W₁ W₂
  have h₂₃ := isGluing_glue W₂ W₃
  have e₁ : Hom.comp (⟨BordismB.Hom.mk W₁, a⟩ : Hom R S) (⟨BordismB.Hom.mk W₂, b⟩ : Hom S T) =
      ⟨BordismB.Hom.mk (glue W₁ W₂), _⟩ :=
    Hom.ext (BordismB.Hom.mk_comp_mk_eq_of_isGluing h₁₂) rfl
  have e₂ : Hom.comp (⟨BordismB.Hom.mk W₂, b⟩ : Hom S T) (⟨BordismB.Hom.mk W₃, c⟩ : Hom T U) =
      ⟨BordismB.Hom.mk (glue W₂ W₃), _⟩ :=
    Hom.ext (BordismB.Hom.mk_comp_mk_eq_of_isGluing h₂₃) rfl
  rw [e₁, e₂, gluingDefect_mk, gluingDefect_mk, gluingDefect_mk, gluingDefect_mk,
    h₁₂.pushLagrangian_eq, h₂₃.pullLagrangian_eq]
  exact maslovIndexB_exchange W₂ S.isIntersectionForm_intersectionForm
    T.isIntersectionForm_intersectionForm
    (W₁.isLagrangianB_pushLagrangian R.isIntersectionForm_intersectionForm
      S.isIntersectionForm_intersectionForm R.isLagrangianB_intersectionForm)
    S.isLagrangianB_intersectionForm T.isLagrangianB_intersectionForm
    (W₃.isLagrangianB_pullLagrangian T.isIntersectionForm_intersectionForm
      U.isIntersectionForm_intersectionForm U.isLagrangianB_intersectionForm)

end Published2.ExtendedSurface

end
