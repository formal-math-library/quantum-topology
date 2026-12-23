/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Category/ModuleCat/Presheaf/Pullback.lean
  Copyright (c) 2024 Joël Riou. Authors: Joël Riou
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-!
# Inverse images of sheaves of modules on large sites

Mathlib proves that the direct image of presheaves of modules has a left adjoint when the sites are
small categories. The small pro-étale site of a scheme has its objects one universe above its
morphisms. The same argument works there: every presheaf of modules is a cokernel of a map between
sums of free presheaves of modules on representable presheaves, and on these the left adjoint is
given by the functor between the sites.

## Main results

* `isRightAdjoint_pushforward`: the direct image of presheaves of modules has a left adjoint.
* `isRightAdjoint_sheafPushforward`: so has the direct image of sheaves of modules.
-/

universe u

open CategoryTheory Limits Opposite PresheafOfModules

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u + 1}}

/-- Maps from the free presheaf of modules on the presheaf represented by `X` to `M` are the
sections of `M` over `X`. -/
def freeYonedaEquiv {M : PresheafOfModules.{u + 1} R} {X : C} :
    ((free R).obj (uliftYoneda.{u + 1}.obj X) ⟶ M) ≃ M.obj (op X) :=
  freeHomEquiv.trans uliftYonedaEquiv

/-- The bijection `freeYonedaEquiv` is natural in the presheaf of modules. -/
lemma freeYonedaEquiv_comp {M N : PresheafOfModules.{u + 1} R} {X : C}
    (m : (free R).obj (uliftYoneda.{u + 1}.obj X) ⟶ M) (φ : M ⟶ N) :
    freeYonedaEquiv (m ≫ φ) = φ.app _ (freeYonedaEquiv m) :=
  rfl

/-- Every presheaf of modules is a quotient of a sum of free presheaves of modules on representable
presheaves. -/
lemma exists_epi_sigma_free (M : PresheafOfModules.{u + 1} R) :
    ∃ (ι : Type (u + 1)) (X : ι → C)
      (π : (∐ fun i ↦ (free R).obj (uliftYoneda.{u + 1}.obj (X i))) ⟶ M), Epi π := by
  refine ⟨Σ X : C, M.obj (op X), Sigma.fst, Sigma.desc fun m ↦ freeYonedaEquiv.symm m.2, ?_⟩
  refine epi_of_surjective fun X m ↦ ?_
  let a := Sigma.ι (fun i : Σ X : C, M.obj (op X) ↦ (free R).obj (uliftYoneda.{u + 1}.obj i.1))
    ⟨X.unop, m⟩
  let b := Sigma.desc fun m : Σ X : C, M.obj (op X) ↦ freeYonedaEquiv.symm m.2
  refine ⟨a.app X (freeYonedaEquiv (𝟙 _)), ?_⟩
  have h₁ : freeYonedaEquiv (a ≫ b) = m := by rw [Sigma.ι_desc, Equiv.apply_symm_apply]
  have h₂ := freeYonedaEquiv_comp (𝟙 _) (a ≫ b)
  rw [Category.id_comp] at h₂
  exact h₂.symm.trans h₁

variable {D : Type (u + 1)} [Category.{u} D] {F : C ⥤ D} {S : Dᵒᵖ ⥤ RingCat.{u + 1}}
  (φ : R ⟶ F.op ⋙ S)

/-- The left adjoint of the direct image is defined on free presheaves of modules on representable
presheaves: it sends the one on `X` to the one on `F X`. -/
lemma pullbackObjIsDefined_free (X : C) :
    pullbackObjIsDefined φ ((free R).obj (uliftYoneda.{u + 1}.obj X)) :=
  Functor.CorepresentableBy.isCorepresentable
    (X := (free S).obj (uliftYoneda.{u + 1}.obj (F.obj X)))
    { homEquiv {M} := freeYonedaEquiv.trans
        (freeYonedaEquiv (M := (pushforward φ).obj M)).symm
      homEquiv_comp {M N} g f := freeYonedaEquiv.injective (by
        dsimp
        erw [Equiv.apply_symm_apply, freeYonedaEquiv_comp]
        conv_rhs => erw [freeYonedaEquiv_comp]
        erw [Equiv.apply_symm_apply]
        rfl) }

/-- The direct image of presheaves of modules has a left adjoint. -/
lemma isRightAdjoint_pushforward : (pushforward.{u + 1} φ).IsRightAdjoint := by
  refine Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top ?_
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨ι, X, π, hπ⟩ := exists_epi_sigma_free M
  obtain ⟨κ, Y, ρ, hρ⟩ := exists_epi_sigma_free (kernel π)
  have hM : IsColimit (CokernelCofork.ofπ (f := ρ ≫ kernel.ι π) π (by simp)) := by
    let T := ShortComplex.mk (ρ ≫ kernel.ι π) π (by simp)
    let T' := ShortComplex.mk (kernel.ι π) π (by simp)
    let ψ : T ⟶ T' := { τ₁ := ρ, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
    have : Epi ψ.τ₁ := hρ
    exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
      (T'.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel
  refine Functor.leftAdjointObjIsDefined_of_isColimit hM ?_
  rintro (_ | _)
  all_goals exact Functor.leftAdjointObjIsDefined_colimit _ fun _ ↦ pullbackObjIsDefined_free _ _

/-- The direct image of sheaves of modules has a left adjoint, the inverse image. -/
instance isRightAdjoint_sheafPushforward {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u + 1}} {S : Sheaf K RingCat.{u + 1}} [F.IsContinuous J K]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj S) :
    (SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint :=
  have : (pushforward.{u + 1} φ.hom).IsRightAdjoint := isRightAdjoint_pushforward _
  inferInstance

end ComparisonTheorems.GeometricCanonicalBasis
