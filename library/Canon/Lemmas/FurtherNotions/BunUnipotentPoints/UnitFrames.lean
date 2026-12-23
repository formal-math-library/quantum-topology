import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.PointValues

/-!
# Frames of the line of a character with given values

A section of the torus bundle over an affine open gives a frame of the line of a character whose
value at the section is `1`.

## Main results

* `FurtherNotions.BunUnipotent.exists_unitFrame`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG BunUnipotent BunUnipotent.Cospan HopfAlgebra LanglandsStatement
open AlgebraicGeometry.SplitTorus CurveBridge
open scoped TensorProduct MonObj

namespace FurtherNotions.BunUnipotent

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C} {U : C.left.Opens}
  (hU : IsAffineOpen U) {σ : affineBase (chartAlg C.hom U) ⟶ F.tot} (hσ : σ ≫ F.proj = chartι hU)

include hσ in
/-- A section over an affine open lies over it. -/
theorem le_preimage_of_section : ⊤ ≤ σ.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, show σ.left ≫ F.proj.left = hU.fromSpec from
    congrArg CommaMorphism.left hσ]
  exact hU.fromSpec_preimage_self.ge

/-- The value of a function of the base at a section. -/
theorem valueAt_toTotal (o : Γ(C.left, U)) :
    valueAt (E := F) σ (le_preimage_of_section hU hσ) (SquareRoot.toTotal C.hom F.proj.left U o) =
      o := by
  refine (specFunctions (chartAlg C.hom U)).injective ?_
  rw [specFunctions_valueAt]
  have e : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(C.left, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg (_ ≫ ·) ((congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
      ((Spec Γ(C.left, U)).presheaf.map_id _))).trans (Category.comp_id _)
  have h : σ.left ≫ F.proj.left = hU.fromSpec := congrArg CommaMorphism.left hσ
  refine Eq.trans ?_ (ConcreteCategory.congr_hom e o)
  change σ.left.appLE (F.proj.left ⁻¹ᵁ U) ⊤ _ (F.proj.left.app U o) = _
  rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply]
  refine ConcreteCategory.congr_hom (Eq.trans (Scheme.Hom.appLE_comp_appLE σ.left F.proj.left U _ ⊤
    le_rfl (le_preimage_of_section hU hσ)) ?_) o
  congr 1

/-- A section gives a frame of the line of a character with the value `1` at the section. -/
theorem exists_unitFrame (α : X) :
    ∃ e : Γ(F.associatedBundle (FDComod.character k α), U),
      (F.associatedBundle (FDComod.character k α)).IsTrivializingSection e ∧
        ∀ o : Γ(C.left, U), valueAt (E := F) σ (le_preimage_of_section hU hσ)
          (lineFunction (o • e)) = o := by
  have hp := le_preimage_of_section hU hσ
  let j : affineBase (chartAlg C.hom U) ⟶ C := chartι hU
  have hσj : σ ≫ F.proj = j := hσ
  have : Mono j.left := inferInstanceAs (Mono hU.fromSpec)
  have : Mono j := Over.mono_of_mono_left j
  obtain ⟨q, hq⟩ : ∃ q : openOver U ⟶ affineBase (chartAlg C.hom U), q ≫ j = openι U :=
    ⟨openToChart hU, openToChart_chartι hU⟩
  have hqσ : (q ≫ σ) ≫ F.proj = openι U := by rw [Category.assoc, hσj, hq]
  obtain ⟨g, hg, -⟩ := existsUnique_translation_section F _ hqσ
  have hx : openRestrict σ hp ≫ g = 1 := by
    have h₁ : openRestrict σ hp ≫ openRestrict F.proj le_rfl ≫ q = openι ⊤ := by
      refine (cancel_mono j).1 ?_
      rw [Category.assoc, Category.assoc, hq, openRestrict_openι, openRestrict_openι_assoc, hσj]
    refine (F.existsUnique_translation (openι ⊤ ≫ σ) (openι ⊤ ≫ σ) rfl).unique ?_
      (F.action.act_one_point _)
    have h₂ := openRestrict σ hp ≫= hg
    rwa [comp_lift_assoc, openRestrict_openι, ← Category.assoc (openRestrict F.proj le_rfl),
      ← Category.assoc (openRestrict σ hp), h₁] at h₂
  have h := charFun_openRestrict σ hp g (Multiplicative.ofAdd (-α))
  rw [hx, map_one] at h
  refine ⟨⟨_, frameFun_tmul_mem F hqσ hg α⟩, isTrivializingSection_frame F hqσ hg α, fun o => ?_⟩
  have ho := (lineFunction_smul (F := F) (α := α) o ⟨_, frameFun_tmul_mem F hqσ hg α⟩).trans
    (congrArg (_ * ·) (lineFunction_eq (a := frameFun F g (-α)) rfl))
  refine (congrArg _ ho).trans ((map_mul _ _ _).trans ?_)
  refine (congrArg₂ (· * ·) (valueAt_toTotal hU hσ o)
    ((specFunctions (chartAlg C.hom U)).injective ?_)).trans (mul_one o)
  rw [specFunctions_valueAt]
  exact h.symm.trans (map_one (specFunctions (chartAlg C.hom U))).symm

end FurtherNotions.BunUnipotent

end
