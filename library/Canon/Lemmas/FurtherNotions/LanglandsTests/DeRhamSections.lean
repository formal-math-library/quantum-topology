import Canon.Lemmas.ClassicalLanglands.Exponential.DeRhamVanishing
import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-!
# Global sections of the de Rham complex on affine space

The global sections of the de Rham complex of sheaves of a D-module on affine space form the
complex of global forms, and the de Rham cohomology is the cohomology of that complex.

## Main results

* `FurtherNotions.LanglandsTests.nonempty_globalSections_iso`: the global sections.
* `FurtherNotions.LanglandsTests.nonempty_deRhamCohomology_iso`: the cohomology.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace AffineDModule ClassicalLanglands

open AlgebraicGeometry.StructureSheaf (toOpenₗ)

universe u

namespace FurtherNotions.LanglandsTests

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower

variable {k : Type u} [CommRing k] {σ : Type} [Fintype σ] (M : ModuleCat.{u} (WeylAlgebra k σ))

/-- The complex of global sections of the de Rham complex of sheaves. -/
abbrev sectionComplex : CochainComplex (ModuleCat.{u} k) ℤ :=
  ((globalSections k (spectrum k σ)).mapHomologicalComplex (.up ℤ)).obj (deRhamSheafComplex M)

/-- A form as a global section. -/
def formSection (p : ℕ) : (deRhamComplex M).X p ≅ (sectionComplex M).X (p : ℤ) :=
  LinearEquiv.toModuleIso (LinearEquiv.ofBijective
    ({ toFun := fun ω => toOpenₗ (MvPolynomial σ k) (forms M p) (⊤ : Opens (spectrum k σ)) ω
       map_add' := map_add _
       map_smul' := fun c (ω : forms M p) =>
         (congrArg _ (algebraMap_smul (MvPolynomial σ k) c ω).symm).trans
           (map_smul (toOpenₗ (MvPolynomial σ k) (forms M p) (⊤ : Opens (spectrum k σ))) _ ω) } : ((deRhamComplex M).X p) →ₗ[k]
        (globalSections k (spectrum k σ)).obj (FirstOrder.moduleSheaf k (forms M p)))
    (FirstOrder.bijective_toOpen_top (forms M p))) ≪≫
    (globalSections k (spectrum k σ)).mapIso (deRhamSheafComplexXIso M p).symm

/-- The differential of the complex of forms. -/
theorem deRhamComplex_d_hom (p : ℕ) :
    (deRhamComplex M).d p (p + 1) = ModuleCat.ofHom (deRhamDifferential M p) := by
  unfold deRhamComplex
  simp only [CochainComplex.of_d]

/-- The differential of a form as a global section. -/
theorem formSection_comm (p : ℕ) :
    (formSection M p).hom ≫ (sectionComplex M).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (deRhamComplex M).d p (p + 1) ≫ (formSection M (p + 1)).hom := by
  ext ω
  rw [deRhamComplex_d_hom]
  exact globalSections_d_form M p ω

/-- The differential of a global section as a form. -/
theorem formSection_inv_comm (p : ℕ) :
    (formSection M p).inv ≫ (deRhamComplex M).d p (p + 1) =
      (sectionComplex M).d (p : ℤ) ((p + 1 : ℕ) : ℤ) ≫ (formSection M (p + 1)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, formSection_comm]

/-- The global sections of the de Rham complex of sheaves are the complex of forms. -/
theorem nonempty_globalSections_iso :
    Nonempty (sectionComplex M ≅ (deRhamComplex M).extend ComplexShape.embeddingUpNat) := by
  let φ : (sectionComplex M).restriction ComplexShape.embeddingUpNat ⟶ deRhamComplex M :=
    { f := fun p => (formSection M p).inv
      comm' := by
        rintro p _ rfl
        exact formSection_inv_comm M p }
  have h0 : ∀ n < 0, IsZero ((sectionComplex M).X n) := fun n hn =>
    (globalSections k (spectrum k σ)).map_isZero (isZero_deRhamSheafComplex_X M hn)
  have hφ : ComplexShape.embeddingUpNat.HasLift φ := fun j hj i hi => by
    refine (h0 i (lt_of_not_ge fun h => ?_)).eq_of_src _ _
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact hj.notMem hi p rfl
  have h : ∀ n, IsIso ((ComplexShape.embeddingUpNat.liftExtend φ hφ).f n) := fun n => by
    rcases Int.lt_or_le n 0 with hn | hn
    · exact isIso_of_source_target_iso_zero _ (h0 n hn).isoZero
        (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat n
          fun i (hi : (i : ℤ) = n) => by omega).isoZero
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact (ComplexShape.embeddingUpNat.isIso_liftExtend_f_iff φ hφ (i := p) rfl).2
        (inferInstanceAs (IsIso (formSection M p).inv))
  have := HomologicalComplex.Hom.isIso_of_components (ComplexShape.embeddingUpNat.liftExtend φ hφ)
  exact ⟨asIso (ComplexShape.embeddingUpNat.liftExtend φ hφ)⟩

/-- The de Rham cohomology is the cohomology of the complex of forms. -/
theorem nonempty_deRhamCohomology_iso (p : ℕ) :
    Nonempty (deRhamCohomology M p ≅ (deRhamComplex M).homology p) := by
  obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_splitsOnBasicOpens (k := k) (R := MvPolynomial σ k)
    ⟨deRhamSheafComplex M, 0, inferInstanceAs
      (CochainComplex.IsStrictlyGE (HomologicalComplex.extend _ ComplexShape.embeddingUpNat) 0)⟩
    (splitsOnBasicOpens_deRhamSheafComplex M) p
  obtain ⟨i⟩ := nonempty_globalSections_iso M
  exact ⟨e ≪≫ (HomologicalComplex.homologyFunctor _ _ _).mapIso i ≪≫
    (deRhamComplex M).extendHomologyIso ComplexShape.embeddingUpNat rfl⟩

end FurtherNotions.LanglandsTests
