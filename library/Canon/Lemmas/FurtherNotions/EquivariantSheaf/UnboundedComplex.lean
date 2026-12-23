/-
Complexes with infinitely many cohomology objects have many endomorphisms.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Complexes with infinitely many cohomology objects

A complex with zero differentials and infinitely many terms that are not zero can be scaled in every
degree on its own, so its endomorphisms in the derived category form a space of infinite dimension.

## Main results

* `FurtherNotions.EquivariantSheaf.not_finite_end`
-/

open CategoryTheory Limits DerivedCategory HomologicalComplex

namespace FurtherNotions.EquivariantSheaf

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [HasDerivedCategory C]

/-- A graded object as a complex with zero differentials in the derived category. -/
noncomputable abbrev ofTerms : GradedObject ℤ C ⥤ DerivedCategory C :=
  ofGradedObject C (ComplexShape.up ℤ) ⋙ Q

/-- Maps of such complexes are determined by their terms. -/
theorem eq_zero_of_ofTerms_map {X : GradedObject ℤ C} {f : X ⟶ X} (h : ofTerms.map f = 0) (i : ℤ) :
    f i = 0 := by
  let α : ofTerms ⋙ DerivedCategory.homologyFunctor C i ≅ GradedObject.eval i :=
    Functor.isoWhiskerLeft (ofGradedObject C (ComplexShape.up ℤ)) (homologyFunctorFactors C i) ≪≫
      CochainComplex.ofGradedObjectHomologyIso i
  have h1 := α.hom.naturality f
  have h2 : (ofTerms ⋙ DerivedCategory.homologyFunctor C i).map f = 0 :=
    (congrArg (DerivedCategory.homologyFunctor C i).map h).trans (Functor.map_zero _ _ _)
  rw [h2, zero_comp] at h1
  exact (cancel_epi (α.hom.app X)).1 (h1.symm.trans comp_zero.symm)

/-- **A complex with infinitely many cohomology objects has many endomorphisms.** -/
theorem not_finite_end {X : GradedObject ℤ C} (hX : {i | ¬IsZero (X i)}.Infinite) :
    ¬Module.Finite k (ofTerms.obj X ⟶ ofTerms.obj X) := fun h => by
  let S := {i | ¬IsZero (X i)}
  let ψ : (ℤ → k) →ₗ[k] (ofTerms.obj X ⟶ ofTerms.obj X) :=
    { toFun c := ofTerms.map fun i => c i • 𝟙 (X i)
      map_add' c c' := by
        refine (congrArg Q.map ?_).trans (Q.map_add)
        exact hom_ext _ _ fun i => add_smul (c i) (c' i) _
      map_smul' r c := by
        refine (congrArg Q.map ?_).trans (Q.map_smul r _)
        exact hom_ext _ _ fun i => mul_smul r (c i) _ }
  let φ : (S →₀ k) →ₗ[k] (ℤ → k) := Finsupp.lcoeFun ∘ₗ Finsupp.lmapDomain k k Subtype.val
  have hφ : Function.Injective (ψ ∘ₗ φ) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => Finsupp.ext fun i => ?_
    have h1 : φ c i • 𝟙 (X i) = 0 := eq_zero_of_ofTerms_map hc i
    have h2 : φ c i = c i := Finsupp.mapDomain_apply Subtype.val_injective c i
    rw [h2] at h1
    exact (smul_eq_zero.1 h1).resolve_right fun h => i.2 ((IsZero.iff_id_eq_zero _).2 h)
  have : Module.Finite k (S →₀ k) := .of_injective _ hφ
  exact hX (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := S)))

end FurtherNotions.EquivariantSheaf
