/-
The dimensions of the labels of a boundary with the labels of the bulk.
-/
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Fibonacci
import Canon.Lemmas.FurtherNotions.GappedBoundary.BoundaryDimension
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.TensorCat.CStarModule

/-!
# Dimensions at the boundary with the labels of the bulk

* `FurtherNotions.GappedBoundary.sum_dim_end_self`: for an object `x` of a fusion category with positive
  dimensions, `∑ i, d_i * dim Hom(i ⊗ x, x) = d_x ^ 2`.
* `FurtherNotions.GappedBoundary.isCStarModuleCategory_self`: a C*-fusion category acts on itself as on
  a C*-module category.
* `FurtherNotions.GappedBoundary.exists_pivotal_fib`: the complex Fibonacci category has such a
  structure, and the dimension of `τ` is the golden ratio.
-/

universe v u

noncomputable section

namespace FurtherNotions.GappedBoundary

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat FurtherProofs
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

section Regular

attribute [local instance] MonoidalCategory.selfLeftAction

/-- The dimension of the object of endomorphisms of an object `x` of a fusion category is the square
of that of `x`. -/
theorem sum_dim_end_self {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [PivotalCategoryB C] [IsFusion ℂ C] (hdim : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out)
    (x : C) : ∑ᶠ i : SimpleClass C, ‖scalarDim ℂ i.out‖ * Module.finrank ℂ (i.out ⊗ x ⟶ x) =
      ‖scalarDim ℂ x‖ ^ 2 := by
  have := (isExactModuleCategory_self ℂ C).toIsModuleCategory
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hpos (y : C) : ‖scalarDim ℂ y‖ = FPdim y := by
    rw [scalarDim_eq_FPdim hdim, Complex.norm_real, Real.norm_of_nonneg
      (FrobeniusPerron.FPdim_nonneg _)]
  have h1 : StrongFrobenius.moduleWeight ℂ C (𝟙_ C) (𝟙_ C) = 1 := by
    rw [← FrobeniusPerron.FPdim_unit (C := C) ℂ, FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ,
      StrongFrobenius.moduleWeight, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    exact congrArg (fun n : ℕ => (n : ℝ) * FPdim i.out)
      (Linear.homCongr ℂ (ρ_ i.out) (Iso.refl (𝟙_ C))).finrank_eq
  have h (y : C) : StrongFrobenius.moduleWeight ℂ C x y =
      FPdim x * StrongFrobenius.moduleWeight ℂ C (𝟙_ C) y :=
    (StrongFrobenius.moduleWeight_eq_of_iso ℂ C (ρ_ x).symm (Iso.refl y)).trans
      (StrongFrobenius.moduleWeight_action ℂ x (𝟙_ C) y)
  refine Eq.trans (finsum_congr fun i => ?_) ((h x).trans ?_)
  · rw [hpos]
    rfl
  · rw [StrongFrobenius.moduleWeight_comm, h, h1, mul_one, hpos, sq]

/-- A C*-fusion category acting on itself by the tensor product is a C*-module category. -/
theorem isCStarModuleCategory_self {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] :
    IsCStarModuleCategory C C :=
  { toIsModuleCategory := (isExactModuleCategory_self ℂ C).toIsModuleCategory
    finite_semisimple := ⟨inferInstance, inferInstance⟩
    eq_zero_of_dagger_comp_self := IsUnitaryFusion.eq_zero_of_dagger_comp_self
    dagger_actionHom := IsUnitaryFusion.dagger_tensorHom
    dagger_actionAssocIso := IsUnitaryFusion.dagger_associator
    dagger_actionUnitIso := IsUnitaryFusion.dagger_leftUnitor
    cstarPositive := IsCStarFusion.cstarPositive }

end Regular

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

/-- The complex Fibonacci category is rigid and pivotal with positive dimensions, that of `τ` being
the golden ratio. -/
theorem exists_pivotal_fib : ∃ (_ : RigidCategory (Fib complexDatum))
    (_ : PivotalCategoryB (Fib complexDatum)),
    (∀ i : SimpleClass (Fib complexDatum), 0 < scalarDim ℂ i.out) ∧
      scalarDim ℂ (Fib.obj complexDatum 1) = (Real.goldenRatio : ℂ) := by
  obtain ⟨R, P, -, τ, -, h⟩ := FurtherTheory.StringNet.exists_isUnitarySphericalFusion_fib
  refine ⟨R, P, fun i => ?_, ?_⟩
  · obtain rfl | hi := eq_or_ne i (SimpleClass.unit ℂ (Fib complexDatum))
    · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := Fib complexDatum)
      rw [PivotalCategoryB.scalarDim_eq_of_iso ℂ e, PivotalCategoryB.scalarDim_unit ℂ
        IsFusion.unit_end]
      exact zero_lt_one
    · rw [(h i hi).2]
      exact_mod_cast Real.goldenRatio_pos
  · have := Fib.simple_tau
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (Fib.obj complexDatum 1)
    rw [← PivotalCategoryB.scalarDim_eq_of_iso ℂ e, (h _ Fib.tau_ne_unit.symm).2]

end FurtherNotions.GappedBoundary
