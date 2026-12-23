/-
A fusion category of non-zero global dimension is a separable tensor category.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.TensorCat.GlobalDimSpherical

/-!
# Fusion categories of non-zero global dimension are separable

Let `C` be a fusion category over an algebraically closed field `k` of any characteristic. No
pivotal structure is assumed.

* `FusionFieldTheory.exists_comp_comp_eq_of_globalDim_ne_zero`: if the global dimension of `C`
  is not zero, every morphism of the Drinfeld centre of `C` is von Neumann regular in the centre.
* `FusionFieldTheory.isSeparable_of_globalDim_ne_zero`: in that case `C` is a separable tensor
  category, that is, its Drinfeld centre is semisimple (Douglas, Schommer-Pries and Snyder,
  *Dualizable tensor categories*, Theorem 2.6.7).

The averaging over the simple objects into the centre
(`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_dim_ne_zero`) multiplies a morphism of the
centre by the sum of the products of the left and right dimensions of the simple objects, which
is the global dimension.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace FusionFieldTheory

/-- **Regularity of the Drinfeld centre.** If the global dimension of a fusion category over an
algebraically closed field is not zero, every morphism `φ` of its Drinfeld centre is von Neumann
regular in the centre: `φ ≫ ψ ≫ φ = φ` for some `ψ`. -/
theorem exists_comp_comp_eq_of_globalDim_ne_zero (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [IsFusion k C]
    (hdim : globalDim k C ≠ 0) {A B : DrinfeldCenter C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  classical
  have hC : IsFusion k C := inferInstance
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  let s' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ i : SimpleClass C, ExactPairing (s' i) i.out := fun i => exactPairingCongrRight (ψ i)
  have hd : ∀ i : SimpleClass C, Pivotal.leftTrace i.out (s' i) (𝟙 _) =
      endScalar k (quantumTraceB ((ψ i).invᘁ)) • 𝟙 _ := by
    intro i
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hd' : ∀ i : SimpleClass C, Pivotal.rightTrace i.out (s' i) (𝟙 _) =
      endScalar k (quantumTraceB (ψ i).hom) • 𝟙 _ := by
    intro i
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hsum : ∑ i : SimpleClass C, endScalar k (quantumTraceB ((ψ i).invᘁ)) *
      endScalar k (quantumTraceB (ψ i).hom) = globalDim k C := by
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [squaredNorm_eq_squaredNormOf k i.out (ψ i), squaredNormOf_eq, mul_comm]
  exact DrinfeldCenter.exists_comp_comp_eq_of_dim_ne_zero s' (isSplitSemisimple_out k hC)
    (fun i => SimpleClass.id_out_ne_zero i)
    ⟨SimpleClass.mk (𝟙_ C), SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩ _ _ hd hd'
    (hsum.trans_ne hdim) φ

/-- **Fusion categories of non-zero global dimension are separable.** A fusion category over an
algebraically closed field of any characteristic whose global dimension is not zero is a
separable tensor category. -/
theorem isSeparable_of_globalDim_ne_zero (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [hF : IsFusion k C] (hdim : globalDim k C ≠ 0) : IsSeparable k C := by
  have hadd : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hlin : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have h : IsMultifusion k C := inferInstance
  exact h.isSeparable_of_regular_center
    (fun φ => exists_comp_comp_eq_of_globalDim_ne_zero k hdim φ)

end FusionFieldTheory
