import Canon.Lemmas.FurtherTheory.AGS.NaturalMonodromy
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.VecG.Semion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weights of invertible matrices

The matrices of an invertible family with entries in an algebra that is not zero do not vanish at
simple objects.  So in the semion category, where a square root `κ` of the inverse twist is no sign
on the semion, a power of `κ` by which such a family is multiplied can be read off.

## Main results

* `FurtherTheory.AGS.eq_of_matrix_eq_zero`: invertible matrices do not vanish.
* `FurtherTheory.AGS.eq_of_scale_eq_semion`: the weight can be read off.
-/

universe w v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS

namespace FurtherTheory.AGS

/-- An invertible family of matrices with entries in an algebra vanishes at no simple object, unless
the algebra is zero. -/
theorem eq_of_matrix_eq_zero {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) {A : C} [MonObj A] {N : Monodromy A} (hN : IsUnit N) {V : C}
    [Simple V] (h : matrixAt N V = 0) {B : C} (f g : A ⟶ B) : f = g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨N', hN'⟩ := hN.exists_left_inv
  have e : matrixAt (1 : Monodromy A) V = 0 := by
    rw [← hN', matrixAt_mul, h, rectMul]
    simp [monoidalComp]
  have hη : η[A] = 0 := by
    rw [matrixAt_one, scalarMatrix, MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
    have h1 : (ribbonDim θ V : 𝟙_ C ⟶ 𝟙_ C) ≫ η[A] = 0 := by
      rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
      simp only [Category.assoc, e, Limits.comp_zero]
    rw [← endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (ribbonDim θ V),
      Linear.smul_comp, Category.id_comp] at h1
    exact (smul_eq_zero.1 h1).resolve_left (ribbonScalarDim_ne_zero k θ V)
  have h2 := MonObj.one_mul A
  rw [hη, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h2
  rw [← cancel_epi (λ_ A).hom, ← h2, Limits.zero_comp, Limits.zero_comp]

/-- **The weight of a matrix.**  In the semion category an invertible family of matrices is changed
at the semion by `κ⁻¹` and by `κ²`, unless the algebra is zero. -/
theorem eq_of_scale_eq_semion
    {κ : 𝟭 (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _}
    (hκ : κ ≪≫ κ = (VecG.twist VecG.semion).symm)
    {A B : VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)} [MonObj A]
    {N : Monodromy A} (hN : IsUnit N) {n : ℤ} (hn : n = 0 ∨ n = 1)
    (h : ∀ V, Monodromy.scale κ (-1) N V = Monodromy.scale κ n N V) (f g : A ⟶ B) : f = g := by
  have : IsFusion ℂ (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)) :=
    VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion))
  have := IsMultitensor.monoidalLinear (k := ℂ)
    (C := VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion))
  let s := VecG.single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion) VecG.genTwo
  let a : Aut s := κ.app s
  let x := matrixAt N s
  have hs : (sᘁ : VecG ℂ _) ◁ (a ^ (-1 : ℤ)).hom ≫ x = (sᘁ : VecG ℂ _) ◁ (a ^ n).hom ≫ x := h s
  have key : ∀ p q : ℤ, (sᘁ : VecG ℂ _) ◁ (a ^ (p + q)).hom ≫ x =
      (sᘁ : VecG ℂ _) ◁ (a ^ p).hom ≫ (sᘁ : VecG ℂ _) ◁ (a ^ q).hom ≫ x := fun p q => by
    rw [add_comm, zpow_add]
    exact (congrArg (· ≫ x) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _)
  have h0 : (sᘁ : VecG ℂ _) ◁ (a ^ (0 : ℤ)).hom ≫ x = x := by
    rw [zpow_zero]
    exact (congrArg (· ≫ x) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp x)
  have h1 : (sᘁ : VecG ℂ _) ◁ (a ^ (1 + n)).hom ≫ x = x := by
    rw [key, ← hs, ← key, add_neg_cancel, h0]
  have h2 : (sᘁ : VecG ℂ _) ◁ (a ^ (2 : ℤ)).hom ≫ x = x := by
    rcases hn with rfl | rfl
    · rw [add_zero] at h1
      rw [show (2 : ℤ) = 1 + 1 from rfl, key, h1, h1]
    · exact h1
  have hI : (VecG.twist VecG.semion).hom.app s = Complex.I • 𝟙 s := by
    rw [VecG.twist_hom_app_single, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
    rfl
  have h3 : (sᘁ : VecG ℂ _) ◁ (VecG.twist VecG.semion).inv.app s ≫ x = x := by
    have e : (a ^ (2 : ℤ)).hom = (VecG.twist VecG.semion).inv.app s :=
      (congrArg Iso.hom (zpow_two a)).trans (congrArg (fun e : 𝟭 _ ≅ 𝟭 _ => e.hom.app s) hκ)
    exact (congrArg (fun b : s ⟶ s => (sᘁ : VecG ℂ _) ◁ b ≫ x) e).symm.trans h2
  have h4 : x = Complex.I • x := by
    have e := (VecG.twist VecG.semion).hom_inv_id_app s
    rw [hI, Linear.smul_comp] at e
    have e' := congrArg (fun b : s ⟶ s => (sᘁ : VecG ℂ _) ◁ b ≫ x) e
    simpa [MonoidalLinear.whiskerLeft_smul, h3] using e'.symm
  refine eq_of_matrix_eq_zero (k := ℂ) (VecG.twist VecG.semion) hN (V := s) ?_ f g
  have h5 : (1 - Complex.I) • x = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
  refine (smul_eq_zero.1 h5).resolve_left fun h => ?_
  simpa using congrArg Complex.re h

end FurtherTheory.AGS
