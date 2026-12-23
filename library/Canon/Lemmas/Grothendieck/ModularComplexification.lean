/-
The Grothendieck ring of a modular category with scalars extended to the ground field.
-/
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.ModularData.SMatrix
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The Grothendieck algebra of a modular category is split

Let `C` be a modular category over an algebraically closed field `k`, with dimensions `d a`,
`S`-matrix `S` and dimension `w = ∑ d a ^ 2`.  The map `[X] ↦ (a ↦ S (X, a) / d a)` extends to
an isomorphism of `k ⊗ K₀(C)` with the algebra of the functions on the classes of simple
objects, under which the multiplicity of the unit object becomes the trace with the weights
`d a ^ 2 / w`.

## Main statement

* `TensorCat.IsModular.exists_linearEquiv_grothendieckRing`
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The Grothendieck algebra of a modular category**: it is the algebra of the functions on
the classes of simple objects, by the normalised rows of the `S`-matrix, and the multiplicity of
the unit object is the trace with the weights `d a ^ 2 / dim C`. -/
theorem IsModular.exists_linearEquiv_grothendieckRing (hθ : IsModular k θ) :
    ∃ Ψ : k ⊗[ℤ] GrothendieckRing C ≃ₗ[k] (SimpleClass C → k),
      Ψ (1 ⊗ₜ 1) = 1 ∧
      (∀ a b : GrothendieckRing C, Ψ (1 ⊗ₜ (a * b)) = Ψ (1 ⊗ₜ a) * Ψ (1 ⊗ₜ b)) ∧
      (∀ X : C, ∑ a, ribbonScalarDim k θ a.out ^ 2 / premodularDim k θ *
          Ψ (1 ⊗ₜ GrothendieckRing.mk X) a = (Module.finrank k (𝟙_ C ⟶ X) : k)) ∧
      ∀ c a : SimpleClass C, Ψ (1 ⊗ₜ GrothendieckRing.mk c.out) a =
        sMatrix k θ c a / ribbonScalarDim k θ a.out := by
  classical
  obtain ⟨⟨-, hR⟩, _, hnd⟩ := hθ
  have hdet : IsUnit (sMatrix k θ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hnd)
  have hS := sMatrix_mul_sMatrix k θ hR.1
  have hsymm := sMatrix_symm k θ
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.out ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.out
  have hdim : premodularDim k θ = ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 :=
    (if_pos ⟨inferInstance, hR⟩).trans (finsum_eq_sum_of_fintype _)
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  -- the normalised rows of the `S`-matrix
  let v : SimpleClass C → SimpleClass C → k :=
    fun c a => sMatrix k θ c a / ribbonScalarDim k θ a.out
  have hv : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have h0 : Matrix.vecMul g (sMatrix k θ) = 0 := funext fun a => by
      have := congrFun hg a
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← mul_div_assoc,
        ← Finset.sum_div, div_eq_zero_iff, hd a, or_false] at this
      simpa [Matrix.vecMul, dotProduct] using this
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero
      (Matrix.nondegenerate_iff_det_ne_zero.mp hnd) h0) c
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  let bV : Module.Basis (SimpleClass C) k (SimpleClass C → k) :=
    basisOfLinearIndependentOfCardEqFinrank hv (Module.finrank_pi k).symm
  let Ψ : k ⊗[ℤ] GrothendieckRing C ≃ₗ[k] (SimpleClass C → k) :=
    (Algebra.TensorProduct.basis k b).equiv bV (Equiv.refl _)
  have hΨb : ∀ c : SimpleClass C, Ψ (1 ⊗ₜ b c) = v c := fun c => by
    rw [← Algebra.TensorProduct.basis_apply, Module.Basis.equiv_apply, Equiv.refl_apply,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  let ψ : GrothendieckRing C →ₗ[ℤ] (SimpleClass C → k) :=
    (Ψ.toLinearMap.restrictScalars ℤ) ∘ₗ TensorProduct.mk ℤ k (GrothendieckRing C) 1
  have hψ : ∀ x, Ψ (1 ⊗ₜ x) = ψ x := fun x => rfl
  have hone : ∀ X, ψ (GrothendieckRing.mk X) =
      ∑ c : SimpleClass C, (Module.finrank k (c.out ⟶ X) : k) • v c := fun X => by
    rw [GrothendieckRing.mk_eq_sum_finrank_smul k X, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, ← hb, ← hψ, hΨb, natCast_zsmul, Nat.cast_smul_eq_nsmul]
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  refine ⟨Ψ, ?_, fun x y => ?_, fun X => ?_, fun c a => by rw [← hb, hΨb]⟩
  · rw [← GrothendieckRing.mk_unit, ← GrothendieckRing.mk_eq_of_iso i, ← hb, hΨb]
    funext a
    simp only [v, sMatrix_unit_left, Pi.one_apply]
    exact div_self (hd a)
  · rw [hψ, hψ, hψ]
    have hmul : ∀ c c' : SimpleClass C, ψ (b c * b c') = ψ (b c) * ψ (b c') := fun c c' => by
      rw [hb, hb, ← GrothendieckRing.mk_tensor, hone, ← hb, ← hb, ← hψ, ← hψ, hΨb, hΨb]
      funext a
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      rw [div_mul_div_comm, hsymm c a, hsymm c' a, hS a c c',
        mul_div_mul_left _ _ (hd a), Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by rw [hsymm e a, mul_div_assoc]; rfl
    have hbil : LinearMap.compr₂ (LinearMap.mul ℤ (GrothendieckRing C)) ψ =
        (LinearMap.mul ℤ (SimpleClass C → k)).compl₁₂ ψ ψ :=
      b.ext fun c => b.ext fun c' => by simpa using hmul c c'
    simpa using LinearMap.congr_fun₂ hbil x y
  · have hw : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
      ModularData.sum_dim_sq_ne_zero hdet (SimpleClass.dual_involutive k)
        (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
        (fun x y z => fusionCoeff_comm k x.out y.out z.out) hS hsymm (sMatrix_unit_right k θ)
        (hR.sMatrix_dual_dual k) hd (hR.ribbonScalarDim_dual_out k)
        (ribbonScalarDim_unit_out k θ hR.1)
    have hvc : ∀ c : SimpleClass C,
        ∑ a, ribbonScalarDim k θ a.out ^ 2 / premodularDim k θ * v c a =
          if SimpleClass.unit k C = c then 1 else 0 := fun c => by
      have h := ModularData.S_mul_S_apply hdet (SimpleClass.dual_involutive k)
        (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
        (fun x y z => fusionCoeff_comm k x.out y.out z.out) hS hsymm (sMatrix_unit_right k θ)
        (hR.sMatrix_dual_dual k) hd (hR.ribbonScalarDim_dual_out k)
        (ribbonScalarDim_unit_out k θ hR.1) c (SimpleClass.unit k C)
      rw [Matrix.mul_apply, SimpleClass.dual_unit, ← hdim] at h
      rw [Finset.sum_congr rfl fun a _ =>
        show _ = sMatrix k θ c a * sMatrix k θ a (SimpleClass.unit k C) / premodularDim k θ by
          simp only [v, sMatrix_unit_right]
          field_simp [hd a], ← Finset.sum_div, h]
      simp only [eq_comm (a := SimpleClass.unit k C)]
      split_ifs
      · exact div_self (hdim ▸ hw)
      · exact zero_div _
    rw [hψ, hone, ← (Linear.homCongr k i (Iso.refl X)).finrank_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm _ (Module.finrank k _ : k), ← Finset.mul_sum, hvc, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end TensorCat
