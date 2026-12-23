/-
The coproduct of the generators of the h-adic quantum group as a product of matrices.
-/
import Mathlib.LinearAlgebra.Contraction
import Canon.FurtherTheory.HadicRepAlgebra
import Canon.Lemmas.FurtherTheory.FockRosly.OperatorMatrix
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRepDual

/-!
# The coproduct of the generators as a product of matrices

A generator `g` of the h-adic quantum group acts on a product by a twisted Leibniz rule. The rule
is that of the product of upper triangular matrices: the matrix of `g` on a tensor product is the
product of its matrices on the factors.

## Main definitions

* `FurtherTheory.generatorMatrix W g`: the matrix of the generator `g` on `W`.

## Main results

* `FurtherTheory.intertwines_hom`: morphisms carry the matrices of the generators to each other.
* `FurtherTheory.generatorMatrix_tensorObj`, `generatorMatrix_dual_tensorObj`: the matrix on a
  tensor product and on its dual.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The upper triangular matrix of a generator of the h-adic quantum group on a weight
representation, with the generator in its corner; products of such matrices give the coproduct. -/
def generatorMatrix (W : HadicWeightRep Λ B α) :
    𝔥 ⊕ ι ⊕ ι → Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ W.M)
  | .inl x => !![1, W.H x; 0, 1]
  | .inr (.inl i) => !![1, W.E i; 0, W.K (α i)]
  | .inr (.inr i) => !![W.K (-α i), W.F i; 0, 1]

theorem generatorMatrix_zero_one (W : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    generatorMatrix W g 0 1 = generatorOp W g := by
  obtain x | i | i := g <;> rfl

theorem intertwines_hom {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') (g : 𝔥 ⊕ ι ⊕ ι) :
    Intertwines f.hom (generatorMatrix W g) (generatorMatrix W' g) := fun i j => by
  obtain x | k | k := g <;> fin_cases i <;> fin_cases j <;>
    simp [generatorMatrix, f.comm_H, f.comm_E, f.comm_F, HadicWeightRep.Hom.comm_K,
      Module.End.one_eq_id]

/-- The transpose of a morphism of weight representations, as a morphism of the duals. -/
def dualHom {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') : W'.dual ⟶ W.dual where
  hom := LinearMap.dualMap f.hom
  comm_H x := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun v =>
    congrArg (fun w => -φ w) (LinearMap.congr_fun (f.comm_H x) v).symm
  comm_E k := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun v =>
    congrArg (fun w => -φ w) ((LinearMap.congr_fun (f.comm_E k) _).trans
      (congrArg (W'.E k) (LinearMap.congr_fun (f.comm_K (-α k)) v))).symm
  comm_F k := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun v =>
    congrArg (fun w => -φ w) ((LinearMap.congr_fun (f.comm_K (α k)) _).trans
      (congrArg (W'.K (α k)) (LinearMap.congr_fun (f.comm_F k) v))).symm

/-- Every generator has the identity matrix on the trivial representation. -/
theorem generatorMatrix_trivial (g : 𝔥 ⊕ ι ⊕ ι) :
    generatorMatrix (HadicWeightRep.trivial Λ B α) g = 1 := by
  rw [Matrix.one_fin_two]
  obtain x | k | k := g <;> rfl

theorem generatorMatrix_dual_trivial (g : 𝔥 ⊕ ι ⊕ ι) :
    generatorMatrix (HadicWeightRep.dual (HadicWeightRep.trivial Λ B α)) g = 1 := by
  rw [Matrix.one_fin_two]
  have h₀ (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) : -φ 0 = 0 := by rw [map_zero, neg_zero]
  have h₁ (x) : (HadicWeightRep.dual (HadicWeightRep.trivial Λ B α)).H x = 0 :=
    LinearMap.ext fun φ => LinearMap.ext fun _ => h₀ φ
  have h₂ (i) : (HadicWeightRep.dual (HadicWeightRep.trivial Λ B α)).E i = 0 :=
    LinearMap.ext fun φ => LinearMap.ext fun _ => h₀ φ
  have h₃ (i) : (HadicWeightRep.dual (HadicWeightRep.trivial Λ B α)).F i = 0 :=
    LinearMap.ext fun φ => LinearMap.ext fun _ => h₀ φ
  have h₄ (μ) : (HadicWeightRep.dual (HadicWeightRep.trivial Λ B α)).K μ = 1 := rfl
  obtain x | k | k := g <;> simp only [generatorMatrix, h₁, h₂, h₃, h₄]

/-- The coproduct: the matrix on a tensor product is the product of the matrices on the factors. -/
theorem generatorMatrix_tensorObj (W W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2)
    (v : W.M) (w : W'.M) :
    generatorMatrix (W.tensorObj W') g i j (v ⊗ₜ[ℂ⟦X⟧] w) =
      ∑ k, generatorMatrix W g i k v ⊗ₜ[ℂ⟦X⟧] generatorMatrix W' g k j w := by
  rw [Fin.sum_univ_two]
  obtain x | k | k := g <;> fin_cases i <;> fin_cases j <;>
    simp only [generatorMatrix, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, LinearMap.zero_apply, tmul_zero, zero_tmul, add_zero, zero_add,
      Module.End.one_apply] <;>
    first | rfl | exact add_comm (G := W.M ⊗[ℂ⟦X⟧] W'.M) _ _

theorem K_neg_apply (W : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥) (v : W.M) :
    W.K μ (W.K (-μ) v) = v := by
  rw [← Module.End.mul_apply, ← HadicWeightRep.K_add, add_neg_cancel, HadicWeightRep.K_zero,
    Module.End.one_apply]

/-- The matrix on the dual of a tensor product is the product of the matrices on the duals of the
factors, in the opposite order. -/
theorem generatorMatrix_dual_tensorObj (W W' : HadicWeightRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) :
    generatorMatrix (HadicWeightRep.dual (W.tensorObj W')) g i j
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ)) =
      ∑ k, TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
        (generatorMatrix (HadicWeightRep.dual W) g k j φ ⊗ₜ[ℂ⟦X⟧]
          generatorMatrix (HadicWeightRep.dual W') g i k ψ) := by
  rw [Fin.sum_univ_two]
  refine TensorProduct.ext' fun v w => ?_
  obtain x | k | k := g <;> fin_cases i <;> fin_cases j
  · change φ v * ψ w = φ v * ψ w + 0 * -ψ _
    ring
  · change -(φ (W.H x v) * ψ w + φ v * ψ (W'.H x w)) = -φ (W.H x v) * ψ w + φ v * -ψ (W'.H x w)
    ring
  · change 0 = φ v * 0 + 0 * ψ w
    ring
  · change φ v * ψ w = -φ _ * 0 + φ v * ψ w
    ring
  · change φ v * ψ w = φ v * ψ w + 0 * -ψ _
    ring
  · change -(φ (W.E k (W.K (-α k) v)) * ψ (W'.K (α k) (W'.K (-α k) w)) +
      φ (W.K (-α k) v) * ψ (W'.E k (W'.K (-α k) w))) =
      -φ (W.E k (W.K (-α k) v)) * ψ w + φ (W.K (-α k) v) * -ψ (W'.E k (W'.K (-α k) w))
    rw [K_neg_apply]
    ring
  · change 0 = φ v * 0 + 0 * ψ _
    ring
  · change φ (W.K (-α k) v) * ψ (W'.K (-α k) w) =
      -φ _ * 0 + φ (W.K (-α k) v) * ψ (W'.K (-α k) w)
    ring
  · change φ (W.K (- -α k) v) * ψ (W'.K (- -α k) w) =
      φ (W.K (- -α k) v) * ψ (W'.K (- -α k) w) + 0 * -ψ _
    ring
  · change -(φ (W.K (α k) (W.F k v)) * ψ (W'.K (α k) w) +
      φ (W.K (α k) (W.K (-α k) v)) * ψ (W'.K (α k) (W'.F k w))) =
      -φ (W.K (α k) (W.F k v)) * ψ (W'.K (- -α k) w) + φ v * -ψ (W'.K (α k) (W'.F k w))
    rw [K_neg_apply, neg_neg]
    ring
  · change 0 = φ _ * 0 + 0 * ψ w
    ring
  · change φ v * ψ w = -φ _ * 0 + φ v * ψ w
    ring

end FurtherTheory
