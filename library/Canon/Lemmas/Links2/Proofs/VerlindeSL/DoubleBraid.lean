/-
The double braiding with the vector comodule and the official monodromy.
-/
import Canon.Lemmas.Links2.OqSL.Coquasitriangular
import Canon.Lemmas.VerlindeSL.JucysMurphy
import Canon.Published2.ComoduleBraiding

/-!
# The double braiding with the vector comodule of `O_q(SL_n)`

The proofs write down the double braiding of a comodule with the vector comodule by the matrix
coefficients of the vector representation. Officially it is the monodromy of two comodules for the
universal R-form of `O_q(SL_n)`.

## Main results

* `Published2.Links.VerlindeSL.rightR_eq`: the first operator is the R-matrix;
* `Published2.Links.VerlindeSL.rightRT_eq`: the second one is the R-matrix in the other order,
  between two exchanges of the factors;
* `Published2.Links.VerlindeSL.doubleBraid_eq`: the double braiding is the monodromy.
-/

noncomputable section

open scoped TensorProduct
open QuantumGroup

namespace Published2.Links.VerlindeSL

/-! ### The R-form on the generators -/

section Form

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {c : k} (hc : c ^ n * (q : k) = 1)

/-- The official R-form with a generator as second argument. -/
theorem rForm_x (a : (OqSL k q n).1) (i j : Fin n) :
    Published2.OqSL.rForm hc a (OqSL.x i j) = OqSL.rRep q hc a i j :=
  LinearMap.congr_fun (OqSL.rForm_form_x hc i j) a

/-- The official R-form with a generator as first argument. -/
theorem rForm_x_left (a : (OqSL k q n).1) (i j : Fin n) :
    Published2.OqSL.rForm hc (OqSL.x j i) a = OqSL.rRep q hc (OqSL.transposeHom a) i j := by
  have h : a ∈ Algebra.adjoin k
      (Set.range fun p : Fin n × Fin n => (OqSL.x p.1 p.2 : (OqSL k q n).1)) := by
    rw [OqSL.adjoin_range_x]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction generalizing i j with
  | mem a ha =>
    obtain ⟨⟨s, r⟩, rfl⟩ := ha
    rw [rForm_x, OqSL.transposeHom_x, OqSL.rRep_x, OqSL.rRep_x, rMat_apply, rMat_apply]
    congr 1
    · by_cases h : j = i ∧ s = r
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, if_true, eq_comm]
      · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩]
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
      · rintro ⟨⟨rfl, rfl⟩, h⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
  | algebraMap t =>
    refine (LinearMap.congr_fun (OqSL.rPairLin_algebraMap hc t) (OqSL.x j i)).trans ?_
    rw [AlgHom.commutes, AlgHom.commutes, LinearMap.smul_apply, OqSL.coalgebra_counit_x,
      Matrix.algebraMap_matrix_apply]
    simp [eq_comm]
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, Matrix.add_apply, ha, hb]
  | mul a b _ _ ha hb =>
    refine (LinearMap.congr_fun (OqSL.rPairLin_mul hc a b) (OqSL.x j i)).trans ?_
    rw [map_mul, map_mul, Matrix.mul_apply]
    refine (LinearMap.convMul_apply ..).trans ?_
    rw [OqSL.coalgebra_comul_x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← ha, ← hb, mul_comm]
    rfl

end Form

/-! ### The operators -/

section Bialgebra

variable {k A : Type*} [Field k] [Ring A] [Bialgebra k A] {r : A →ₗ[k] A →ₗ[k] k}
  (hr : HopfAlgebra.IsCoquasitriangular r) (X Y : Comod k A)

/-- The official R-matrix, if the coaction of the second vector is given by a sum. -/
theorem rMatrix_tmul {ι : Type*} [Fintype ι] (x : X) {y : Y} {y₀ : ι → Y} {y₁ : ι → A}
    (hy : Y.coact y = ∑ i, y₀ i ⊗ₜ y₁ i) :
    ComoduleBraiding.rMatrix hr X Y (x ⊗ₜ y) =
      ∑ i, TensorProduct.rid k X ((r.flip (y₁ i)).lTensor X (X.coact x)) ⊗ₜ y₀ i := by
  simp only [ComoduleBraiding.rMatrix, LinearMap.comp_apply, TensorProduct.map_tmul, hy]
  generalize X.coact x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht, Finset.sum_add_distrib]
  | tmul x a => simp [TensorProduct.tmul_sum, TensorProduct.smul_tmul']

/-- The official R-matrix in the other order, between two exchanges of the factors. -/
theorem comm_rMatrix_comm_tmul {ι : Type*} [Fintype ι] (x : X) {y : Y} {y₀ : ι → Y} {y₁ : ι → A}
    (hy : Y.coact y = ∑ i, y₀ i ⊗ₜ y₁ i) :
    TensorProduct.comm k Y X (ComoduleBraiding.rMatrix hr Y X (y ⊗ₜ x)) =
      ∑ i, TensorProduct.rid k X ((r (y₁ i)).lTensor X (X.coact x)) ⊗ₜ y₀ i := by
  simp only [ComoduleBraiding.rMatrix, LinearMap.comp_apply, TensorProduct.map_tmul, hy]
  generalize X.coact x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, ht,
      Finset.sum_add_distrib]
  | tmul x a => simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul']

end Bialgebra

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1) (X : FDComod ℂ (OqSL ℂ q n).1)

/-- **The first operator of the proofs is the official R-matrix** of a comodule and the vector
comodule. -/
theorem rightR_eq : VerlindeSL.rightR hc X =
    ComoduleBraiding.rMatrix (Published2.OqSL.isCoquasitriangular_rForm hc) X.toComod
      (OqSL.vectorComodule q n).toComod := by
  refine TensorProduct.ext (LinearMap.ext fun x => LinearMap.pi_ext' fun j =>
    LinearMap.ext_ring ?_)
  refine (VerlindeSL.rightR_tmul_single hc X x j).trans (.trans (Finset.sum_congr rfl fun i _ => ?_)
    (rMatrix_tmul (Published2.OqSL.isCoquasitriangular_rForm hc) X.toComod
      (OqSL.vectorComodule q n).toComod x (OqSL.vectorCoact_single q n j)).symm)
  rw [show OqSL.rCoeff q hc i j = (Published2.OqSL.rForm hc).flip (OqSL.x i j) from
    LinearMap.ext fun a => (rForm_x hc a i j).symm]
  rfl

/-- **The second operator of the proofs is the official R-matrix** of the vector comodule and a
comodule, between two exchanges of the factors. -/
theorem rightRT_eq : VerlindeSL.rightRT hc X = (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
    ComoduleBraiding.rMatrix (Published2.OqSL.isCoquasitriangular_rForm hc)
      (OqSL.vectorComodule q n).toComod X.toComod ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap := by
  refine TensorProduct.ext (LinearMap.ext fun x => LinearMap.pi_ext' fun j =>
    LinearMap.ext_ring ?_)
  refine (VerlindeSL.rightRT_tmul_single hc X x j).trans (.trans
    (Finset.sum_congr rfl fun i _ => ?_) (comm_rMatrix_comm_tmul
      (Published2.OqSL.isCoquasitriangular_rForm hc) X.toComod (OqSL.vectorComodule q n).toComod x
      (OqSL.vectorCoact_single q n j)).symm)
  rw [show VerlindeSL.rCoeffT hc j i = Published2.OqSL.rForm hc (OqSL.x i j) from
    LinearMap.ext fun a => (rForm_x_left hc a j i).symm]
  rfl

/-- **The double braiding of the proofs is the official monodromy** of a comodule and the vector
comodule. -/
theorem doubleBraid_eq : VerlindeSL.doubleBraid hc X =
    ComoduleBraiding.monodromy (Published2.OqSL.isCoquasitriangular_rForm hc) X.toComod
      (OqSL.vectorComodule q n).toComod := by
  rw [VerlindeSL.doubleBraid, rightR_eq, rightRT_eq]
  rfl

end Published2.Links.VerlindeSL
