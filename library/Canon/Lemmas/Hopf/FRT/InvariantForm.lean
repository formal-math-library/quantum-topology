/-
The matrix of the metric relations is the matrix of the invariant form of the vector representation.
-/
import Canon.Lemmas.Hopf.FRT.ClassicalVectorRepBCD
import Canon.Lemmas.Hopf.FRT.YangBaxterBCD
import Canon.Lemmas.Links3.QuantumGroup.ClassicalForm

/-!
# The invariant form of the vector representation

The metric relations of the quantised coordinate algebras of types `B`, `C` and `D` are written with
a matrix `C`.  It is the matrix of a bilinear form on the vector representation that the quantised
enveloping algebra preserves.

## Main results

* `ClassicalSeries.IsVectorRepresentation.sum_transpose_mul_formMatrix_mul`
-/

open scoped TensorProduct

open Matrix QuantumGroup Coalgebra Bialgebra.FRT

universe u

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}

/-- The second metric relation `C Tᵗ C⁻¹ T = 1`, read as `Tᵗ C T = C`. -/
theorem transpose_mul_formMatrix_mul {B : Type*} [Semiring B] [Algebra k B]
    {X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B}
    (h : (S.formMatrix n t).map (algebraMap k B) * Xᵀ *
      (S.formMatrix n t)⁻¹.map (algebraMap k B) * X = 1) :
    Xᵀ * (S.formMatrix n t).map (algebraMap k B) * X =
      (S.formMatrix n t).map (algebraMap k B) := by
  obtain ⟨c, hc, hFF⟩ : ∃ c : k, c * c = 1 ∧ S.formMatrix n t * S.formMatrix n t = c • 1 :=
    ⟨if S = C then -1 else 1, by split_ifs <;> simp, Published3.formMatrix_mul_formMatrix S n t⟩
  have hF : (S.formMatrix n t)⁻¹ = c • S.formMatrix n t :=
    Matrix.inv_eq_right_inv (by rw [Matrix.mul_smul, hFF, smul_smul, hc, one_smul])
  have hmap (a : k) (M : Matrix (Fin (S.dim n)) (Fin (S.dim n)) k) :
      (a • M).map (algebraMap k B) = a • M.map (algebraMap k B) :=
    Matrix.ext fun i j => by
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        map_mul, Algebra.smul_def]
  have h2 := congrArg ((S.formMatrix n t).map (algebraMap k B) * ·) h
  simp only [hF, hmap, Matrix.mul_one, ← Matrix.mul_assoc] at h2
  rw [← Matrix.map_mul, hFF, hmap, Matrix.map_one _ (map_zero _) (map_one _)] at h2
  simpa [Matrix.mul_assoc, smul_smul, hc] using h2

/-- The form with the matrix `C` of the metric relations is invariant: if the coproduct of `x` is
`∑ a i ⊗ b i`, then `∑ π(a i)ᵀ C π(b i) = ε(x) C`. -/
theorem IsVectorRepresentation.sum_transpose_mul_formMatrix_mul (hS : S ≠ A) (hn : S.minParam ≤ n)
    (hq : (t ^ S.scale) ^ 2 ≠ 1)
    {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
      Matrix (Fin (S.dim n)) (Fin (S.dim n)) k} (hπ : S.IsVectorRepresentation n t π)
    {x : Uq k t (RootDatum.rootLattice (S.cartanDatum n))} {ι : Type*} {s : Finset ι}
    {a b : ι → Uq k t (RootDatum.rootLattice (S.cartanDatum n))}
    (hx : Bialgebra.comulAlgHom k _ x = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    ∑ i ∈ s, (π (a i))ᵀ * S.formMatrix n t * π (b i) =
      Bialgebra.counitAlgHom k _ x • S.formMatrix n t := by
  rw [Bialgebra.comulAlgHom_apply] at hx
  rw [Bialgebra.counitAlgHom_apply]
  obtain ⟨d, hd⟩ := exists_isVector hS hq
  have h := transpose_mul_formMatrix_mul
    ((form_right_iff_gauge hS hd (coordFun π)).2 (intertwines_gauge hS hn hd hπ .cap))
  ext i j
  have e := congrArg (fun f : WithConv (_ →ₗ[k] k) => f x) (congrFun (congrFun h i) j)
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, WithConv.ofConv_sum,
    LinearMap.sum_apply, LinearMap.convMul_apply, hx, map_sum, TensorProduct.map_tmul,
    LinearMap.mul'_apply, WithConv.ofConv_smul, LinearMap.smul_apply, coordFun_apply, smul_eq_mul,
    LinearMap.convOne_apply] at e
  rw [Finset.sum_comm] at e
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm] using e

end ClassicalSeries
