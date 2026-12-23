/-
The matrices of the generators `E_i` on tensor powers in the proofs are those of the official
operators.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.QuantumInvariant.LongKnotAction
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The generator `E_i` on a tensor power, as a matrix

`QuantumInvariant.slotE C s ρ i m` is the matrix of `E_i` on the `m`-th tensor power of a module `ρ`
in matrix form, over a field with a unit `s`, the parameter being a power of `s`.  It is the matrix
of the operator of the official iterated coproduct `QuantumGroup.Uq.iteratedComulE`, for every such
module.

The official operator `QuantumGroup.IntegrableModule.piTensorE` is that of `E_i` on a tensor product
of integrable highest weight modules `V(λ)` over `ℚ(q)`.  For the tensor powers of one module `V(λ)`
of finite dimension it has the matrix `slotE`, with the field `ℚ(q)` mapped to the field of `ρ`.

## Main results

* `Published2.Links.TensorPower.toMatrix_iteratedComulE`: `slotE` is the matrix of the iterated
  coproduct.
* `Published2.Links.TensorPower.existsUnique_isMatrixForm`: a module `V(λ)` of finite dimension has
  exactly one matrix form over a larger field.
* `Published2.Links.TensorPower.IsMatrixForm.slotE_eq`: `slotE` of this matrix form is the matrix of
  `piTensorE`.
-/

open Module QuantumGroup QuantumInvariant SiteMatrix
open scoped TensorProduct

noncomputable section

namespace Published2.Links.TensorPower

section Matrix

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] {m : ℕ} {M : Fin m → Type*}
  [∀ j, AddCommGroup (M j)] [∀ j, Module k (M j)]

/-- The entries of the matrix of a tensor product of operators are the products of entries. -/
theorem toMatrix_map (b : ∀ j, Basis ι k (M j)) (f : ∀ j, M j →ₗ[k] M j) (p r : Fin m → ι) :
    LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct b)
        (PiTensorProduct.map f) p r =
      ∏ j, LinearMap.toMatrix (b j) (b j) (f j) (p j) (r j) := by
  simp [LinearMap.toMatrix_apply, PiTensorProduct.map_tprod]

/-- A pure tensor of operators, each depending on an element, is the tensor product of the operators
of the elements. -/
theorem piTensorHomMap₂_tprod_tprod {A : Fin m → Type*} [∀ j, AddCommGroup (A j)]
    [∀ j, Module k (A j)] (f : ∀ j, A j →ₗ[k] M j →ₗ[k] M j) (a : ∀ j, A j) :
    PiTensorProduct.piTensorHomMap₂ (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k a) =
      PiTensorProduct.map fun j => f j (a j) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp [PiTensorProduct.map_tprod]

end Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of the matrix of `E_i` on a tensor power: a sum over the place of `E_i`, with `K_i`
in the places before it and the identity in the places after it. -/
theorem slotE_apply (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (i : I) :
    ∀ (m : ℕ) (p r : Fin m → ι), slotE C s ρ i m p r = ∑ j : Fin m, ∏ j',
      ρ (if j' < j then Uq.K K _ _ ((RootDatum.rootLattice C).root i)
        else if j' = j then Uq.E K _ _ i else 1) (p j') (r j')
  | 0, _, _ => rfl
  | m + 1, p, r => by
    rw [slotE_succ, Matrix.add_apply, extend_mul_single_last_apply, Fin.sum_univ_castSucc,
      extend_apply, slotE_apply ρ i m]
    congr 1
    · simp only [Fin.prod_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
        (Fin.castSucc_lt_last _).not_gt, (Fin.castSucc_lt_last _).ne', if_false, map_one,
        Matrix.one_apply]
      split_ifs with h
      · simp [Fin.init]
      · simp
    · simp [Fin.prod_univ_castSucc, Fin.castSucc_lt_last, powOp_apply, Fin.init]

/-- **The matrix of `E_i` on a tensor power is that of the official iterated coproduct.**  For every
module `ρ` in matrix form and every `m`, the `m`-fold tensor power of the quantum group acts on the
`m`-th tensor power of the column vectors factor by factor, and `slotE` is the matrix, in the basis
of pure tensors, of the operator of `QuantumGroup.Uq.iteratedComulE`. -/
theorem toMatrix_iteratedComulE
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (i : I) (m : ℕ) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun K ι)
        (Basis.piTensorProduct fun _ => Pi.basisFun K ι)
        (PiTensorProduct.piTensorHomMap₂ (PiTensorProduct.tprod K fun _ =>
            Matrix.toLin'.toLinearMap ∘ₗ ρ.toLinearMap)
          (Uq.iteratedComulE K (s ^ C.index) (RootDatum.rootLattice C) m i)) =
      slotE C s ρ i m := by
  ext p r
  rw [slotE_apply, Uq.iteratedComulE, map_sum, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [piTensorHomMap₂_tprod_tprod, toMatrix_map]
  refine Finset.prod_congr rfl fun j' _ => ?_
  rw [LinearMap.toMatrix_eq_toMatrix']
  exact congrFun₂ (LinearMap.toMatrix'_toLin' _) _ _

section BaseChange

variable {Λ K₀ B : Type*} [AddCommGroup Λ] [Field K₀] [Algebra K₀ K] [Ring B] [Algebra K₀ B]
  [Algebra K B] [IsScalarTower K₀ K B] {q₀ : K₀ˣ} {q : Kˣ} {R : LatticeDatum C Λ}

omit [Fintype I] [DecidableEq I] in
/-- A homomorphism from the quantum group over a field to an algebra over a larger field extends to
the quantum group over the larger field, with the same values on the generators. -/
theorem exists_extension (hq : Units.map (algebraMap K₀ K).toMonoidHom q₀ = q)
    (f : Uq K₀ q₀ R →ₐ[K₀] B) :
    ∃ g : Uq K q R →ₐ[K] B, (∀ i, g (Uq.E K q R i) = f (Uq.E K₀ q₀ R i)) ∧
      (∀ i, g (Uq.F K q R i) = f (Uq.F K₀ q₀ R i)) ∧
        ∀ μ, g (Uq.K K q R μ) = f (Uq.K K₀ q₀ R μ) := by
  have hpow : ∀ n : ℤ, algebraMap K₀ K ((q₀ ^ n : K₀ˣ) : K₀) = ((q ^ n : Kˣ) : K) := fun n => by
    rw [← hq, ← map_zpow]
    rfl
  have hpow' : ∀ d : ℕ, Units.map (algebraMap K₀ K).toMonoidHom (q₀ ^ d) = q ^ d := fun d => by
    rw [← hq, map_pow]
  have hd : ∀ i, algebraMap K₀ K (((q₀ ^ C.d i : K₀ˣ) : K₀) - ((q₀ ^ C.d i)⁻¹ : K₀ˣ))⁻¹ =
      (((q ^ C.d i : Kˣ) : K) - ((q ^ C.d i)⁻¹ : Kˣ))⁻¹ := fun i => by
    rw [map_inv₀, map_sub, ← hpow', ← map_inv]
    rfl
  refine ⟨Uq.lift (fun i => f (Uq.E K₀ q₀ R i)) (fun i => f (Uq.F K₀ q₀ R i))
    (fun μ => f (Uq.K K₀ q₀ R μ)) (by rw [Uq.K_zero, map_one])
    (fun μ ν => by rw [← map_mul, Uq.K_mul_K])
    (fun μ i => by rw [← map_mul, Uq.K_mul_E, map_smul, ← algebraMap_smul K, hpow, map_mul])
    (fun μ i => by rw [← map_mul, Uq.K_mul_F, map_smul, ← algebraMap_smul K, hpow, map_mul])
    (fun i => by
      rw [← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, map_smul, ← algebraMap_smul K, hd,
        map_sub])
    (fun i j hij => by rw [← map_mul, Uq.E_mul_F_comm hij, map_mul])
    (fun i j hij => by
      rw [← hpow', qSerre_units_map, ← map_qSerre, Uq.qSerre_E hij, map_zero])
    (fun i j hij => by
      rw [← hpow', qSerre_units_map, ← map_qSerre, Uq.qSerre_F hij, map_zero]), ?_, ?_, ?_⟩
  · exact fun i => Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i
  · exact fun i => Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i
  · exact fun μ => Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

end BaseChange

section Integrable

variable [Algebra (RatFunc ℚ) K] {P : Type*} [AddCommGroup P] {W : WeightLattice C P} {lam : P}
  {hlam : W.IsDominant lam} (b : Basis ι (RatFunc ℚ) (IntegrableModule W lam hlam))

/-- The matrix over `K`, in a basis of `V(λ)`, of the action of an element of the quantum group over
`ℚ(q)`. -/
def actionMatrix :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum →ₐ[RatFunc ℚ]
      Matrix ι ι K :=
  (Algebra.ofId (RatFunc ℚ) K).mapMatrix.comp
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul _ _ _))

/-- The representation `ρ` over `K` is the module `V(λ)` in matrix form: in a basis of `V(λ)`, the
generators `E_i`, `F_i` and `K_i = q ^ (d_i h_i)` have the matrices of their actions on `V(λ)`. -/
def IsMatrixForm (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) : Prop :=
  (∀ i, ρ (Uq.E K _ _ i) = actionMatrix b (Uq.E _ _ _ i)) ∧
    (∀ i, ρ (Uq.F K _ _ i) = actionMatrix b (Uq.F _ _ _ i)) ∧
      ∀ i, ρ (Uq.K K _ _ ((RootDatum.rootLattice C).root i)) =
        actionMatrix b (Uq.K _ _ _ (W.torusDatum.root i))

/-- A module `V(λ)` of finite dimension has exactly one matrix form in a given basis over a field
that `ℚ(q)` maps to, the image of `q` being the parameter. -/
theorem existsUnique_isMatrixForm
    (hs : algebraMap (RatFunc ℚ) K RatFunc.X = ((s ^ C.index : Kˣ) : K)) :
    ∃! ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K, IsMatrixForm b ρ := by
  obtain ⟨ρ, hE, hF, hK⟩ := exists_extension (K := K)
    (q₀ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (Units.ext hs)
    ((actionMatrix (K := K) b).comp (Uq.ofRootLattice _ W.torusDatum))
  refine ⟨ρ, ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, fun σ hσ => ?_⟩
  · rw [hE, AlgHom.comp_apply, Uq.ofRootLattice_E]
  · rw [hF, AlgHom.comp_apply, Uq.ofRootLattice_F]
  · rw [hK, AlgHom.comp_apply, Uq.ofRootLattice_K, Uq.rootSum_root]
  · refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
    · rw [hσ.1, hE, AlgHom.comp_apply, Uq.ofRootLattice_E]
    · rw [hσ.2.1, hF, AlgHom.comp_apply, Uq.ofRootLattice_F]
    · refine (hσ.2.2 i).trans ?_
      rw [hK, AlgHom.comp_apply, Uq.ofRootLattice_K]
      exact congrArg _ (congrArg _ (Uq.rootSum_root _ i).symm)

/-- **The matrix of `E_i` on a tensor power of `V(λ)` is that of the official operator**
`QuantumGroup.IntegrableModule.piTensorE`, in the basis of pure tensors, with its entries mapped to
the field of the matrix form. -/
theorem IsMatrixForm.slotE_eq
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} (hρ : IsMatrixForm b ρ)
    (i : I) (m : ℕ) :
    slotE C s ρ i m = (LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin m => b)
      (Basis.piTensorProduct fun _ => b)
      (IntegrableModule.piTensorE W (fun _ => lam) (fun _ => hlam) i)).map
        (algebraMap (RatFunc ℚ) K) := by
  ext p r
  rw [slotE_apply, IntegrableModule.piTensorE_eq_sum_lsmul, map_sum, Matrix.map_apply,
    Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toMatrix_map, map_prod]
  refine Finset.prod_congr rfl fun j' _ => ?_
  split_ifs
  · rw [hρ.2.2]
    rfl
  · rw [hρ.1]
    rfl
  · rw [map_one, map_one, LinearMap.toMatrix_one, Matrix.one_apply, Matrix.one_apply,
      apply_ite (algebraMap (RatFunc ℚ) K), map_one, map_zero]

end Integrable

end Published2.Links.TensorPower

end
