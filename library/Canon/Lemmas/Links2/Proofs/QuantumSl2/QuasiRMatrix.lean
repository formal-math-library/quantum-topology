import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.BlockHighestWeight
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The quasi-`R`-matrix of quantum `SL₂` on a tensor power of a Weyl module

Let `V` be the Weyl module of highest weight `n` of quantum `SL₂` at a unit `v` of a field. The
proofs on coloured Jones polynomials write operators on `p + 1` copies of `V`, the sites, as
matrices indexed by labellings of the sites. Their operator `QuantumGroup.Sl2RMatrix.thetaLastOp`
is the quasi-`R`-matrix with `F` on the first `p` sites and `E` at the last one. It is the official
quasi-`R`-matrix `QuantumGroup.LusztigRep.quasiR` on the tensor product of `V ⊗ ⋯ ⊗ V` with `V`, for
every `v`, `n` and `p`.

## Main results

* `Published2.Links.SlTwoQuasiR.toMatrix_tensorPower_F`: the action of `F` on the tensor power.
* `Published2.Links.SlTwoQuasiR.toMatrix_quasiR`: the two quasi-`R`-matrices agree.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
open QuantumGroup.Sl2RMatrix SiteMatrix

noncomputable section

namespace Published2.Links.SlTwoQuasiR

variable {k : Type u} [Field k] (v : kˣ) (n : ℕ)

/-- The official Weyl module of highest weight `n` of quantum `SL₂`. -/
abbrev weylModule : LusztigRep sl2 k v :=
  LusztigRep.weyl sl2 k v n n rfl

/-- The official tensor product `V ⊗ (V ⊗ ⋯)` of `p` copies of the Weyl module `V`. The factors
belong to the sites in reverse order, the first factor to the last site: the proofs use the opposite
coproduct. -/
def tensorPower : ℕ → LusztigRep sl2 k v
  | 0 => 𝟙_ (LusztigRep sl2 k v)
  | p + 1 => weylModule v n ⊗ tensorPower p

/-- The basis of the tensor power given by the labellings of the sites. -/
def tensorBasis : ∀ p, Module.Basis (Fin p → Fin (n + 1)) k (tensorPower v n p).V
  | 0 => Module.Basis.singleton (Fin 0 → Fin (n + 1)) k
  | p + 1 => ((Pi.basisFun k (Fin (n + 1))).tensorProduct (tensorBasis p)).reindex
      (Fin.snocEquiv fun _ => Fin (n + 1))

/-- The matrix of a tensor product of operators on the last site and on the others. -/
theorem toMatrix_map (p : ℕ) (f : Module.End k (Fin (n + 1) → k))
    (g : Module.End k (tensorPower v n p).V) :
    LinearMap.toMatrix (tensorBasis v n (p + 1)) (tensorBasis v n (p + 1))
        (TensorProduct.map f g : Module.End k ((Fin (n + 1) → k) ⊗[k] (tensorPower v n p).V)) =
      extend (LinearMap.toMatrix (tensorBasis v n p) (tensorBasis v n p) g) *
        single (Fin.last p) (LinearMap.toMatrix' f) := by
  ext b a
  rw [extend_mul_single_last_apply, mul_comm]
  let B := (Pi.basisFun k (Fin (n + 1))).tensorProduct (tensorBasis v n p)
  have h := congrFun (congrFun (TensorProduct.toMatrix_map (Pi.basisFun k (Fin (n + 1)))
    (tensorBasis v n p) (Pi.basisFun k (Fin (n + 1))) (tensorBasis v n p) f g)
    (b (Fin.last p), Fin.init b)) (a (Fin.last p), Fin.init a)
  rw [Matrix.kroneckerMap_apply, LinearMap.toMatrix_apply] at h
  refine (LinearMap.toMatrix_apply _ _ _ b a).trans (Eq.trans ?_ h)
  change ((B.reindex (Fin.snocEquiv fun _ => Fin (n + 1))).repr (TensorProduct.map f g
    (B.reindex (Fin.snocEquiv fun _ => Fin (n + 1)) a))) b = _
  rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  rfl

/-- The divided powers of `E` on the Weyl module are the matrices of the proofs. -/
theorem toMatrix_weyl_E (r : ℕ) :
    LinearMap.toMatrix' ((weylModule v n).ρ (RestrictedUq.E sl2.latticeDatum k v 0 r) :
      Module.End k (Fin (n + 1) → k)) = Sl2Weyl.EDiv v n r := by
  have h := sl2.weylMatrixRep_E k v n n rfl 0 r
  have hd : v ^ sl2.cartan.d default = v := pow_one v
  rw [hd] at h
  rw [← h]
  exact LinearMap.toMatrix'_toLin' _

/-- The operator `F` on the Weyl module is the matrix of the proofs. -/
theorem toMatrix_weyl_F :
    LinearMap.toMatrix' ((weylModule v n).ρ (RestrictedUq.F sl2.latticeDatum k v 0 1) :
      Module.End k (Fin (n + 1) → k)) = Sl2Weyl.F v n := by
  have h := sl2.weylMatrixRep_F k v n n rfl 0 1
  have hd : v ^ sl2.cartan.d default = v := pow_one v
  have hF := Sl2Weyl.F_pow v n 1
  rw [pow_one, qFactorial_one, one_smul] at hF
  rw [hd, ← hF] at h
  rw [← h]
  exact LinearMap.toMatrix'_toLin' _

/-- The operator `K⁻¹` on the Weyl module is the matrix of the proofs. -/
theorem toMatrix_weyl_Kinv :
    LinearMap.toMatrix' ((weylModule v n).ρ (RestrictedUq.K sl2.latticeDatum k v
      (-sl2.latticeDatum.root 0)) : Module.End k (Fin (n + 1) → k)) = Sl2Weyl.Kinv v n := by
  have h := sl2.weylMatrixRep_K k v n n rfl (-sl2.latticeDatum.root 0)
  refine (LinearMap.toMatrix'_toLin' _).trans (h.trans ?_)
  unfold Sl2Weyl.Kinv
  congr 1
  funext j
  congr 2
  change -((1 : ℕ) • ((n : ℤ) - (j : ℕ) • (2 : ℤ))) = _
  rw [one_smul, nsmul_eq_mul]
  ring

/-- The operator `F` on the tensor power is the one of the proofs. -/
theorem toMatrix_tensorPower_F (p : ℕ) :
    LinearMap.toMatrix (tensorBasis v n p) (tensorBasis v n p)
      ((tensorPower v n p).ρ (RestrictedUq.F sl2.latticeDatum k v 0 1)) = fAll v n p := by
  induction p with
  | zero =>
    have h : (tensorPower v n 0).ρ (RestrictedUq.F sl2.latticeDatum k v 0 1) = 0 :=
      RestrictedUq.trivialRep_F _ _ _ _ _
    rw [h, map_zero]
    exact (Finset.sum_of_isEmpty _).symm
  | succ p ih =>
    have h : (tensorPower v n (p + 1)).ρ (RestrictedUq.F sl2.latticeDatum k v 0 1) =
        TensorProduct.map ((weylModule v n).ρ (RestrictedUq.K sl2.latticeDatum k v
          (-sl2.latticeDatum.root 0))) ((tensorPower v n p).ρ
            (RestrictedUq.F sl2.latticeDatum k v 0 1)) +
        TensorProduct.map ((weylModule v n).ρ (RestrictedUq.F sl2.latticeDatum k v 0 1))
          (LinearMap.id : Module.End k (tensorPower v n p).V) :=
      TensorProduct.ext' fun x y =>
        LusztigRep.tensor_F_one_apply_tmul (weylModule v n) (tensorPower v n p) 0 x y
    rw [h]
    refine (map_add _ _ _).trans ?_
    rw [toMatrix_map, toMatrix_map, ih, toMatrix_weyl_Kinv, toMatrix_weyl_F, fAll_succ_last,
      LinearMap.toMatrix_id, extend_one, one_mul]

/-- The basis of the tensor product of the first `p` sites with the last one given by the labellings
of all the sites. -/
def lastBasis (p : ℕ) : Module.Basis (Fin (p + 1) → Fin (n + 1)) k
    ((tensorPower v n p).V ⊗[k] (weylModule v n).V) :=
  ((tensorBasis v n p).tensorProduct (Pi.basisFun k (Fin (n + 1)))).reindex
    ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin (n + 1)))

/-- The matrix of a tensor product of operators on the first sites and on the last one. -/
theorem toMatrix_map_last (p : ℕ) (f : Module.End k (tensorPower v n p).V)
    (g : Module.End k (weylModule v n).V) :
    LinearMap.toMatrix (lastBasis v n p) (lastBasis v n p) (TensorProduct.map f g) =
      single (Fin.last p) (LinearMap.toMatrix' (g : Module.End k (Fin (n + 1) → k))) *
        extend (LinearMap.toMatrix (tensorBasis v n p) (tensorBasis v n p) f) := by
  ext b a
  rw [single_last_mul_extend_apply, mul_comm]
  have h := congrFun (congrFun (TensorProduct.toMatrix_map (tensorBasis v n p)
    (Pi.basisFun k (Fin (n + 1))) (tensorBasis v n p) (Pi.basisFun k (Fin (n + 1))) f g)
    (Fin.init b, b (Fin.last p))) (Fin.init a, a (Fin.last p))
  rw [Matrix.kroneckerMap_apply, LinearMap.toMatrix_apply] at h
  refine (LinearMap.toMatrix_apply _ _ _ b a).trans (Eq.trans ?_ h)
  unfold lastBasis
  rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  rfl

/-- The product `(v - v⁻¹) ⋯ (v ^ r - v ^ (-r))` is `(v - v⁻¹) ^ r` times the quantum factorial. -/
theorem curlyQFactorial_eq (r : ℕ) :
    curlyQFactorial v r = ((v : k) - ((v⁻¹ : kˣ) : k)) ^ r * qFactorial v r := by
  induction r with
  | zero => simp [curlyQFactorial]
  | succ r ih =>
    have h := sub_inv_mul_qInt v ((r : ℤ) + 1)
    have h' : curlyQFactorial v (r + 1) = curlyQFactorial v r *
      (((v ^ (r + 1) : kˣ) : k) - (((v ^ (r + 1))⁻¹ : kˣ) : k)) := Finset.prod_range_succ _ r
    rw [h', ih, qFactorial_succ]
    have h1 : v ^ ((r : ℤ) + 1) = v ^ (r + 1) := by exact_mod_cast zpow_natCast v (r + 1)
    rw [zpow_neg, h1] at h
    rw [← h]
    ring

/-- **The quasi-`R`-matrix between a block of strands and the last one.** Let `V` be the Weyl module
of highest weight `n` of quantum `SL₂` at a unit `v` of a field, which may be a root of unity. The
official quasi-`R`-matrix on the tensor product of `p` copies of `V`, on which `F` acts, with one
more copy, on which `E` acts, is the operator of the proofs on `p + 1` sites. -/
theorem toMatrix_quasiR (p : ℕ) :
    LinearMap.toMatrix (lastBasis v n p) (lastBasis v n p)
      (LusztigRep.quasiR (tensorPower v n p) (weylModule v n) [0]) = thetaLastOp v n p := by
  have hd : v ^ sl2.cartan.d 0 = v := pow_one v
  have hE : ∀ r, n < r → (weylModule v n).ρ (RestrictedUq.E sl2.latticeDatum k v 0 r) = 0 :=
    fun r hr => LinearMap.toMatrix'.injective (by
      rw [toMatrix_weyl_E, Sl2Weyl.EDiv_eq_zero_of_lt v n hr, map_zero])
  rw [LusztigRep.quasiR_rankOne, hd, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))
    fun r hr => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 fun h => hr (by
      change _ • (_ ⊗ₜ[k] _) = 0
      rw [hE r h, TensorProduct.tmul_zero, smul_zero])))), map_sum, map_sum]
  unfold thetaLastOp
  refine Finset.sum_congr rfl fun r _ => ?_
  have hF : fAll v n p ^ r = qFactorial v r • LinearMap.toMatrix (tensorBasis v n p)
      (tensorBasis v n p) ((tensorPower v n p).ρ (RestrictedUq.F sl2.latticeDatum k v 0 r)) := by
    have h := RestrictedUq.F_one_pow sl2.latticeDatum k v 0 r
    rw [hd] at h
    rw [← toMatrix_tensorPower_F, ← map_smul, ← map_smul, ← h, map_pow]
    exact (map_pow (LinearMap.toMatrixAlgEquiv (tensorBasis v n p)) _ r).symm
  have hc : coeff v r * (qFactorial v r * qFactorial v r) =
      (-1) ^ r * ((v ^ (-(r.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial v r := by
    rw [curlyQFactorial_eq, coeff, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    by_cases h : qFactorial v r = 0
    · rw [h, mul_zero, mul_zero, mul_zero, mul_zero]
    · field_simp
  rw [map_smul, map_smul, Module.endTensorEndAlgHom_apply, single_last_pow, extend_pow, hF,
    Sl2Weyl.E_pow, single_smul, extend_smul, smul_mul_smul_comm, smul_smul, hc]
  refine congrArg _ ((toMatrix_map_last v n p _ _).trans ?_)
  rw [toMatrix_weyl_E]

end Published2.Links.SlTwoQuasiR
