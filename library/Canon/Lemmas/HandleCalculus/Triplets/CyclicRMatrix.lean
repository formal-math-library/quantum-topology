/-
The R-matrix of a finite cyclic group at a primitive root of unity.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Hopf.Quasitriangular
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# The R-matrix of `ℤ/N`

For a primitive `N`th root of unity `ω` in a field in which `N` is not zero, the element
`N⁻¹ ∑ ω^(a b) [a] ⊗ [b]` of two copies of the algebra of `ℤ/N` is a universal R-matrix, and the
third pairing of its triplet takes the value `ω^(-p q)` at the characters `[a] ↦ ω^(p a)` and
`[a] ↦ ω^(q a)`.
-/

noncomputable section

open TensorProduct Coalgebra Hopf

namespace HandleCalculus

universe u

variable {k : Type u} [Field k] {N : ℕ} [NeZero N]

/-- The element `[a]` of the algebra of `ℤ/N`. -/
abbrev cyclicElt (k : Type u) [Field k] {N : ℕ} (a : ZMod N) :
    MonoidAlgebra k (Multiplicative (ZMod N)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd a) 1

/-- The R-matrix of `ℤ/N` of an additive character `ψ`: `N⁻¹ ∑ ψ(a b) [a] ⊗ [b]`. -/
def cyclicRMatrix (ψ : AddChar (ZMod N) k) :
    MonoidAlgebra k (Multiplicative (ZMod N)) ⊗[k] MonoidAlgebra k (Multiplicative (ZMod N)) :=
  (N : k)⁻¹ • ∑ a : ZMod N, ∑ b : ZMod N, ψ (a * b) • (cyclicElt k a ⊗ₜ[k] cyclicElt k b)

omit [NeZero N] in
/-- Products of the elements `[a]`. -/
theorem single_ofAdd_mul (a b : ZMod N) : cyclicElt k a * cyclicElt k b = cyclicElt k (a + b) := by
  rw [cyclicElt, cyclicElt, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]

/-- The values of a primitive character summed along a multiple. -/
theorem sum_addChar_mul {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive) (b : ZMod N) :
    ∑ x : ZMod N, ψ (x * b) = if b = 0 then (N : k) else 0 := by
  rw [AddChar.sum_mulShift b hψ, ZMod.card]
  split <;> simp

section Sums

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- The four-fold sum of the first hexagon collapses to the diagonal. -/
theorem sum_hexagon {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive)
    (F : ZMod N → ZMod N → ZMod N → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, (ψ (a * b) * ψ (c * d)) • F a c (b + d) =
      (N : k) • ∑ a, ∑ m, ψ (a * m) • F a a m := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  calc ∑ b, ∑ c, ∑ d, (ψ (a * b) * ψ (c * d)) • F a c (b + d)
      = ∑ b, ∑ c, ∑ m, (ψ (b * (a - c)) * ψ (c * m)) • F a c m := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun d => ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Equiv.coe_addLeft]
        exact congrArg (fun x : ZMod N => ψ x • F a c (b + d)) (by ring)
    _ = ∑ c, ∑ m, ((∑ b, ψ (b * (a - c))) * ψ (c * m)) • F a c m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul, Finset.sum_smul]
    _ = ∑ m, (N : k) • ψ (a * m) • F a a m := by
        rw [Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)]
        · simp [smul_smul]
        · refine Finset.sum_eq_zero fun m _ => ?_
          rw [sum_addChar_mul hψ, if_neg (sub_ne_zero.2 hc.symm), zero_mul, zero_smul]

/-- The four-fold sum of the two characters collapses to the origin. -/
theorem sum_inverse {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive) (E : ZMod N → ZMod N → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, (ψ (a * b) * ψ (-(c * d))) • E (a + c) (b + d) =
      ((N : k) * N) • E 0 0 := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, (ψ (a * b) * ψ (-(c * d))) • E (a + c) (b + d)
      = ∑ a, ∑ b, ∑ m, ∑ n, (ψ (a * n) * ψ (b * m) * ψ (-(m * n))) • E m n := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun c => ?_
        refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun d => ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          Equiv.coe_addLeft, Equiv.coe_addLeft]
        exact congrArg (fun x : ZMod N => ψ x • E (a + c) (b + d)) (by ring)
    _ = ∑ m, ∑ n, ((∑ a, ψ (a * n)) * (∑ b, ψ (b * m)) * ψ (-(m * n))) • E m n := by
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        refine (Finset.sum_comm_cycle).trans (Finset.sum_congr rfl fun m _ => ?_)
        exact Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun n _ => Finset.sum_comm)
    _ = ((N : k) * N) • E 0 0 := by
        rw [Finset.sum_eq_single (0 : ZMod N)
            (fun m _ hm => Finset.sum_eq_zero fun n _ => ?_) (by simp),
          Finset.sum_eq_single (0 : ZMod N) (fun n _ hn => ?_) (by simp)]
        · simp
        · rw [sum_addChar_mul hψ, if_neg hn, zero_mul, zero_mul, zero_smul]
        · rw [sum_addChar_mul hψ m, if_neg hm, mul_zero, zero_mul, zero_smul]

end Sums

/-- The product of two normalised double sums. -/
theorem smul_sum_mul_smul_sum {B : Type*} [Ring B] [Algebra k B] (s : k)
    (c c' : ZMod N → ZMod N → k) (E E' : ZMod N → ZMod N → B) :
    (s • ∑ a, ∑ b, c a b • E a b) * (s • ∑ a, ∑ b, c' a b • E' a b) =
      (s * s) • ∑ a, ∑ b, ∑ x, ∑ y, (c a b * c' x y) • (E a b * E' x y) := by
  rw [smul_mul_smul_comm, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => smul_mul_smul_comm _ _ _ _

/-- The R-matrix of `ℤ/N` at a primitive character is universal. -/
theorem isUniversalRMatrix_cyclicRMatrix {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive)
    (hN : (N : k) ≠ 0) : IsUniversalRMatrix k (cyclicRMatrix ψ) := by
  have hg : ∀ a : ZMod N, comul (R := k) (cyclicElt k a) = cyclicElt k a ⊗ₜ[k] cyclicElt k a :=
    fun a => (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self
  have hN' : (N : k)⁻¹ * (N : k)⁻¹ * N = (N : k)⁻¹ := by field_simp
  refine ⟨IsUnit.of_mul_eq_one (cyclicRMatrix ψ⁻¹) ?_,
    fun x => by rw [Coalgebra.comm_comul, mul_comm], ?_, ?_⟩
  · rw [cyclicRMatrix, cyclicRMatrix, smul_sum_mul_smul_sum]
    simp only [AddChar.inv_apply, Algebra.TensorProduct.tmul_mul_tmul, single_ofAdd_mul]
    rw [sum_inverse hψ (fun a b => cyclicElt k a ⊗ₜ[k] cyclicElt k b), smul_smul,
      show (N : k)⁻¹ * (N : k)⁻¹ * (N * N) = 1 by field_simp, one_smul, cyclicElt, ofAdd_zero]
    rfl
  · simp only [cyclicRMatrix, map_smul, map_sum]
    refine Eq.trans ?_ (smul_sum_mul_smul_sum _ (fun a b => ψ (a * b)) (fun a b => ψ (a * b))
      _ _).symm
    simp only [LinearMap.rTensor_tmul, hg, leg13, leg23,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, single_ofAdd_mul]
    rw [sum_hexagon hψ (fun a c m => (cyclicElt k a ⊗ₜ[k] cyclicElt k c) ⊗ₜ[k] cyclicElt k m),
      smul_smul, hN']
  · simp only [cyclicRMatrix, map_smul, map_sum]
    refine Eq.trans ?_ (smul_sum_mul_smul_sum _ (fun a b => ψ (a * b)) (fun a b => ψ (a * b))
      _ _).symm
    simp only [LinearMap.lTensor_tmul, hg, leg13, leg12,
      TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, single_ofAdd_mul]
    have h := sum_hexagon hψ (fun b d m => (cyclicElt k m ⊗ₜ[k] cyclicElt k d) ⊗ₜ[k] cyclicElt k b)
    rw [Finset.sum_comm]
    conv_rhs =>
      arg 2
      rw [Finset.sum_comm]
      arg 2; ext b; arg 2; ext a
      rw [Finset.sum_comm]
    simp only [mul_comm (_ : ZMod N) _] at h ⊢
    rw [h, smul_smul, hN']

/-- The third pairing of the triplet of an R-matrix is the R-matrix on the two forms. -/
theorem pairCA_quasitriangular {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) (p q : Dual k H) :
    (quasitriangularTriplet hR).pairCA p q = Dual.dualDistrib k H (q ⊗ₜ p) R := by
  change Dual.linearEquiv k H p (evalFst k H R q) = _
  clear hR
  induction R with
  | zero => simp [evalFst_zero]
  | tmul a b => simp
  | add a b ha hb => rw [evalFst_add, map_add, map_add, ha, hb]

/-- The triplet of the R-matrix of `ℤ/N` takes the value `ψ(-p q)` at the characters
`[a] ↦ ψ(p a)` and `[a] ↦ ψ(q a)`. -/
theorem pairCA_cyclicRMatrix {ψ : AddChar (ZMod N) k} (hψ : ψ.IsPrimitive) (hN : (N : k) ≠ 0)
    (p q : ZMod N) :
    (quasitriangularTriplet (isUniversalRMatrix_cyclicRMatrix hψ hN)).pairCA
        ((Dual.linearEquiv k _).symm ((MonoidAlgebra.basis _ k).constr k
          fun g : Multiplicative (ZMod N) => ψ (p * g.toAdd)))
        ((Dual.linearEquiv k _).symm ((MonoidAlgebra.basis _ k).constr k
          fun g : Multiplicative (ZMod N) => ψ (q * g.toAdd))) = ψ (-(p * q)) := by
  have v : ∀ (F : Multiplicative (ZMod N) → k) (a : ZMod N),
      (MonoidAlgebra.basis _ k).constr k F (cyclicElt k a) = F (Multiplicative.ofAdd a) := fun F a => by
    rw [cyclicElt, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  rw [pairCA_quasitriangular]
  simp only [cyclicRMatrix, map_smul, map_sum, Dual.dualDistrib_tmul, Dual.linearEquiv_symm_apply,
    v, toAdd_ofAdd, smul_eq_mul]
  calc (N : k)⁻¹ * ∑ a, ∑ b, ψ (a * b) * (ψ (q * a) * ψ (p * b))
      = (N : k)⁻¹ * ∑ b, ψ (p * b) * ∑ a, ψ (a * (b + q)) := by
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        exact congrArg ψ (by ring)
    _ = ψ (-(p * q)) := by
        simp only [sum_addChar_mul hψ, add_eq_zero_iff_eq_neg, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_neg]
        field_simp

/-- For a primitive `N`th root of unity the cyclic triplet exists, with value `ω^(-p q)`. -/
theorem exists_quasitriangularTriplet_cyclic {ω : k} (hω : IsPrimitiveRoot ω N) :
    ∃ hR : IsUniversalRMatrix k ((N : k)⁻¹ • ∑ a : ZMod N, ∑ b : ZMod N,
        ω ^ (a.val * b.val) • (cyclicElt k a ⊗ₜ[k] cyclicElt k b)),
      ∀ p q : ZMod N, (quasitriangularTriplet hR).pairCA
          ((Dual.linearEquiv k _).symm ((MonoidAlgebra.basis _ k).constr k
            fun g : Multiplicative (ZMod N) => ω ^ (p * g.toAdd).val))
          ((Dual.linearEquiv k _).symm ((MonoidAlgebra.basis _ k).constr k
            fun g : Multiplicative (ZMod N) => ω ^ (q * g.toAdd).val)) =
        ω ^ (-(p * q)).val := by
  let ψ := AddChar.zmodChar N hω.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root N hω
  have hN : (N : k) ≠ 0 := hω.neZero'.ne
  have hp : ∀ a b : ZMod N, ω ^ (a.val * b.val) = ψ (a * b) := fun a b => by
    rw [AddChar.zmodChar_apply, ZMod.val_mul, ← pow_eq_pow_mod _ hω.pow_eq_one]
  have heq : ((N : k)⁻¹ • ∑ a : ZMod N, ∑ b : ZMod N,
      ω ^ (a.val * b.val) • (cyclicElt k a ⊗ₜ[k] cyclicElt k b)) =
        cyclicRMatrix ψ := by
    simp only [cyclicRMatrix, hp]
  refine ⟨heq ▸ isUniversalRMatrix_cyclicRMatrix hψ hN, fun p q => ?_⟩
  have hv : ∀ a : ZMod N, ω ^ a.val = ψ a := fun a => (AddChar.zmodChar_apply _ a).symm
  simp only [hv]
  rw [pairCA_quasitriangular, heq,
    ← pairCA_quasitriangular (isUniversalRMatrix_cyclicRMatrix hψ hN)]
  exact pairCA_cyclicRMatrix hψ hN p q

end HandleCalculus
