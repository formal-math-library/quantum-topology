import Canon.Lemmas.DerivedGeometry.DeRhamLine.Taylor
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Derivation.Basic

/-!
# Taylor transport respects products

If operators obey the Leibniz rule for a pairing, their Taylor transports by a nilpotent `e`
respect that pairing. Hence the transport of a derivation is a homomorphism of algebras, and the
transport of a connection on a module is semilinear over it. On a torsor this is the passage from a
connection to the identifications of the fibres at infinitely close points.

## Main results

* `DerivedGeometry.DeRhamLine.taylor_pairing`: transport respects a pairing.
* `DerivedGeometry.DeRhamLine.exists_algHom_eq_taylor`: transport of a derivation along a
  homomorphism of algebras is a homomorphism of algebras.
-/

open Finset
open scoped TensorProduct

namespace DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [CommRing k] {M N P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P] {dM : Module.End k M} {dN : Module.End k N}
  {dP : Module.End k P} {μ : M →ₗ[k] N →ₗ[k] P}

/-- The iterated Leibniz rule. -/
theorem pow_apply_pairing (hd : ∀ m n, dP (μ m n) = μ (dM m) n + μ m (dN n)) (i : ℕ) (m : M)
    (n : N) : (dP ^ i) (μ m n) =
      ∑ j ∈ range (i + 1), i.choose j • μ ((dM ^ j) m) ((dN ^ (i - j)) n) := by
  let a : Module.End k (M ⊗[k] N) := LinearMap.rTensor N dM
  let b : Module.End k (M ⊗[k] N) := LinearMap.lTensor M dN
  have hab : Commute a b := (LinearMap.rTensor_comp_lTensor _ dM dN).trans
    (LinearMap.lTensor_comp_rTensor _ dM dN).symm
  have hint : dP ∘ₗ TensorProduct.lift μ = TensorProduct.lift μ ∘ₗ (a + b) :=
    TensorProduct.ext' fun x y => by simp [a, b, hd]
  have hpow : (dP ^ i) ∘ₗ TensorProduct.lift μ = TensorProduct.lift μ ∘ₗ ((a + b) ^ i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
        hint, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
  have := LinearMap.congr_fun hpow (m ⊗ₜ n)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.lift.tmul, hab.add_pow i] at this
  rw [this, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← nsmul_eq_mul', LinearMap.smul_apply, map_nsmul, Module.End.mul_apply,
    LinearMap.rTensor_pow, LinearMap.lTensor_pow, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lift.tmul]

variable {A : Type v} [CommRing A] [Algebra ℚ A] [Algebra k A]
variable {QM QN QP : Type*} [AddCommGroup QM] [Module k QM] [Module A QM] [IsScalarTower k A QM]
  [AddCommGroup QN] [Module k QN] [Module A QN] [IsScalarTower k A QN] [AddCommGroup QP]
  [Module k QP] [Module A QP] [IsScalarTower k A QP]

/-- Taylor transport respects a pairing for which the operators obey the Leibniz rule. -/
theorem taylor_pairing (hd : ∀ m n, dP (μ m n) = μ (dM m) n + μ m (dN n)) {e : A}
    (he : IsNilpotent e) {ψM : M →ₗ[k] QM} {ψN : N →ₗ[k] QN} {ψP : P →ₗ[k] QP}
    (B : QM →ₗ[A] QN →ₗ[A] QP) (hψ : ∀ m n, ψP (μ m n) = B (ψM m) (ψN n)) (m : M) (n : N) :
    taylor dP e ψP (μ m n) = B (taylor dM e ψM m) (taylor dN e ψN n) := by
  obtain ⟨p, hp⟩ := he
  let F : ℕ → ℕ → QP := fun i j =>
    (dividedPow e i * dividedPow e j) • B (ψM ((dM ^ i) m)) (ψN ((dN ^ j) n))
  have hF : ∀ i j, p ≤ i ∨ p ≤ j → F i j = 0 := fun i j h => by
    rcases h with h | h <;> simp [F, dividedPow_eq_zero hp h]
  have hterm : ∀ i, dividedPow e i • ψP ((dP ^ i) (μ m n)) =
      ∑ j ∈ range (i + 1), F j (i - j) := fun i => by
    rw [pow_apply_pairing hd, map_sum, smul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [map_nsmul, hψ, ← Nat.cast_smul_eq_nsmul A, smul_smul]
    congr 1
    have h : algebraMap ℚ A (i.factorial : ℚ)⁻¹ * (i.choose j : A) =
        algebraMap ℚ A (j.factorial : ℚ)⁻¹ * algebraMap ℚ A ((i - j).factorial : ℚ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
      congr 1
      have h₁ : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
      have h₂ : ((i - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (i - j).factorial_ne_zero
      have h₃ : (i.choose j : ℚ) * j.factorial * (i - j).factorial = i.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
      field_simp
      linear_combination h₃
    calc dividedPow e i * (i.choose j : A)
        = (algebraMap ℚ A (i.factorial : ℚ)⁻¹ * (i.choose j : A)) * (e ^ j * e ^ (i - j)) := by
          rw [← pow_add, Nat.add_sub_cancel' hji, dividedPow]; ring
      _ = _ := by rw [h, dividedPow, dividedPow]; ring
  rw [taylor_apply dP (pow_eq_zero_of_le (Nat.le_add_right p p) hp) ψP, taylor_apply dM hp,
    taylor_apply dN hp]
  simp only [hterm, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_sum,
    smul_smul]
  rw [sum_range_diag_flip (p + p) F, sum_comm]
  refine Eq.symm ?_
  refine sum_subset_zero_on_sdiff (range_subset_range.2 (Nat.le_add_right p p)) ?_ ?_
  · intro i hi
    refine sum_eq_zero fun j _ => hF i j (Or.inl ?_)
    simpa using (mem_sdiff.1 hi).2
  · intro i hi
    refine sum_subset_zero_on_sdiff (range_subset_range.2 ?_) ?_ ?_
    · have := mem_range.1 hi
      omega
    · intro j hj
      exact hF i j (Or.inr (by simpa using (mem_sdiff.1 hj).2))
    · intro j _
      exact congrArg (· • _) (mul_comm _ _)

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The transport of a derivation by a nilpotent along a homomorphism of algebras is a
homomorphism of algebras. -/
theorem exists_algHom_eq_taylor (D : Derivation k B B) (f : B →ₐ[k] A) {e : A}
    (he : IsNilpotent e) : ∃ g : B →ₐ[k] A,
      ∀ b, g b = taylor (D : B →ₗ[k] B) e f.toLinearMap b := by
  have hmul : ∀ a b, taylor (D : B →ₗ[k] B) e f.toLinearMap (a * b) =
      taylor (D : B →ₗ[k] B) e f.toLinearMap a * taylor (D : B →ₗ[k] B) e f.toLinearMap b :=
    taylor_pairing (μ := LinearMap.mul k B) (fun a b => by simp [mul_comm]; abel) he
      (LinearMap.mul A A) (fun a b => map_mul f a b)
  have hone : taylor (D : B →ₗ[k] B) e f.toLinearMap 1 = 1 := by
    obtain ⟨p, hp⟩ := he
    rw [taylor_apply _ (pow_eq_zero_of_le p.le_succ hp), sum_range_succ']
    simp [pow_succ]
  exact ⟨AlgHom.ofLinearMap _ hone hmul, fun b => rfl⟩

end DerivedGeometry.DeRhamLine
