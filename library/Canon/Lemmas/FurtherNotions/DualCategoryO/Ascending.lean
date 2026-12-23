/-
Modules over the Borel algebra of quantum affine sl(2) with weights growing from 1.
-/
import Canon.Lemmas.FurtherTheory.QuantumAffine.NodeZeroSlTwo
import Canon.Lemmas.GarsideBaxter.Examples.PrefundamentalSlTwo
import Canon.Lemmas.GarsideBaxter.Prefundamental.Duality

/-!
# Ascending modules for `sl(2)`

Let a module over the Borel algebra have a basis `v_j`, `j ≥ 0`, with `k v_j = q^{2j} v_j`.  It is
not in category `O`, and `φ^+_1` acts on `v_0` as a multiple of `e_0 e_1`.

## Main statements

* `FurtherNotions.Ascending.not_isCategoryO`.
* `FurtherNotions.Ascending.phi_one_eq`: the element `φ^+_1` in terms of `e_0`, `e_1` and `k`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.Ascending

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q)

/-- The simple root of `sl(2)` is `q²`. -/
theorem simpleRoot_value :
    Borel.weightCharacter slTwo q (fun j => slTwo.cartan j 0) 0 = q ^ 2 := by
  rw [Borel.weightCharacter, FurtherTheory.SlTwoNode.qPow_eq, slTwo.cartan_diag]
  rfl

include hq in
/-- The powers of `q²` leave a finite set of weights. -/
theorem exists_forall_ne (S : Finset (Fin 1 → ℂˣ)) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ ω ∈ S, ω 0 ≠ q ^ (2 * m) := by
  have hfin : {m : ℕ | ∃ ω ∈ S, ω 0 = q ^ (2 * m)}.Finite :=
    Set.Finite.of_injOn (t := (S : Set (Fin 1 → ℂˣ)).image fun ω => ω 0) (f := fun m => q ^ (2 * m))
      (fun m ⟨ω, hω, h⟩ => ⟨ω, hω, h⟩) (fun m _ n _ h => by
        have := injective_pow_iff_not_isOfFinOrder.2 hq h
        omega) (S.finite_toSet.image _)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact ⟨N + 1, fun m hm ω hω h => by have := hN ⟨ω, hω, h⟩; omega⟩

section phi

variable (h0 : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q)

omit h0 in
/-- The element `x^-_1` is `e_0 k`. -/
theorem xMinus_one_eq : toLoop slTwo q (x slTwo q (-1) 0 1) =
    toLoop slTwo q (eZero slTwo q [] 0) * toLoop slTwo q (k slTwo q 1 0) := by
  rw [eZero_slTwo, map_mul, mul_assoc, FurtherTheory.SlTwoNode.k_inv_mul_k, mul_one]

include hq in
/-- The element `φ^+_1` in terms of `e_0`, `e_1` and `k`. -/
theorem phi_one_eq (h : toLoop slTwo q (phi slTwo q 1 0 (1 : ℕ)) ∈ borel slTwo q) :
    (⟨_, h⟩ : borel slTwo q) = ((q : ℂ) - (q⁻¹ : ℂˣ)) •
      (Borel.e slTwo q 0 * ((⟨_, h0⟩ : borel slTwo q) * Borel.k slTwo q 1 0) -
        (⟨_, h0⟩ : borel slTwo q) * Borel.k slTwo q 1 0 * Borel.e slTwo q 0) := by
  have hqq : qPow slTwo q 0 = q := FurtherTheory.SlTwoNode.qPow_eq
  have h1 := GarsideBaxter.SlTwo.toLoop_phi_succ (q := q)
    (by rw [hqq]; exact FurtherTheory.SlTwoNode.sub_inv_ne_zero hq) 0
  rw [hqq, zero_add, show ((1 : ℕ) : ℤ) = 1 from rfl, xMinus_one_eq] at h1
  exact Subtype.ext h1

/-- `k e_0 = q⁻² e_0 k`. -/
theorem k_mul_eZero : Borel.k slTwo q 1 0 * (⟨_, h0⟩ : borel slTwo q) =
    ((q ^ (-2 : ℤ) : ℂˣ) : ℂ) • ((⟨_, h0⟩ : borel slTwo q) * Borel.k slTwo q 1 0) := by
  refine Subtype.ext ?_
  change toLoop slTwo q (k slTwo q 1 0) * toLoop slTwo q (eZero slTwo q [] 0) =
    _ • (toLoop slTwo q (eZero slTwo q [] 0) * toLoop slTwo q (k slTwo q 1 0))
  rw [← xMinus_one_eq, eZero_slTwo, map_mul, ← mul_assoc, FurtherTheory.SlTwoNode.k_mul_current,
    smul_mul_assoc, mul_assoc, FurtherTheory.SlTwoNode.k_mul_k_inv, mul_one]
  rfl

omit h0 in
/-- The element `φ^+_0` is `k`. -/
theorem phi_zero_eq (h : toLoop slTwo q (phi slTwo q 1 0 (0 : ℕ)) ∈ borel slTwo q) :
    (⟨_, h⟩ : borel slTwo q) = Borel.k slTwo q 1 0 :=
  Subtype.ext (congrArg (toLoop slTwo q) (phi_zero 1 0))

variable {D V : ModuleCat.{0} (borel slTwo q)}

omit h0 in
/-- A vector fixed by `k` is fixed by `k⁻¹`. -/
theorem k_neg_smul {v : V} (hv : Borel.k slTwo q 1 0 • v = v) : Borel.k slTwo q (-1) 0 • v = v := by
  nth_rw 1 [← hv]
  rw [← mul_smul, show Borel.k slTwo q (-1) 0 * Borel.k slTwo q 1 0 = 1 by
    simpa using GarsideBaxter.Borel.borel_k_mul_k_neg (C := slTwo) (q := q) (-1) 0, one_smul]

include hq in
/-- The action of `φ^+_1` on a highest vector `u` of weight `1` of a graded dual and on a vector `v`
of weight `1`. -/
theorem phi_one_pairing {φ : D →ₗ[ℂ] Dual ℂ V}
    (he : ∀ u v, φ (Borel.e slTwo q 0 • u) v =
      -φ u (Borel.e slTwo q 0 • Borel.k slTwo q (-1) 0 • v))
    (hF : ∀ u v, φ ((⟨_, h0⟩ : borel slTwo q) • u) v =
      -φ u ((⟨_, h0⟩ : borel slTwo q) • Borel.k slTwo q 1 0 • v))
    {u : D} {v : V} (hu : Borel.e slTwo q 0 • u = 0) (hku : Borel.k slTwo q 1 0 • u = u)
    (hkv : Borel.k slTwo q 1 0 • v = v)
    (h : toLoop slTwo q (phi slTwo q 1 0 (1 : ℕ)) ∈ borel slTwo q) :
    φ ((⟨_, h⟩ : borel slTwo q) • u) v = -φ u ((⟨_, h⟩ : borel slTwo q) • v) := by
  have h1 : ∀ x : V, φ u (Borel.e slTwo q 0 • x) = 0 := fun x => by
    have h2 := he u (Borel.k slTwo q 1 0 • x)
    rw [hu, map_zero, LinearMap.zero_apply, ← mul_smul (Borel.k slTwo q (-1) 0),
      show Borel.k slTwo q (-1) 0 * Borel.k slTwo q 1 0 = 1 by
        simpa using GarsideBaxter.Borel.borel_k_mul_k_neg (C := slTwo) (q := q) (-1) 0, one_smul,
      eq_comm, neg_eq_zero] at h2
    exact h2
  rw [phi_one_eq hq h0 h]
  generalize (q : ℂ) - (q⁻¹ : ℂˣ) = c
  rw [smul_assoc c _ u, smul_assoc c _ v, φ.map_smul, (φ u).map_smul, LinearMap.smul_apply]
  simp only [sub_smul, mul_smul, map_sub, hu, hku, hkv, smul_zero, sub_zero, he,
    k_neg_smul hkv, hF, h1, zero_sub, neg_neg, smul_neg]

end phi

variable {V : ModuleCat.{0} (borel slTwo q)} {v : Basis ℕ ℂ V}
  (hv : ∀ j, Borel.k slTwo q 1 0 • v j = (q : ℂ) ^ (2 * j) • v j)
include hv

/-- The basis consists of weight vectors. -/
theorem mem_weightSpace (j : ℕ) : v j ∈ Borel.weightSpace slTwo q V fun _ => q ^ (2 * j) :=
  GarsideBaxter.Borel.mem_weightSpace_iff.2 fun i => by
    rw [Fin.eq_zero i, hv, Units.val_pow_eq_pow_val]

include hq in
/-- The module is not in category `O`. -/
theorem not_isCategoryO : ¬ Borel.IsCategoryO slTwo q V := by
  rintro ⟨-, -, S, hS⟩
  obtain ⟨N, hN⟩ := exists_forall_ne hq S
  obtain ⟨top, htop, n, hn⟩ :=
    hS _ ((Submodule.ne_bot_iff _).2 ⟨_, mem_weightSpace hv N, v.ne_zero N⟩)
  refine hN (N + n 0) (Nat.le_add_right _ _) top htop ?_
  have h := congrFun hn 0
  simp only [Pi.mul_apply, Fin.prod_univ_one, Pi.inv_apply, Pi.pow_apply, simpleRoot_value,
    eq_mul_inv_iff_mul_eq] at h
  rw [← h, mul_add, pow_add, pow_mul q 2 (n 0)]

include hq in
/-- A vector of weight `1` of a graded dual does not vanish on `v_0`. -/
theorem apply_zero_ne {D : ModuleCat.{0} (borel slTwo q)} {φ : D →ₗ[ℂ] Dual ℂ V}
    (hφ : Function.Injective φ)
    (hk : ∀ u w, φ (Borel.k slTwo q (-1) 0 • u) w = φ u (Borel.k slTwo q 1 0 • w)) {u : D}
    (hu : u ≠ 0) (hku : Borel.k slTwo q 1 0 • u = u) : φ u (v 0) ≠ 0 := fun h => by
  refine hu (hφ (v.ext fun j => ?_))
  rw [map_zero, LinearMap.zero_apply]
  obtain rfl | hj := eq_or_ne j 0
  · exact h
  have h1 := hk u (v j)
  rw [k_neg_smul hku, hv, map_smul, smul_eq_mul] at h1
  refine (mul_left_eq_self₀.1 h1.symm).resolve_left fun h2 => hq ?_
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * j, by omega, Units.ext (by simpa using h2)⟩

end FurtherNotions.Ascending
