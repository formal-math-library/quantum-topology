/-
The positive prefundamental module of the category O* of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.Bilateral

/-!
# The module `R^+_{1,1}` for `sl(2)`

The quotient of the bilateral module by `L^+_{1,1}` has a basis `v_j`, `j ≥ 0`, with
`k v_j = q^{2j} v_j` and `e_1 v_j = q^{2j} v_{j+1}`: it is `R^+_{1,1}`.

## Main statements

* `FurtherNotions.TransferMatrix.exists_ascendingRep`: the module.
* `FurtherNotions.TransferMatrix.exists_ascending_map`: the map from the bilateral module.
* `FurtherNotions.TransferMatrix.phi_one_smul`: `φ^+_{1,1}` acts on `v_j` by `-q^{2j}`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.CartanDatum (slTwo)

namespace FurtherNotions.TransferMatrix

variable {q : ℂˣ} {e₀ : borel slTwo q} {f₀ : QuantumLoop slTwo q} (hq : ¬ IsOfFinOrder q)

include hq

/-- The module `R^+_{1,1}`: a basis `v_j`, `j ≥ 0`, with `k v_j = q^{2j} v_j` and
`e_1 v_j = q^{2j} v_{j+1}`. -/
theorem exists_ascendingRep (hp : IsNodeZeroPair slTwo q e₀ f₀) :
    ∃ φ : borel slTwo q →ₐ[ℂ] Module.End ℂ (ℕ →₀ ℂ), ∀ j : ℕ,
      (∀ s : ℤˣ, φ (Borel.k _ q s 0) (Finsupp.single j 1) =
        ((q ^ (2 * s * (j : ℤ)) : ℂˣ) : ℂ) • Finsupp.single j 1) ∧
      φ (Borel.e _ q 0) (Finsupp.single j 1) = (q : ℂ) ^ (2 * j) • Finsupp.single (j + 1) 1 ∧
      φ e₀ (Finsupp.single j 1) =
        ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * j))⁻¹ * stepValue q (j - 1)) • Finsupp.single (j - 1) 1 := by
  have h0 : stepValue q (-1) = 0 := by simp [stepValue]
  have h1 := q.ne_zero
  refine exists_ladderRep hq hp (fun j : ℕ => (j : ℤ)) (· + 1) (· - 1) _ _
    (fun j => ⟨by push_cast; rfl, rfl⟩) (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · obtain _ | j := j
    · left; simp [h0]
    · right; simp
  · push_cast
    rw [add_sub_cancel_right, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add]
    field_simp
  · obtain _ | j := j
    · simp [h0]
    · push_cast
      rw [add_sub_cancel_right, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add]
      field_simp

omit hq in
/-- The eigenvalues vanish at height `-1` only. -/
theorem stepValue_ne_zero (hq : ¬ IsOfFinOrder q) {n : ℤ} (hn : n ≠ -1) : stepValue q n ≠ 0 := by
  have h1 : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := FurtherTheory.SlTwoNode.sub_inv_ne_zero hq
  refine div_ne_zero (sub_ne_zero.2 fun h => hn ?_) (pow_ne_zero 2 h1)
  have h2 := Units.ext h
  have h3 : q ^ (1 : ℤ) = q ^ (-1 - 2 * n) := (zpow_one q).trans h2
  have := injective_zpow_iff_not_isOfFinOrder.2 hq h3
  omega

/-- The bilateral module maps onto `R^+_{1,1}`. -/
theorem exists_ascending_map {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel slTwo q) V] [IsScalarTower ℂ (borel slTwo q) V]
    [AddCommGroup V'] [Module ℂ V'] [Module (borel slTwo q) V']
    [IsScalarTower ℂ (borel slTwo q) V'] (b : Basis ℤ ℂ V)
    (hbe : ∀ j, Borel.e slTwo q 0 • b j =
      (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • b (j + 1))
    (hbf : ∀ j, e₀ • b j = ((q : ℂ) ^ 2) • b (j - 1)) (v : Basis ℕ ℂ V')
    (hve : ∀ j, Borel.e slTwo q 0 • v j = (q : ℂ) ^ (2 * j) • v (j + 1))
    (hvf : ∀ j : ℕ, e₀ • v j =
      ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * j))⁻¹ * stepValue q (j - 1)) • v (j - 1)) :
    ∃ f : V →ₗ[ℂ] V', Function.Surjective f ∧
      ∀ o x, f (nodeE slTwo q e₀ o • x) = nodeE slTwo q e₀ o • f x := by
  have h0 : stepValue q (-1) = 0 := by simp [stepValue]
  have h1 := q.ne_zero
  set μ : ℕ → ℂ := fun j => Nat.rec 1 (fun j c => (q : ℂ) ^ (2 * j + 2) * c / stepValue q j) j
  have hμ (j : ℕ) : stepValue q j * μ (j + 1) = (q : ℂ) ^ (2 * j + 2) * μ j :=
    mul_div_cancel₀ _ (stepValue_ne_zero hq (by omega))
  have hμ0 (j) : μ j ≠ 0 := by
    induction j with
    | zero => exact one_ne_zero
    | succ j ih => exact right_ne_zero_of_mul ((hμ j).trans_ne (mul_ne_zero (pow_ne_zero _ h1) ih))
  set f : V →ₗ[ℂ] V' := b.constr ℂ fun j => if 0 ≤ j then μ j.toNat • v j.toNat else 0 with hf
  have hfn (j : ℕ) : f (b j) = μ j • v j := by simp [hf]
  have hfneg {j : ℤ} (hj : j < 0) : f (b j) = 0 := by simp [hf, hj]
  refine ⟨f, LinearMap.range_eq_top.1 (top_unique (v.span_eq.ge.trans (Submodule.span_le.2 ?_))),
    fun o x => ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨(μ j)⁻¹ • b j, by rw [map_smul, hfn, smul_smul, inv_mul_cancel₀ (hμ0 j), one_smul]⟩
  · suffices h : f ∘ₗ Algebra.lsmul ℂ ℂ V (nodeE slTwo q e₀ o) =
        Algebra.lsmul ℂ ℂ V' (nodeE slTwo q e₀ o) ∘ₗ f from LinearMap.congr_fun h x
    refine b.ext fun j => ?_
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe]
    obtain _ | i := o
    · rw [nodeE, hbf, map_smul]
      obtain ⟨j, rfl⟩ | hj := (le_or_gt 0 j).imp_left Int.eq_ofNat_of_zero_le
      · rw [hfn, smul_comm, hvf]
        obtain _ | j := j
        · rw [hfneg (by norm_num)]
          simp [h0]
        · push_cast
          rw [add_sub_cancel_right, hfn, smul_smul, smul_smul]
          congr 1
          have h2 : μ (j + 1) * ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * (j + 1)))⁻¹ * stepValue q j) =
              (q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * (j + 1)))⁻¹ * (stepValue q j * μ (j + 1)) := by ring
          rw [h2, hμ, show 2 * (j + 1) = 2 * j + 2 by ring]
          field_simp
      · rw [hfneg hj, hfneg (by omega), smul_zero, smul_zero]
    · rw [nodeE, Fin.eq_zero i, hbe, map_smul]
      obtain ⟨j, rfl⟩ | hj := (le_or_gt 0 j).imp_left Int.eq_ofNat_of_zero_le
      · rw [hfn, smul_comm, hve, show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, hfn,
          smul_smul, smul_smul]
        congr 1
        rw [mul_assoc, hμ, pow_add]
        field_simp
      · obtain rfl | hj' := eq_or_ne j (-1)
        · rw [hfneg hj, h0]; simp
        · rw [hfneg hj, hfneg (by omega), smul_zero, smul_zero]

/-- The action of `φ^+_{1,1}` on `R^+_{1,1}`. -/
theorem phi_one_smul (he₀ : (e₀ : QuantumLoop slTwo q) =
      toLoop _ q (k slTwo q (-1) 0 * x slTwo q (-1) 0 1)) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel slTwo q) V] [IsScalarTower ℂ (borel slTwo q) V]
    (v : Basis ℕ ℂ V)
    (hv : ∀ j, Borel.k slTwo q 1 0 • v j = ((q ^ (2 * (j : ℤ)) : ℂˣ) : ℂ) • v j)
    (hve : ∀ j, Borel.e slTwo q 0 • v j = (q : ℂ) ^ (2 * j) • v (j + 1))
    (hvf : ∀ j : ℕ, e₀ • v j =
      ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * j))⁻¹ * stepValue q (j - 1)) • v (j - 1)) :
    ∃ hφ : toLoop _ q (phi slTwo q 1 0 1) ∈ borel slTwo q, ∀ j,
      (⟨_, hφ⟩ : borel slTwo q) • v j = -(q : ℂ) ^ (2 * j) • v j := by
  have hqq : qPow slTwo q 0 = q := FurtherTheory.SlTwoNode.qPow_eq
  have h1 : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := FurtherTheory.SlTwoNode.sub_inv_ne_zero hq
  set K := Borel.k slTwo q 1 0
  set E := Borel.e slTwo q 0
  have hK : toLoop _ q (x slTwo q (-1) 0 1) = (K * e₀ : borel slTwo q) := by
    rw [Subalgebra.coe_mul, he₀]
    change _ = toLoop _ q (k slTwo q 1 0) * _
    rw [← map_mul, ← mul_assoc, show k slTwo q 1 0 * k slTwo q (-1) 0 = 1 from
      k_mul_k_neg (C := slTwo) (q := q) 1 0, one_mul]
  have hφ : toLoop _ q (phi slTwo q 1 0 1) =
      (((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) • (E * (K * e₀) - K * e₀ * E) : borel slTwo q) := by
    have h := GarsideBaxter.SlTwo.toLoop_phi_succ (q := q) (by rwa [hqq]) 0
    rw [hqq] at h
    refine h.trans ?_
    rw [zero_add, Nat.cast_one, hK]
    rfl
  refine ⟨hφ ▸ Subtype.property _, fun j => ?_⟩
  have h0 := q.ne_zero
  have hkj (j : ℕ) : ((q ^ (2 * (j : ℤ)) : ℂˣ) : ℂ) = (q : ℂ) ^ (2 * j) := by norm_cast
  simp only [hkj] at hv
  have hKv (c : ℂ) (j) : K • c • v j = (c * (q : ℂ) ^ (2 * j)) • v j := by
    rw [smul_comm, hv, smul_smul]
  have hFE : (K * e₀ * E) • v j = ((q : ℂ) ^ (2 * j) * stepValue q j) • v j := by
    rw [mul_smul, mul_smul, hve, smul_comm e₀, hvf]
    push_cast
    rw [add_sub_cancel_right, smul_smul, hKv]
    congr 1
    rw [mul_add, pow_add]
    field_simp
  have hEF : (E * (K * e₀)) • v j =
      (((q : ℂ) ^ 2)⁻¹ * (q : ℂ) ^ (2 * j) * stepValue q (j - 1)) • v j := by
    rw [mul_smul, mul_smul, hvf, hKv, smul_comm, hve]
    obtain _ | j := j
    · simp [stepValue]
    · rw [Nat.add_sub_cancel, smul_smul]
      congr 1
      rw [mul_add, pow_add, mul_one]
      field_simp
  rw [show (⟨toLoop _ q (phi slTwo q 1 0 1), hφ ▸ Subtype.property _⟩ :
    borel slTwo q) = _ from Subtype.ext hφ, smul_assoc, sub_smul (E * (K * e₀)), hFE, hEF,
    ← sub_smul, smul_smul]
  congr 1
  linear_combination (-(q : ℂ) ^ (2 * j)) * stepValue_sub_mul hq j

end FurtherNotions.TransferMatrix
