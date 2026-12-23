/-
The theorem of Larson and Radford: over an algebraically closed field with `CharZero`, semisimple
Hopf algebras of finite dimension are cosemisimple and involutory.
-/
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Hopf.FiniteOrderTrace
import Canon.Lemmas.Hopf.LarsonRadford.FiniteOrder
import Canon.Lemmas.Hopf.LarsonRadford.RegularElement

/-!
# The Larson–Radford theorem

Let `k` be algebraically closed with `CharZero k`, and let `H` be a semisimple Hopf algebra over
`k` of finite dimension, with antipode `S`.

* `Hopf.exists_pow_antipode_sq_eq`: `S²` has finite order. For the group-like `a` with
  `∑ σ(x₁) x₂ = σ(x) a`, `σ` a left integral on `H`, unimodularity gives `y a = a S⁴ y`.
* `Hopf.trace_antipode_sq_ne_zero_of_isSemisimpleRing`: `tr S² ≠ 0`, since `S²` is an
  automorphism of finite order of a semisimple algebra which fixes the counit.
* `Hopf.exists_integralOn_of_isSemisimpleRing`: so `H` is cosemisimple, with a two-sided
  integral of value `1` at `1`; then `S⁴ = id`.
* `Hopf.isInvolutory_of_isSemisimpleRing`: `S² = id`. With the regular element `x`, the
  idempotent `e = x / dim H` is fixed by `S²` and `tr (L_x ∘ S²) = tr S²`, so `tr S²` is a
  multiple of `dim H` by the integer `tr (L_e ∘ S²)`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section NakayamaGroupLike

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A nonzero left integral `σ` on a finite-dimensional Hopf algebra has a group-like element `a`
with `∑ σ(x₁) x₂ = σ(x) a` for all `x`. -/
theorem exists_isGroupLikeElem_evalLeft {σ : H →ₗ[k] k} (hσ0 : σ ≠ 0)
    (hσ : IsLeftIntegralOn k σ) :
    ∃ a : H, IsGroupLikeElem k a ∧ ∀ x : H, evalLeft σ x = σ x • a := by
  obtain ⟨w₀, hw₀⟩ : ∃ w, σ w ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hσ0 (LinearMap.ext hcon)
  obtain ⟨w, hw⟩ : ∃ w, σ w = 1 := ⟨(σ w₀)⁻¹ • w₀, by simp [hw₀]⟩
  have key : ∀ x, evalLeft σ x = σ x • evalLeft σ w := by
    intro x
    refine eq_of_forall_dual_apply_eq (k := k) fun ψ => ?_
    have hint : IsLeftIntegralOn k (toConv σ * toConv ψ).ofConv := by
      rw [isLeftIntegralOn_iff_convMul]
      intro χ
      calc toConv χ * (toConv σ * toConv ψ) = toConv χ * toConv σ * toConv ψ := by rw [mul_assoc]
        _ = χ 1 • (toConv σ * toConv ψ) := by rw [hσ.convMul, smul_mul_assoc]
    obtain ⟨c, hc⟩ := hσ.exists_eq_smul hσ0 hint
    have h : ∀ y, ψ (evalLeft σ y) = c * σ y := by
      intro y
      have h1 := LinearMap.congr_fun hc y
      simp only [LinearMap.smul_apply, smul_eq_mul] at h1
      rw [← h1, evalLeft_eq_sum σ _ _ _ (ℛ k y).eq, map_sum, (ℛ k y).convMul_apply]
      simp
    rw [map_smul, h, h, hw, mul_one, smul_eq_mul, mul_comm]
  refine ⟨evalLeft σ w, ⟨?_, ?_⟩, key⟩
  · rw [evalLeft_eq_sum σ _ _ _ (ℛ k w).eq, map_sum]
    calc ∑ i ∈ (ℛ k w).index, counit (R := k) (σ ((ℛ k w).left i) • (ℛ k w).right i)
        = σ (∑ i ∈ (ℛ k w).index, counit (R := k) ((ℛ k w).right i) • (ℛ k w).left i) := by
          simp [mul_comm]
      _ = 1 := by
          have h := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k w))
          simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h
          rw [h, hw]
  · have h := congrArg ((TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ σ.rTensor (H ⊗[k] H))
      (sum_tmul_tmul_eq (ℛ k w) (fun i => ℛ k ((ℛ k w).left i))
        (fun i => ℛ k ((ℛ k w).right i)))
    simp only [map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul] at h
    have hL : comul (R := k) (evalLeft σ w) = ∑ i ∈ (ℛ k w).index,
        ∑ j ∈ (ℛ k ((ℛ k w).right i)).index, σ ((ℛ k w).left i) •
          ((ℛ k ((ℛ k w).right i)).left j ⊗ₜ[k] (ℛ k ((ℛ k w).right i)).right j) := by
      rw [evalLeft_eq_sum σ _ _ _ (ℛ k w).eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← Finset.smul_sum, (ℛ k ((ℛ k w).right i)).eq]
    rw [hL, ← h]
    have hR : ∀ i ∈ (ℛ k w).index, ∑ j ∈ (ℛ k ((ℛ k w).left i)).index,
        σ ((ℛ k ((ℛ k w).left i)).left j) •
          ((ℛ k ((ℛ k w).left i)).right j ⊗ₜ[k] (ℛ k w).right i) =
        (σ ((ℛ k w).left i) • evalLeft σ w) ⊗ₜ[k] (ℛ k w).right i := by
      intro i _
      rw [← key, evalLeft_eq_sum σ _ _ _ (ℛ k ((ℛ k w).left i)).eq, TensorProduct.sum_tmul]
      simp [TensorProduct.smul_tmul']
    rw [Finset.sum_congr rfl hR]
    simp only [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    rw [← evalLeft_eq_sum σ _ _ _ (ℛ k w).eq]

/-- In a unimodular finite-dimensional Hopf algebra, the group-like `a` of a nonzero left
integral on it satisfies `y * a = a * S⁴ y`. -/
theorem mul_eq_mul_antipode_four {σ : H →ₗ[k] k} (hσ0 : σ ≠ 0) (hσ : IsLeftIntegralOn k σ)
    {a : H} (ha : IsGroupLikeElem k a) (hσa : ∀ x : H, evalLeft σ x = σ x • a) {Λ : H}
    (hΛ0 : Λ ≠ 0) (hΛ : IsLeftIntegral k Λ) (hΛr : IsRightIntegral k Λ) (y : H) :
    y * a = a * antipode k (antipode k (antipode k (antipode k y))) := by
  set φ : H →ₗ[k] k := σ ∘ₗ LinearMap.mulRight k a with hφdef
  have hφ : ∀ z : H, TensorProduct.lid k H (φ.rTensor H (comul z)) = φ z • (1 : H) := by
    intro z
    have h1 : ∑ i ∈ (ℛ k z).index, ((ℛ k z).left i * a) ⊗ₜ[k] ((ℛ k z).right i * a) =
        comul (R := k) (z * a) := by
      rw [Bialgebra.comul_mul, ha.comul_eq_tmul_self, ← (ℛ k z).eq, Finset.sum_mul]
      simp
    have h2 := hσa (z * a)
    rw [evalLeft_eq_sum σ _ _ _ h1] at h2
    rw [← evalLeft_apply, evalLeft_eq_sum φ _ _ _ (ℛ k z).eq]
    refine ha.isUnit.mul_right_cancel ?_
    rw [Finset.sum_mul]
    simpa [hφdef, smul_mul_assoc] using h2
  have hcomm := rightIntegralOn_mul_comm_of_rightIntegral hφ hΛ0 hΛ hΛr
  apply (leftIntegralOn_mulRight_bijective hσ0 hσ).1
  ext x
  change σ (x * (y * a)) = σ (x * (a * antipode k (antipode k (antipode k (antipode k y)))))
  have h1 := hcomm x y
  simp only [hφdef, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc] at h1
  rw [h1, leftIntegralOn_mul_comm_of_rightIntegral hσ hΛ0 hΛ hΛr, mul_assoc]

end NakayamaGroupLike


section SemisimpleCharZero

variable {k H : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The square of the antipode of a finite-dimensional Hopf algebra, as an algebra
automorphism. -/
noncomputable def antipodeSqEquiv {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : H ≃ₐ[k] H :=
  AlgEquiv.ofBijective
    (AlgHom.ofLinearMap (antipode k ∘ₗ antipode k) (by simp) (fun x y => by
      simp [antipode_antipode_mul]))
    ((antipode_bijective k H).comp (antipode_bijective k H))

omit [CharZero k] [IsAlgClosed k] in
/-- The square of the antipode of a semisimple finite-dimensional Hopf algebra has finite
order. -/
theorem exists_pow_antipode_sq_eq :
    ∃ M : ℕ, 0 < M ∧ ∀ x : H, (fun y => antipode k (antipode k y))^[M] x = x := by
  obtain ⟨Λ, hl, hr, hε⟩ := exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    simp at hε
  obtain ⟨σ, hσ0, hσ⟩ := exists_isLeftIntegralOn_ne_zero k H
  obtain ⟨a, ha, hσa⟩ := exists_isGroupLikeElem_evalLeft hσ0 hσ
  obtain ⟨m, hm, ham⟩ := exists_pow_eq_one_of_isGroupLikeElem ha
  set θ : H → H := fun y => antipode k (antipode k y) with hθ
  have h4 : ∀ y, θ (θ y) = antipode k a * y * a := by
    intro y
    rw [mul_assoc, mul_eq_mul_antipode_four hσ0 hσ ha hσa hΛ0 hl hr y, ← mul_assoc,
      ha.antipode_mul_cancel, one_mul]
  have hiter : ∀ j y, θ^[2 * j] y = antipode k a ^ j * y * a ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro y
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h4,
        pow_succ', pow_succ]
      simp only [mul_assoc]
  refine ⟨2 * m, by omega, fun x => ?_⟩
  have hc : Commute (antipode k a) a := by
    rw [Commute, SemiconjBy, ha.antipode_mul_cancel, ha.mul_antipode_cancel]
  have hinv : antipode k a ^ m * a ^ m = 1 := by
    rw [← hc.mul_pow, ha.antipode_mul_cancel, one_pow]
  rw [hiter, ham, mul_one]
  rw [ham, mul_one] at hinv
  rw [hinv, one_mul]

/-- For semisimple `H`, with `k` algebraically closed and `CharZero k`, the trace of the square
of the antipode is not zero. -/
theorem trace_antipode_sq_ne_zero_of_isSemisimpleRing :
    LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0 := by
  obtain ⟨M, hM, hMθ⟩ := exists_pow_antipode_sq_eq (k := k) (H := H)
  exact trace_algEquiv_ne_zero antipodeSqEquiv hM hMθ (Bialgebra.counitAlgHom k H)
    (fun x => (counit_antipode _).trans (counit_antipode x))

variable (k H) in
/-- **Larson–Radford.** Semisimple `H` is cosemisimple when `k` is algebraically closed and
`CharZero k`: there is a two-sided integral on it with value `1`
at `1`. -/
theorem exists_integralOn_of_isSemisimpleRing :
    ∃ φ : H →ₗ[k] k, IsLeftIntegralOn k φ ∧ IsRightIntegralOn k φ ∧ φ 1 = 1 := by
  obtain ⟨φ, hφ, h1⟩ := exists_left_integralOn_of_trace_antipode_sq_ne_zero (k := k)
    (trace_antipode_sq_ne_zero_of_isSemisimpleRing (k := k) (H := H))
  have hρ := rightIntegralOn_comp_antipode hφ
  have heq : φ ∘ₗ antipode k = φ := LinearMap.ext fun x => by
    have h := left_integralOn_mul_right_integralOn hφ hρ x
    simp only [LinearMap.comp_apply, antipode_one, h1, mul_one] at h
    exact h.symm
  rw [heq] at hρ
  exact ⟨φ, hφ, hρ, h1⟩

/-- For semisimple `H`, with `k` algebraically closed and `CharZero k`, the fourth power of the
antipode is the identity. -/
theorem antipode_four_eq (x : H) :
    antipode k (antipode k (antipode k (antipode k x))) = x := by
  obtain ⟨Λ, hl, hr, hε⟩ := exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    simp at hε
  obtain ⟨φ, hφ, hφr, h1⟩ := exists_integralOn_of_isSemisimpleRing k H
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at h1
  have h := mul_eq_mul_antipode_four hφ0 hφ IsGroupLikeElem.one (fun y => hφr y) hΛ0 hl hr x
  rw [mul_one, one_mul] at h
  exact h.symm

variable (k H) in
/-- **Larson–Radford.** The antipode of semisimple `H` is an involution when `k` is algebraically
closed and `CharZero k`. -/
theorem isInvolutory_of_isSemisimpleRing : IsInvolutory k H := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra k H)
  set n := Module.finrank k H with hn
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  set x := regularElement k H with hx
  set θ : Module.End k H := antipode k ∘ₗ antipode k with hθ
  have hθθ : θ * θ = 1 := LinearMap.ext fun y => antipode_four_eq y
  have ht : LinearMap.trace k H θ ≠ 0 := trace_antipode_sq_ne_zero_of_isSemisimpleRing
  -- the trace of `L_x ∘ S²`
  obtain ⟨φ, hφ, hφr, h1⟩ := exists_integralOn_of_isSemisimpleRing k H
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨c, hc⟩ := leftIntegralOn_eq_smul hφ0 hφ
    (rid_lTensor_traceFunctional_comul_of_field (k := k) (H := H))
  have hLx : LinearMap.trace k H (LinearMap.mulLeft k x * θ) = LinearMap.trace k H θ := by
    have hrank : evalLeft φ = (LinearMap.id (R := k) (M := k)).smulRight (1 : H) ∘ₗ φ := by
      refine LinearMap.ext fun y => ?_
      rw [evalLeft_apply, hφr y]
      simp
    calc LinearMap.trace k H (LinearMap.mulLeft k x * θ) = traceFunctional k H x := rfl
      _ = c * φ x := by rw [hc, LinearMap.smul_apply, smul_eq_mul]
      _ = c * φ 1 := by
          rw [hx, apply_regularElement, hrank, LinearMap.trace_comp_comm',
            LinearMap.trace_eq_matrix_trace k (Module.Basis.singleton Unit k)]
          simp [Matrix.trace, LinearMap.toMatrix_apply]
      _ = traceFunctional k H 1 := by rw [hc, LinearMap.smul_apply, smul_eq_mul]
      _ = LinearMap.trace k H θ := traceFunctional_one
  -- the two commuting idempotents
  set P : Module.End k H := LinearMap.mulLeft k ((n : k)⁻¹ • x) with hP
  set Q : Module.End k H := (2 : k)⁻¹ • (1 + θ) with hQ
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hθQ : θ = (2 : k) • Q - 1 := by
    rw [hQ, smul_smul, mul_inv_cancel₀ h2, one_smul, add_sub_cancel_left]
  have hQidem : IsIdempotentElem Q := by
    rw [IsIdempotentElem, hQ, smul_mul_smul_comm]
    simp only [mul_add, add_mul, hθθ, one_mul, mul_one]
    have : 1 + θ + (θ + 1) = (2 : k) • (1 + θ) := by rw [two_smul]; abel
    rw [this, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hPidem : IsIdempotentElem P := by
    refine LinearMap.ext fun y => ?_
    simp only [hP, Module.End.mul_apply, LinearMap.mulLeft_apply]
    rw [← mul_assoc, smul_mul_smul_comm, hx, regularElement_mul_self, smul_smul, mul_assoc,
      inv_mul_cancel₀ hn0, mul_one]
  have hPθ : Commute P θ := by
    refine LinearMap.ext fun y => ?_
    simp only [hP, hθ, Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply,
      antipode_antipode_mul, map_smul, hx,
      antipode_antipode_regularElement (antipode_bijective k H)]
  have hPQ : Commute P Q := ((Commute.one_right P).add_right hPθ).smul_right _
  have hnat : ∀ F : Module.End k H, IsIdempotentElem F →
      LinearMap.trace k H F = (Module.finrank k (LinearMap.range F) : k) := fun F hF =>
    (LinearMap.IsIdempotentElem.isProj_range F hF).trace
  set q := Module.finrank k (LinearMap.range Q) with hq
  set p := Module.finrank k (LinearMap.range P)
  set r := Module.finrank k (LinearMap.range (P * Q))
  have htr : LinearMap.trace k H θ = 2 * (q : k) - n := by
    rw [hθQ, map_sub, map_smul, hnat Q hQidem, LinearMap.trace_one, smul_eq_mul]
  have htrP : LinearMap.trace k H (P * θ) = 2 * (r : k) - p := by
    rw [hθQ, mul_sub, mul_smul_comm, mul_one, map_sub, map_smul,
      hnat _ (hPidem.mul_of_commute hPQ hQidem), hnat P hPidem, smul_eq_mul]
  have hscale : LinearMap.trace k H (P * θ) = (n : k)⁻¹ * LinearMap.trace k H θ := by
    have hPx : P * θ = (n : k)⁻¹ • (LinearMap.mulLeft k x * θ) :=
      LinearMap.ext fun y => by simp [hP]
    rw [hPx, map_smul, hLx, smul_eq_mul]
  rw [htrP, htr, eq_comm, inv_mul_eq_iff_eq_mul₀ hn0] at hscale
  have hz : (2 * q - n : ℤ) = n * (2 * r - p) := by exact_mod_cast hscale
  have hz0 : (2 * q - n : ℤ) ≠ 0 := fun h => ht (by rw [htr]; exact_mod_cast h)
  have hqn : q ≤ n := Submodule.finrank_le _
  have hcases : q = 0 ∨ q = n := by
    rcases lt_trichotomy (2 * r - p : ℤ) 0 with h | h | h
    · left
      nlinarith
    · rw [h, mul_zero] at hz
      exact absurd hz hz0
    · right
      nlinarith
  rcases hcases with h | h
  · exfalso
    have hQ0 : Q = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)
    have h3 := LinearMap.congr_fun hθQ 1
    rw [hQ0, smul_zero, zero_sub] at h3
    have h4 : (1 : H) = -1 := by simpa [hθ] using h3
    have h5 : (2 : k) • (1 : H) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h4
    exact one_ne_zero ((smul_eq_zero.1 h5).resolve_left h2)
  · intro y
    have hQ1 : LinearMap.range Q = ⊤ := Submodule.eq_top_of_finrank_eq h
    obtain ⟨z, hz⟩ : y ∈ LinearMap.range Q := hQ1 ▸ Submodule.mem_top
    have hfix : Q y = y := by
      rw [← hz]
      exact LinearMap.congr_fun hQidem z
    have h3 := LinearMap.congr_fun hθQ y
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hfix, two_smul] at h3
    simpa [hθ] using h3

end SemisimpleCharZero

end Hopf
