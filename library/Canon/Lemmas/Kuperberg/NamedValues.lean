/-
Values of Kuperberg's contraction on the codes of genus one which the source names: the trace of
the square of the antipode and the trace of the antipode, for every finite-dimensional Hopf
algebra.
-/
import Canon.Kuperberg.FramedInvariant
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Kuperberg.Phase
import Canon.Lemmas.Kuperberg.Relabel
import Canon.Lemmas.Kuperberg.SmallCodes
import Mathlib.LinearAlgebra.Trace

/-!
# Named values of Kuperberg's rule in genus one

Let `H` be a finite-dimensional Hopf algebra over a field `k`, with antipode `S`.

## Main results

* `Hopf.trace_eq_apply_mul'_map_antipode_of_isRightIntegralOn`: Radford's trace formula without
  any hypothesis on the antipode. For a left integral `Λ` in `H` and a right integral `μ` on `H`
  with `μ Λ = 1`, the trace of a linear endomorphism `f` of `H` is `∑ μ(S(Λ₂) f(Λ₁))`.
* `Hopf.trace_comp_antipode_eq_apply_mul'_map_comul`: for a right integral `e` in `H` and a
  right integral `μ` on `H` with `μ e = 1`, the trace of `g ∘ S` is `∑ μ(e₁ g(e₂))`.
* `Kuperberg.framedContraction_nil_nil`: the code of one lower and one upper circle which do not
  meet has the value `μ(a^{m'}) α^m(e)`; for the indices `0` this is the trace of `S²`
  (`Kuperberg.framedContraction_nil_nil_zero_zero`).
* `Kuperberg.framedContraction_pair_swap_eq_trace`: the code of one lower and one upper circle with
  two crossings met in opposite orders, the first with the antipode, has the value the trace of
  the map of the second crossing: the trace of `S`
  (`Kuperberg.framedContraction_pair_swap_eq_trace_antipode`), of `S⁻¹`, of `S²`, or `dim H`.
* `Kuperberg.framedContraction_pair_eq_trace`: the code of one lower and one upper circle,
  both with the right integrals, with two crossings met in the same order, the first with the
  identity, has the value the trace of the map of the second crossing after the antipode: the
  trace of `S` (`Kuperberg.framedContraction_pair_eq_trace_antipode`), of `S⁻¹`, or
  `dim H`.
* `Kuperberg.framedContraction_groupAlgebra_nil_nil`,
  `Kuperberg.framedContraction_groupAlgebra_pair_swap`: for the group algebra of a finite group `G`
  the two values are `|G|` and `#{g : g² = 1}`.

These are values of the rule on codes. That the codes are codes of framed Heegaard diagrams of
the product of the 2-sphere and the circle and of the real projective space is not shown here.
-/

namespace Hopf

open Coalgebra HopfAlgebra TensorProduct Module

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- For a left integral `Λ` in a finite-dimensional Hopf algebra and a right integral `μ` on it,
`∑ μ(S(Λ₂) h) Λ₁ = μ(S Λ) h` for every `h`. -/
theorem rid_lTensor_lTensor_antipode_comul_mul_eq_smul {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : IsLeftIntegral k Λ) (hμ : IsRightIntegralOn k μ) (h : H) :
    TensorProduct.rid k H (μ.lTensor H ((antipode k).lTensor H (comul Λ) * ((1 : H) ⊗ₜ[k] h))) =
      μ (antipode k Λ) • h := by
  have hl : IsLeftIntegralOn k (μ ∘ₗ antipode k) := hμ.comp_antipode (antipode_bijective k H).1
  rw [← tmul_one_mul_lTensor_antipode_comul hΛ h, rid_lTensor_left_mul,
    lTensor_lTensor_antipode, hl Λ, LinearMap.comp_apply, mul_smul_comm, mul_one]

/-- A right integral on a finite-dimensional Hopf algebra which takes the value `1` at a left
integral `Λ` in the algebra takes the value `1` at `S Λ` as well. -/
theorem IsRightIntegralOn.apply_antipode_eq_one {Λ : H} {μ : H →ₗ[k] k}
    (hμ : IsRightIntegralOn k μ) (hΛ : IsLeftIntegral k Λ) (h1 : μ Λ = 1) :
    μ (antipode k Λ) = 1 := by
  have key : ∀ w : H ⊗[k] H,
      μ.lTensor H ((antipode k).lTensor H w * ((1 : H) ⊗ₜ[k] Λ)) =
        (counit (R := k)).lTensor H w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        hΛ (antipode k b), map_smul, h1, counit_antipode, smul_eq_mul]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  have h := rid_lTensor_lTensor_antipode_comul_mul_eq_smul hΛ hμ Λ
  rw [key, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h
  have hΛ0 : Λ ≠ 0 := fun h0 => by simp [h0] at h1
  have h2 : (1 : k) • Λ = μ (antipode k Λ) • Λ := by rw [one_smul]; exact h
  exact (smul_left_injective k hΛ0 h2).symm

/-- **Dual bases from integrals.** In a finite-dimensional Hopf algebra, let `Λ` be a left
integral and `μ` a right integral on the algebra with `μ Λ = 1`. Then `∑ μ(S(Λ₂) h) Λ₁ = h` for
every `h`. -/
theorem rid_lTensor_lTensor_antipode_comul_mul_of_isRightIntegralOn {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : IsLeftIntegral k Λ) (hμ : IsRightIntegralOn k μ) (h1 : μ Λ = 1) (h : H) :
    TensorProduct.rid k H (μ.lTensor H ((antipode k).lTensor H (comul Λ) * ((1 : H) ⊗ₜ[k] h))) =
      h := by
  rw [rid_lTensor_lTensor_antipode_comul_mul_eq_smul hΛ hμ, hμ.apply_antipode_eq_one hΛ h1,
    one_smul]

/-- **Radford's trace formula.** In a finite-dimensional Hopf algebra, let `Λ` be a left
integral and `μ` a right integral on the algebra with `μ (S Λ) = 1`. Then `∑ μ(S(Λ₂) h) Λ₁ = h`
for every `h`, and so the trace of a linear endomorphism `f` is `∑ μ(S(Λ₂) f(Λ₁))`. Nothing is
asked of the antipode. -/
theorem trace_eq_apply_mul'_map_antipode_of_apply_antipode_eq_one {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : IsLeftIntegral k Λ) (hμ : IsRightIntegralOn k μ) (h1 : μ (antipode k Λ) = 1)
    (f : H →ₗ[k] H) :
    LinearMap.trace k H f = μ (LinearMap.mul' k H
      (TensorProduct.map (antipode k) f (TensorProduct.comm k H H (comul Λ)))) := by
  have hf : f = ∑ i ∈ (ℛ k Λ).index, dualTensorHom k H H
      ((μ ∘ₗ LinearMap.mulLeft k (antipode k ((ℛ k Λ).right i))) ⊗ₜ[k] f ((ℛ k Λ).left i)) := by
    ext h
    have h2 := rid_lTensor_lTensor_antipode_comul_mul_eq_smul hΛ hμ h
    rw [h1, one_smul, ← (ℛ k Λ).eq] at h2
    simp only [map_sum, LinearMap.lTensor_tmul, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, TensorProduct.rid_tmul] at h2
    conv_lhs => rw [← h2]
    simp
  conv_lhs => rw [hf]
  rw [map_sum]
  simp only [LinearMap.trace_eq_contract_apply, contractLeft_apply]
  rw [← (ℛ k Λ).eq]
  simp

/-- Radford's trace formula for a left integral `Λ` in a finite-dimensional Hopf algebra and a
right integral `μ` on it with `μ Λ = 1`: the trace of a linear endomorphism `f` is
`∑ μ(S(Λ₂) f(Λ₁))`. -/
theorem trace_eq_apply_mul'_map_antipode_of_isRightIntegralOn {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : IsLeftIntegral k Λ) (hμ : IsRightIntegralOn k μ) (h1 : μ Λ = 1) (f : H →ₗ[k] H) :
    LinearMap.trace k H f = μ (LinearMap.mul' k H
      (TensorProduct.map (antipode k) f (TensorProduct.comm k H H (comul Λ)))) :=
  trace_eq_apply_mul'_map_antipode_of_apply_antipode_eq_one hΛ hμ
    (hμ.apply_antipode_eq_one hΛ h1) f

/-- Radford's trace formula for a right integral `e` in a finite-dimensional Hopf algebra and a
right integral `μ` on it with `μ e = 1`: the trace of `g ∘ S`, for a linear endomorphism `g`,
is `∑ μ(e₁ g(e₂))`. -/
theorem trace_comp_antipode_eq_apply_mul'_map_comul {e : H} {μ : H →ₗ[k] k}
    (he : IsRightIntegral k e) (hμ : IsRightIntegralOn k μ) (h1 : μ e = 1) (g : H →ₗ[k] H) :
    LinearMap.trace k H (g ∘ₗ antipode k) =
      μ (LinearMap.mul' k H (TensorProduct.map LinearMap.id g (comul e))) := by
  obtain ⟨Λ, rfl⟩ := (antipode_bijective k H).2 e
  have hΛ : IsLeftIntegral k Λ := fun x => by
    apply (antipode_bijective k H).1
    rw [antipode_mul_antidistrib, he (antipode k x), map_smul, counit_antipode]
  rw [trace_eq_apply_mul'_map_antipode_of_apply_antipode_eq_one hΛ hμ h1, comul_antipode,
    ← LinearMap.comp_apply (TensorProduct.map LinearMap.id g), ← TensorProduct.map_comp,
    LinearMap.id_comp]

end Hopf

namespace Kuperberg

open Coalgebra HopfAlgebra TensorProduct Module

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
variable {ι : Type*} [Fintype ι]

omit [Module.Finite k H] in
/-- The counit of a twisted co-integral: `ε(e_m) = α^m(e)`, the convolution power of the dual
phase element at the co-integral. -/
theorem counit_twistedCointegral (P : IntegralPair k H) (m : ℤ) :
    counit (R := k) (twistedCointegral P m) = dualPhasePow P m P.cointegral := by
  rw [twistedCointegral, apply_rid_lTensor]
  have h : TensorProduct.lid k H ((counit (R := k)).rTensor H (comul P.cointegral)) =
      P.cointegral := by
    rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  rw [h]

omit [Module.Finite k H] in
/-- The counit takes the same value at the right integral `e` and at the left integral
`e_L = ∑ e₁ α(e₂)` of a normalised pair: `ε(e_L) = α(e) = ε(e)`. -/
theorem counit_twistedCointegral_one (P : IntegralPair k H) :
    counit (R := k) (twistedCointegral P 1) = counit (R := k) P.cointegral := by
  rw [twistedCointegral_one, apply_rid_lTensor]
  have h : TensorProduct.lid k H ((counit (R := k)).rTensor H (comul P.cointegral)) =
      P.cointegral := by
    rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  rw [h]
  change P.integral (P.cointegral * P.cointegral) = _
  rw [P.isRightIntegral P.cointegral, map_smul, P.integral_cointegral, smul_eq_mul, mul_one]

/-- One lower and one upper circle which do not meet, with the indices `m` and `m'`: the
contraction is `μ(a^{m'}) α^m(e)`, the integral at the power of the phase element times the
power of the dual phase element at the co-integral. This is the source's formula
`μ_R(a^n) e_R(α^k)` for the product of the 2-sphere and the circle. -/
theorem framedContraction_nil_nil (b : Basis ι k H) (P : IntegralPair k H) (m m' : ℤ)
    (n t : Fin 0 → ℤ) :
    framedContraction b P [(m, [])] [(m', [])] n t =
      P.integral (phaseElementPow P m') * dualPhasePow P m P.cointegral := by
  have h : framedContraction b P [(m, [])] [(m', [])] n t =
      counit (R := k) (twistedCointegral P m) * twistedIntegral P m' 1 := by
    simp [framedContraction, contraction, circleWeight]
  rw [h, counit_twistedCointegral, twistedIntegral_apply, one_mul, mul_comm]

/-- One lower and one upper circle which do not meet, the lower one with the left integral
`e_L` (index `1`) and the upper one with the right integral `μ` (index `0`): the contraction is
the trace of the square of the antipode, by Radford's formula. -/
theorem framedContraction_nil_nil_one_zero (b : Basis ι k H) (P : IntegralPair k H)
    (n t : Fin 0 → ℤ) :
    framedContraction b P [(1, [])] [(0, [])] n t =
      LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  have h : framedContraction b P [(1, [])] [(0, [])] n t =
      counit (R := k) (twistedCointegral P 1) * twistedIntegral P 0 1 := by
    simp [framedContraction, contraction, circleWeight]
  rw [h, twistedIntegral_zero]
  exact (Hopf.trace_antipode_sq_eq (isLeftIntegral_twistedCointegral_one P) P.isRightIntegralOn
    (integral_twistedCointegral_one P)).symm

/-- One lower and one upper circle which do not meet, with the right integrals `e` and `μ`
(both indices `0`, the source's `n = k = 0`): the contraction is the trace of the square of the
antipode. -/
theorem framedContraction_nil_nil_zero_zero (b : Basis ι k H) (P : IntegralPair k H)
    (n t : Fin 0 → ℤ) :
    framedContraction b P [(0, [])] [(0, [])] n t =
      LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  have h : framedContraction b P [(0, [])] [(0, [])] n t =
      counit (R := k) (twistedCointegral P 0) * twistedIntegral P 0 1 := by
    simp [framedContraction, contraction, circleWeight]
  rw [h, twistedCointegral_zero, ← counit_twistedCointegral_one, twistedIntegral_zero]
  exact (Hopf.trace_antipode_sq_eq (isLeftIntegral_twistedCointegral_one P) P.isRightIntegralOn
    (integral_twistedCointegral_one P)).symm

/-- One lower and one upper circle with two crossings which they meet in opposite orders: in
Sweedler notation `∑ μ' (f₀ v₂ * f₁ v₁)`, with `v` the twisted co-integral of the lower circle,
`μ'` the twisted integral of the upper circle and `f₀`, `f₁` the maps of the two crossings. -/
theorem framedContraction_pair_swap (b : Basis ι k H) (P : IntegralPair k H) (m m' : ℤ)
    (n t : Fin 2 → ℤ) :
    framedContraction b P [(m, [1, 0])] [(m', [0, 1])] n t =
      twistedIntegral P m' (LinearMap.mul' k H
        (TensorProduct.map (crossingMap P (n 0) (t 0)) (crossingMap P (n 1) (t 1))
          (TensorProduct.comm k H H (comul (twistedCointegral P m))))) := by
  have h := contraction_map_equiv b (Equiv.swap (0 : Fin 2) 1)
    [(twistedCointegral P m, [0, 1])] [(twistedIntegral P m', [1, 0])]
    fun p => crossingMap P (n p) (t p)
  simp only [List.map_cons, List.map_nil, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
  simp only [framedContraction, List.map_cons, List.map_nil]
  rw [h, contraction_pair_swap]
  simp

/-- The crossing map with exponents `1` and `0` is the antipode. -/
theorem crossingMap_one_zero_eq_antipode (P : IntegralPair k H) :
    crossingMap P 1 0 = antipode k := by
  ext x
  simp [crossingMap]

/-- **The genus one code with two crossings computes traces.** One lower circle with the left
integral `e_L` (index `1`) and one upper circle with the right integral `μ` (index `0`), which
meet in two crossings in opposite orders, the first crossing with the antipode (`n = 1`,
`t = 0`): the contraction is the trace of the map of the second crossing. -/
theorem framedContraction_pair_swap_eq_trace (b : Basis ι k H) (P : IntegralPair k H)
    {n t : Fin 2 → ℤ} (hn : n 0 = 1) (ht : t 0 = 0) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] n t =
      LinearMap.trace k H (crossingMap P (n 1) (t 1)) := by
  rw [framedContraction_pair_swap, hn, ht, crossingMap_one_zero_eq_antipode, twistedIntegral_zero]
  exact (Hopf.trace_eq_apply_mul'_map_antipode_of_isRightIntegralOn
    (isLeftIntegral_twistedCointegral_one P) P.isRightIntegralOn
    (integral_twistedCointegral_one P) _).symm

/-- The code of `Kuperberg.framedContraction_pair_swap_eq_trace` with the antipode at both crossings
(`n = (1, 1)`, `t = 0`): the trace of the antipode, the source's value for the real projective
space with one of its two combings. -/
theorem framedContraction_pair_swap_eq_trace_antipode (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] ![1, 1] ![0, 0] =
      LinearMap.trace k H (antipode k) := by
  have h : crossingMap P (![1, 1] 1) (![0, 0] 1) = antipode k :=
    crossingMap_one_zero_eq_antipode P
  rw [framedContraction_pair_swap_eq_trace b P rfl rfl, h]

/-- The code of `Kuperberg.framedContraction_pair_swap_eq_trace` with the antipode at the first
crossing and its inverse at the second (`n = (1, -1)`, `t = 0`): the trace of the inverse of the
antipode, the source's value for the real projective space with the other combing. -/
theorem framedContraction_pair_swap_eq_trace_antipode_symm (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] ![1, -1] ![0, 0] =
      LinearMap.trace k H (antipodeEquiv k H).symm.toLinearMap := by
  have h : crossingMap P (![1, -1] 1) (![0, 0] 1) = (antipodeEquiv k H).symm.toLinearMap := by
    ext x
    simp [crossingMap]
  rw [framedContraction_pair_swap_eq_trace b P rfl rfl, h]

/-- The code of `Kuperberg.framedContraction_pair_swap_eq_trace` with the square of the antipode at
the second crossing (`n = (1, 2)`, `t = 0`): the trace of the square of the antipode, and not
the trace of the antipode. -/
theorem framedContraction_pair_swap_eq_trace_antipode_sq (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] ![1, 2] ![0, 0] =
      LinearMap.trace k H (antipode k ∘ₗ antipode k) := by
  have h : crossingMap P (![1, 2] 1) (![0, 0] 1) = antipode k ∘ₗ antipode k := by
    ext x
    simp [crossingMap, sq]
  rw [framedContraction_pair_swap_eq_trace b P rfl rfl, h]

/-- The code of `Kuperberg.framedContraction_pair_swap_eq_trace` with the identity at the second
crossing (`n = (1, 0)`, `t = 0`): the dimension of the Hopf algebra, and not the trace of the
antipode. -/
theorem framedContraction_pair_swap_eq_finrank (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] ![1, 0] ![0, 0] = (finrank k H : k) := by
  have h : crossingMap P (![1, 0] 1) (![0, 0] 1) = LinearMap.id := by
    ext x
    simp [crossingMap]
  rw [framedContraction_pair_swap_eq_trace b P rfl rfl, h, LinearMap.trace_id]

/-- One lower and one upper circle with two crossings which the two circles meet in the same
order: in Sweedler notation `∑ μ' (f₀ v₁ * f₁ v₂)`, with `v` the twisted co-integral of the
lower circle, `μ'` the twisted integral of the upper circle and `f₀`, `f₁` the maps of the two
crossings. -/
theorem framedContraction_pair (b : Basis ι k H) (P : IntegralPair k H) (m m' : ℤ)
    (n t : Fin 2 → ℤ) :
    framedContraction b P [(m, [0, 1])] [(m', [0, 1])] n t =
      twistedIntegral P m' (LinearMap.mul' k H
        (TensorProduct.map (crossingMap P (n 0) (t 0)) (crossingMap P (n 1) (t 1))
          (comul (twistedCointegral P m)))) := by
  simp only [framedContraction, List.map_cons, List.map_nil]
  rw [contraction_pair]

/-- **The genus one code with two crossings met in the same order computes traces.** One lower
circle with the right integral `e` (index `0`) and one upper circle with the right integral `μ`
(index `0`), which meet their two crossings in the same order, the first crossing with the
identity (`n = 0`, `t = 0`): the contraction is the trace of the map of the second crossing
after the antipode. -/
theorem framedContraction_pair_eq_trace (b : Basis ι k H) (P : IntegralPair k H)
    {n t : Fin 2 → ℤ} (hn : n 0 = 0) (ht : t 0 = 0) :
    framedContraction b P [(0, [0, 1])] [(0, [0, 1])] n t =
      LinearMap.trace k H (crossingMap P (n 1) (t 1) ∘ₗ antipode k) := by
  have h : crossingMap P 0 0 = LinearMap.id := by
    ext x
    simp [crossingMap]
  rw [framedContraction_pair, hn, ht, h, twistedIntegral_zero, twistedCointegral_zero]
  exact (Hopf.trace_comp_antipode_eq_apply_mul'_map_comul P.isRightIntegral P.isRightIntegralOn
    P.integral_cointegral _).symm

/-- The code of `Kuperberg.framedContraction_pair_eq_trace` with the identity at both
crossings (`n = 0`, `t = 0`): the trace of the antipode. -/
theorem framedContraction_pair_eq_trace_antipode (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(0, [0, 1])] [(0, [0, 1])] ![0, 0] ![0, 0] =
      LinearMap.trace k H (antipode k) := by
  have h : crossingMap P (![0, 0] 1) (![0, 0] 1) ∘ₗ antipode k = antipode k := by
    ext x
    simp [crossingMap]
  rw [framedContraction_pair_eq_trace b P rfl rfl, h]

/-- The code of `Kuperberg.framedContraction_pair_eq_trace` with the inverse of the square
of the antipode at the second crossing (`n = (0, -2)`, `t = 0`): the trace of the inverse of the
antipode. -/
theorem framedContraction_pair_eq_trace_antipode_symm (b : Basis ι k H)
    (P : IntegralPair k H) :
    framedContraction b P [(0, [0, 1])] [(0, [0, 1])] ![0, -2] ![0, 0] =
      LinearMap.trace k H (antipodeEquiv k H).symm.toLinearMap := by
  have h : crossingMap P (![0, -2] 1) (![0, 0] 1) ∘ₗ antipode k =
      (antipodeEquiv k H).symm.toLinearMap := by
    ext x
    simp only [crossingMap, Matrix.cons_val_one, Matrix.cons_val_fin_one, tiltPow_zero,
      LinearMap.comp_apply, LinearEquiv.coe_coe, zpow_neg]
    change ((antipodeEquiv k H ^ (2 : ℤ))⁻¹ : H ≃ₗ[k] H) (antipode k x) = _
    rw [show ((antipodeEquiv k H ^ (2 : ℤ))⁻¹ : H ≃ₗ[k] H) =
      (antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹ by group]
    change (antipodeEquiv k H).symm ((antipodeEquiv k H).symm (antipode k x)) = _
    rw [antipodeEquiv_symm_apply_antipode]
  rw [framedContraction_pair_eq_trace b P rfl rfl, h]

/-- The code of `Kuperberg.framedContraction_pair_eq_trace` with the inverse of the
antipode at the second crossing (`n = (0, -1)`, `t = 0`): the dimension of the Hopf algebra,
and not the trace of the antipode. -/
theorem framedContraction_pair_eq_finrank (b : Basis ι k H) (P : IntegralPair k H) :
    framedContraction b P [(0, [0, 1])] [(0, [0, 1])] ![0, -1] ![0, 0] = (finrank k H : k) := by
  have h : crossingMap P (![0, -1] 1) (![0, 0] 1) ∘ₗ antipode k = LinearMap.id := by
    ext x
    simp [crossingMap]
  rw [framedContraction_pair_eq_trace b P rfl rfl, h, LinearMap.trace_id]

section GroupAlgebra

variable {k G : Type*} [Field k] [Group G] [Fintype G]
variable {ι : Type*} [Fintype ι]

omit [Fintype G] in
/-- The antipode of a group algebra is an involution. -/
theorem antipode_comp_antipode_groupAlgebra :
    (antipode k : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) ∘ₗ antipode k = LinearMap.id := by
  refine (MonoidAlgebra.basis G k).ext fun g => ?_
  simp [MonoidAlgebra.antipode_single]

/-- The trace of the antipode of the group algebra of a finite group `G` is the number of the
elements of `G` whose square is the unit: the number of homomorphisms from the group with two
elements to `G`. -/
theorem trace_antipode_groupAlgebra [DecidableEq G] :
    LinearMap.trace k (MonoidAlgebra k G) (antipode k) =
      ((Finset.univ.filter fun g : G => g * g = 1).card : k) := by
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
  have h : ∀ g : G, (MonoidAlgebra.basis G k).repr (antipode k (MonoidAlgebra.single g (1 : k))) g =
      if g * g = 1 then 1 else 0 := fun g => by
    rw [MonoidAlgebra.antipode_single, antipode_one]
    change (Finsupp.single g⁻¹ (1 : k)) g = _
    rw [Finsupp.single_apply]
    simp [inv_eq_iff_mul_eq_one]
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_boole]

omit [Group G] in
/-- The dimension of the group algebra of a finite group is the order of the group. -/
theorem finrank_groupAlgebra : finrank k (MonoidAlgebra k G) = Fintype.card G :=
  finrank_eq_card_basis (MonoidAlgebra.basis G k)

/-- **Group algebra, no crossing.** For the group algebra of a finite group `G`, the code of one
lower and one upper circle which do not meet, with the right integrals (indices `0`), has the
value `|G|`: the number of homomorphisms from the infinite cyclic group, the fundamental group
of the product of the 2-sphere and the circle, to `G`. -/
theorem framedContraction_groupAlgebra_nil_nil (b : Basis ι k (MonoidAlgebra k G))
    (P : IntegralPair k (MonoidAlgebra k G)) (n t : Fin 0 → ℤ) :
    framedContraction b P [(0, [])] [(0, [])] n t = (Fintype.card G : k) := by
  rw [framedContraction_nil_nil_zero_zero, antipode_comp_antipode_groupAlgebra,
    LinearMap.trace_id, finrank_groupAlgebra]

/-- **Group algebra, two crossings.** For the group algebra of a finite group `G`, the code of
one lower circle (index `1`) and one upper circle (index `0`) which meet in two crossings in the
opposite orders, both with the antipode (`n = (1, 1)`, `t = 0`), has the value `#{g : g² = 1}`: the
number of homomorphisms from the group with two elements, the fundamental group of the real
projective space, to `G`. -/
theorem framedContraction_groupAlgebra_pair_swap [DecidableEq G] (b : Basis ι k (MonoidAlgebra k G))
    (P : IntegralPair k (MonoidAlgebra k G)) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] ![1, 1] ![0, 0] =
      ((Finset.univ.filter fun g : G => g * g = 1).card : k) := by
  rw [framedContraction_pair_swap_eq_trace_antipode, trace_antipode_groupAlgebra]

/-- **Group algebra, two crossings, a wrong exponent.** The code of
`Kuperberg.framedContraction_groupAlgebra_pair_swap` with the identity instead of the antipode at
the second crossing (`n = (1, 0)`) has the value `|G|`. -/
theorem framedContraction_groupAlgebra_pair_swap_one_zero (b : Basis ι k (MonoidAlgebra k G))
    (P : IntegralPair k (MonoidAlgebra k G)) :
    framedContraction b P [(1, [1, 0])] [(0, [0, 1])] ![1, 0] ![0, 0] = (Fintype.card G : k) := by
  rw [framedContraction_pair_swap_eq_finrank, finrank_groupAlgebra]

/-- **Group algebra, two crossings met in the same order.** For the group algebra of a finite
group `G`, the code of one lower and one upper circle with the right integrals (indices `0`)
which meet their two crossings in the same order, both with the identity (`n = 0`, `t = 0`),
has the value `#{g : g² = 1}` as well. -/
theorem framedContraction_groupAlgebra_pair [DecidableEq G]
    (b : Basis ι k (MonoidAlgebra k G)) (P : IntegralPair k (MonoidAlgebra k G)) :
    framedContraction b P [(0, [0, 1])] [(0, [0, 1])] ![0, 0] ![0, 0] =
      ((Finset.univ.filter fun g : G => g * g = 1).card : k) := by
  rw [framedContraction_pair_eq_trace_antipode, trace_antipode_groupAlgebra]

end GroupAlgebra

end Kuperberg
