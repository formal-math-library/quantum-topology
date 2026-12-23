/-
Contractions of tensor powers with constant structure, for algebras of formal series.
-/
import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.Hadic.FormalSeriesMapLinear

/-!
# Contractions of constant series

Let `U` be an algebra over a commutative ring `k`.  This file compares `k⟦X⟧`-linear maps of the
algebras of formal series over `U` and its tensor powers with `k`-linear maps of `U` and its
tensor powers, on constant series; the map `mulLegsPlain k φ : U^{⊗ n} → U` is the `k`-linear
map with `a₁ ⊗ ⋯ ⊗ aₙ ↦ φ₁(a₁) ⋯ φₙ(aₙ)`.

* `Hadic.FormalSeries.linearMap_ext_const`: linear maps out of an algebra of formal series into
  a separated module are determined by their values on the constant series.
* `Hadic.FormalSeries.single_mul_single_two`, `Hadic.FormalSeries.single_mul_single_three`: a
  pure tensor is the product of its entries placed in the factors.
* `Hadic.FormalSeries.contraction_const` and the lemmas after it: a `k⟦X⟧`-linear map
  `M : U^{⊗ n}[[h]] → U[[h]]` that sends the constant series `a₁ ⊗ ⋯ ⊗ aₙ` to
  `f₁(a₁) ⋯ fₙ(aₙ)`, for legs `fᵢ` that carry the constant series `a` to the constant series
  `φᵢ(a)`, sends the constant series `t` to the constant series `mulLegsPlain k φ t`; identities
  for `M` on a constant series, on the coproduct of every series and on the inverse of a
  constant series become identities for `mulLegsPlain k φ`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- A constant series is `1` exactly for the constant `1`. -/
theorem const_eq_one_iff (u : U) : (const u : FormalSeries U) = 1 ↔ u = 1 := by
  rw [← map_one (const : U →+* FormalSeries U)]
  exact const_injective.eq_iff

/-- Two `k⟦X⟧`-linear maps from an algebra `T[[h]]` of formal series to a separated module are
equal when they agree on the constant series. -/
theorem linearMap_ext_const {T : Type*} [Ring T] [Algebra k T] {M : Type*} [AddCommGroup M]
    [Module k⟦X⟧ M] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M] {φ ψ : FormalSeries T →ₗ[k⟦X⟧] M}
    (h : ∀ t : T, φ (const t) = ψ (const t)) : φ = ψ := by
  have key : ∀ (n : ℕ) (z : FormalSeries T), ∃ y : M, (φ - ψ) z = (X : k⟦X⟧) ^ n • y := by
    intro n
    induction n with
    | zero => exact fun z => ⟨(φ - ψ) z, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro z
      obtain ⟨z', hz'⟩ := exists_eq_const_add_smul (k := k) z
      obtain ⟨y, hy⟩ := ih z'
      refine ⟨y, ?_⟩
      rw [hz', map_add, map_smul, hy, LinearMap.sub_apply, h, sub_self, zero_add, smul_smul,
        pow_succ']
  refine LinearMap.ext fun z => sub_eq_zero.1 ?_
  exact (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => key n z

/-! ### Legs on constant series -/

/-- The leg `x ↦ S(x) α` of a coefficientwise map and a constant series on constant series. -/
theorem mulRight_comp_mapLinear_const (S₀ : U →ₗ[k] U) (α₀ a : U) :
    (LinearMap.mulRight k⟦X⟧ (const α₀ : FormalSeries U) ∘ₗ mapLinear S₀) (const a) =
      const ((LinearMap.mulRight k α₀ ∘ₗ S₀) a) := by
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mapLinear_const, ← map_mul,
    LinearMap.comp_apply, LinearMap.mulRight_apply]

/-- The leg `x ↦ x β` of a constant series on constant series. -/
theorem mulRight_const_const (β₀ a : U) :
    LinearMap.mulRight k⟦X⟧ (const β₀ : FormalSeries U) (const a) =
      const (LinearMap.mulRight k β₀ a) := by
  rw [LinearMap.mulRight_apply, ← map_mul, LinearMap.mulRight_apply]

/-! ### Contractions of tensor powers -/

omit [Ring U] [Algebra k U] in
/-- The pure tensor `a ⊗ b` of the tensor square is the product of `a` in the first factor and
`b` in the second. -/
theorem single_mul_single_two {U : Type*} [Ring U] [Algebra k U] (a b : U) :
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 0 a *
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => U) 1 b =
      PiTensorProduct.tprod k ![a, b] := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

omit [Ring U] [Algebra k U] in
/-- The pure tensor `a ⊗ b ⊗ c` of the third tensor power is the product of `a`, `b` and `c` in
the three factors. -/
theorem single_mul_single_three {U : Type*} [Ring U] [Algebra k U] (a b c : U) :
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0 a *
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1 b *
          PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2 c) =
      PiTensorProduct.tprod k ![a, b, c] := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
    PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

section Contraction

variable {n : ℕ} (M : FormalSeries (⨂[k] (_ : Fin n), U) →ₗ[k⟦X⟧] FormalSeries U)
  (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (φ : Fin n → U →ₗ[k] U)

/-- Let `M : U^{⊗ n}[[h]] → U[[h]]` be a `k⟦X⟧`-linear map that sends the constant series
`a₁ ⊗ ⋯ ⊗ aₙ` to `f₁(a₁) ⋯ fₙ(aₙ)`, where the legs `fᵢ` carry the constant series `a` to the
constant series `φᵢ(a)`.  Then `M` carries the constant series `t` to the constant series
`mulLegsPlain k φ t`. -/
theorem contraction_const
    (hM : ∀ a : Fin n → U, M (const (PiTensorProduct.tprod k a)) =
      (List.ofFn fun i => f i (const (a i))).prod)
    (h : ∀ i a, f i (const a) = const (φ i a)) (t : ⨂[k] (_ : Fin n), U) :
    M (const t) = const (mulLegsPlain k φ t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [const_smul, map_smul, hM, map_smul, const_smul, mulLegsPlain_tprod, map_list_prod,
      List.map_ofFn]
    congr 3
    funext i
    exact h i (a i)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- For `M`, `f`, `φ` as in `contraction_const`: the value of `M` on the constant series `t` is
`1` exactly when `mulLegsPlain k φ t = 1`. -/
theorem contraction_const_eq_one_iff
    (hM : ∀ a : Fin n → U, M (const (PiTensorProduct.tprod k a)) =
      (List.ofFn fun i => f i (const (a i))).prod)
    (h : ∀ i a, f i (const a) = const (φ i a)) (t : ⨂[k] (_ : Fin n), U) :
    M (C t : PowerSeries (⨂[k] (_ : Fin n), U)) = 1 ↔ mulLegsPlain k φ t = 1 := by
  rw [← const_eq_one_iff (mulLegsPlain k φ t)]
  exact Eq.congr_left (contraction_const M f φ hM h t)

/-- For `M`, `f`, `φ` as in `contraction_const`: the constant series `t` has an inverse series
that `M` sends to `1` exactly when `t` has an inverse that `mulLegsPlain k φ` sends to `1`. -/
theorem contraction_exists_inverse_iff
    (hM : ∀ a : Fin n → U, M (const (PiTensorProduct.tprod k a)) =
      (List.ofFn fun i => f i (const (a i))).prod)
    (h : ∀ i a, f i (const a) = const (φ i a)) (t : ⨂[k] (_ : Fin n), U) :
    (∃ Ψ : PowerSeries (⨂[k] (_ : Fin n), U), C t * Ψ = 1 ∧ Ψ * C t = 1 ∧ M Ψ = 1) ↔
      ∃ s : ⨂[k] (_ : Fin n), U, t * s = 1 ∧ s * t = 1 ∧ mulLegsPlain k φ s = 1 := by
  constructor
  · rintro ⟨Ψ, hΦΨ, hΨΦ, hΨ⟩
    have hc1 : t * coeff 0 Ψ = 1 := by
      have := congrArg (coeff 0) hΦΨ
      rwa [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_C,
        coeff_zero_one] at this
    have hc2 : coeff 0 Ψ * t = 1 := by
      have := congrArg (coeff 0) hΨΦ
      rwa [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_C,
        coeff_zero_one] at this
    have hΨeq : Ψ = C (coeff 0 Ψ) := by
      calc Ψ = (C (coeff 0 Ψ) * C t) * Ψ := by rw [← map_mul, hc2, map_one, one_mul]
        _ = C (coeff 0 Ψ) := by rw [mul_assoc, hΦΨ, mul_one]
    rw [hΨeq] at hΨ
    exact ⟨coeff 0 Ψ, hc1, hc2, (contraction_const_eq_one_iff M f φ hM h _).1 hΨ⟩
  · rintro ⟨s, hts, hst, hs⟩
    exact ⟨C s, by rw [← map_mul, hts, map_one], by rw [← map_mul, hst, map_one],
      (contraction_const_eq_one_iff M f φ hM h s).2 hs⟩

end Contraction

/-- Let `M : U^{⊗ 2}[[h]] → U[[h]]` be a `k⟦X⟧`-linear map that sends the constant series
`a ⊗ b` to `f₀(a) f₁(b)`, where the legs `fᵢ` carry the constant series `a` to the constant
series `φᵢ(a)`, and let `Δ₀ : U → U ⊗ U` and `ε₀ : U → k` be algebra maps, applied to the
coefficients of series.  Then `M(Δ x) = ε(x) γ₀` for all series `x` exactly when
`mulLegsPlain k φ (Δ₀ a) = ε₀(a) γ₀` for all `a` in `U`. -/
theorem contraction_map_eq_smul_const_iff
    (M : FormalSeries (⨂[k] (_ : Fin 2), U) →ₗ[k⟦X⟧] FormalSeries U)
    (f : Fin 2 → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (φ : Fin 2 → U →ₗ[k] U)
    (hM : ∀ a : Fin 2 → U, M (const (PiTensorProduct.tprod k a)) =
      (List.ofFn fun i => f i (const (a i))).prod)
    (h : ∀ i a, f i (const a) = const (φ i a))
    (Δ₀ : U →ₐ[k] ⨂[k] (_ : Fin 2), U) (ε₀ : U →ₐ[k] k) (γ₀ : U) :
    (∀ x : FormalSeries U, M (PowerSeries.map Δ₀.toRingHom x) =
        PowerSeries.map ε₀.toRingHom x • (const γ₀ : FormalSeries U)) ↔
      ∀ a : U, mulLegsPlain k φ (Δ₀ a) = ε₀ a • γ₀ := by
  have hΔ : ∀ a : U, (PowerSeries.map Δ₀.toRingHom (C a) : PowerSeries (⨂[k] (_ : Fin 2), U)) =
      C (Δ₀ a) := fun a => PowerSeries.map_C _ a
  have hε : ∀ a : U, (PowerSeries.map ε₀.toRingHom (C a) : k⟦X⟧) = C (ε₀ a) :=
    fun a => PowerSeries.map_C _ a
  have key : ∀ a : U, M (PowerSeries.map Δ₀.toRingHom (const a)) =
      const (mulLegsPlain k φ (Δ₀ a)) ∧
      PowerSeries.map ε₀.toRingHom (const a) • (const γ₀ : FormalSeries U) =
        const (ε₀ a • γ₀) := fun a =>
    ⟨(congrArg M (hΔ a)).trans (contraction_const M f φ hM h (Δ₀ a)),
      (congrArg (· • (const γ₀ : FormalSeries U)) (hε a)).trans (const_smul (ε₀ a) γ₀).symm⟩
  constructor
  · intro hx a
    have h' := hx (const a)
    rw [(key a).1, (key a).2] at h'
    exact const_injective h'
  · intro ha
    let ψ : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U :=
      { toFun := fun x => PowerSeries.map ε₀.toRingHom (toPowerSeries x) •
          (const γ₀ : FormalSeries U)
        map_add' := fun x y => by rw [map_add, map_add, add_smul]
        map_smul' := fun r x => by
          have hr : PowerSeries.map ε₀.toRingHom (PowerSeries.map (algebraMap k U) r) = r := by
            ext n
            simp [coeff_map]
          rw [toPowerSeries_smul, map_mul, hr, RingHom.id_apply, mul_smul] }
    have hφψ : M ∘ₗ (map Δ₀).toLinearMap = ψ := linearMap_ext_const fun a => by
      change M (PowerSeries.map Δ₀.toRingHom (const a)) =
        PowerSeries.map ε₀.toRingHom (const a) • (const γ₀ : FormalSeries U)
      rw [(key a).1, (key a).2, ha]
    exact fun x => LinearMap.congr_fun hφψ x

end FormalSeries

end Hadic
