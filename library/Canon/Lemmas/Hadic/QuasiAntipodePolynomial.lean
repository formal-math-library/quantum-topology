/-
An antipode for an associator that depends on `h`: polynomials in one primitive variable.
-/
import Canon.Lemmas.Hadic.PolynomialAssociator
import Canon.Lemmas.Hadic.QuasiAntipodeGauge

/-!
# A quasi-Hopf structure on `k[x][[h]]` with an associator depending on `h`

For a `ℚ`-algebra `k`, the polynomial algebra `k[x]` with `x` primitive is a commutative and
cocommutative Hopf algebra, and `x ⊗ x ⊗ x` is an additive 3-cocycle, so for every `c` in `k`
the series `Φ = exp(c h x ⊗ x ⊗ x) = ∑ (c x ⊗ x ⊗ x)ⁿ hⁿ / n!` is an associator for the
coproduct of `k[x]`.

* `Hadic.FormalSeries.isQuasiAntipode_polynomial_exp_iff`: with the antipode `S x = -x` of
  `k[x]`, a triple `(S, α, β)` is an antipode for `Φ` exactly when `β α = exp(c h x³)`.
* `Hadic.FormalSeries.isQuasiAntipode_polynomial_exp`: the antipode `(S, 1, exp(c h x³))`.
* `Hadic.FormalSeries.isQuasiAntipode_polynomial_exp_one_one_iff`: `(S, 1, 1)` is an antipode
  only for `c = 0`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [CommRing U] [Algebra k U]

omit [Algebra k U] in
/-- Formal series over a commutative ring commute. -/
theorem mul_comm_of_comm (x y : FormalSeries U) : x * y = y * x :=
  mul_comm (toPowerSeries x) (toPowerSeries y)

/-- For a commutative algebra `U`, an algebra map `S₀` of `U` and series `α`, `β`: the map
`x ⊗ y ⊗ z ↦ (x β)(S(y) α) z` is the multiplication by `β α` after the coefficientwise map of
`a ⊗ b ⊗ c ↦ a S₀(b) c`. -/
theorem mulLegs_assoc_eq (S₀ : U →ₐ[k] U) (α β : FormalSeries U) :
    mulLegs k ![LinearMap.mulRight k⟦X⟧ β,
        LinearMap.mulRight k⟦X⟧ α ∘ₗ mapLinear S₀.toLinearMap, LinearMap.id] =
      LinearMap.mulLeft k⟦X⟧ (β * α) ∘ₗ
        (map (mulLegsAlgHom ![AlgHom.id k U, S₀, AlgHom.id k U])).toLinearMap := by
  refine linearMap_ext_const_tprod fun a => ?_
  have ha : a = ![a 0, a 1, a 2] := by
    ext i
    fin_cases i <;> rfl
  have hR : map (mulLegsAlgHom ![AlgHom.id k U, S₀, AlgHom.id k U])
      (const (PiTensorProduct.tprod k ![a 0, a 1, a 2])) =
      const (a 0) * (const (S₀ (a 1)) * const (a 2)) := by
    rw [map_const, ← mulLegsPlain_three_eq, mulLegsPlain_tprod_three, map_mul, map_mul]
    rfl
  rw [ha, mulLegs_const_tprod_three]
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    LinearMap.id_apply, mapLinear_const, AlgHom.toLinearMap_apply, hR]
  have key : ∀ b a' x y z : PowerSeries U, x * b * (y * a' * z) = b * a' * (x * (y * z)) := by
    intros
    ring
  exact key β α (const (a 0)) (const (S₀ (a 1))) (const (a 2))

/-- For a commutative algebra `U`, an algebra map `S₀` of `U` and series `α`, `β`: the map
`x ⊗ y ⊗ z ↦ (S(x) α)(y β) S(z)` is the multiplication by `α β` after the coefficientwise map of
`a ⊗ b ⊗ c ↦ S₀(a) b S₀(c)`. -/
theorem mulLegs_assoc_inv_eq (S₀ : U →ₐ[k] U) (α β : FormalSeries U) :
    mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ mapLinear S₀.toLinearMap,
        LinearMap.mulRight k⟦X⟧ β, mapLinear S₀.toLinearMap] =
      LinearMap.mulLeft k⟦X⟧ (α * β) ∘ₗ
        (map (mulLegsAlgHom ![S₀, AlgHom.id k U, S₀])).toLinearMap := by
  refine linearMap_ext_const_tprod fun a => ?_
  have ha : a = ![a 0, a 1, a 2] := by
    ext i
    fin_cases i <;> rfl
  have hR : map (mulLegsAlgHom ![S₀, AlgHom.id k U, S₀])
      (const (PiTensorProduct.tprod k ![a 0, a 1, a 2])) =
      const (S₀ (a 0)) * (const (a 1) * const (S₀ (a 2))) := by
    rw [map_const, ← mulLegsPlain_three_eq, mulLegsPlain_tprod_three, map_mul, map_mul]
    rfl
  rw [ha, mulLegs_const_tprod_three]
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    mapLinear_const, AlgHom.toLinearMap_apply, hR]
  have key : ∀ a' b x y z : PowerSeries U, x * a' * (y * b * z) = a' * b * (x * (y * z)) := by
    intros
    ring
  exact key α β (const (S₀ (a 0))) (const (a 1)) (const (S₀ (a 2)))

/-- The identity `∑ S(a₁) a₂ = ε(a) 1` of `k[x]`, for series. -/
theorem mulLegs_polyAntipode_polyComul (x : FormalSeries (Polynomial k)) :
    mulLegs k ![mapLinear (polyAntipode k).toLinearMap, LinearMap.id]
        (PowerSeries.map (polyComul k).toRingHom x) =
      PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom x •
        (1 : FormalSeries (Polynomial k)) := by
  have h1 : ∀ (i : Fin 2) (a : Polynomial k),
      (![mapLinear (polyAntipode k).toLinearMap, LinearMap.id] :
        Fin 2 → FormalSeries (Polynomial k) →ₗ[k⟦X⟧] FormalSeries (Polynomial k)) i (const a) =
      const ((![(polyAntipode k).toLinearMap, LinearMap.id] :
        Fin 2 → Polynomial k →ₗ[k] Polynomial k) i a) := by
    intro i a
    fin_cases i
    · exact mapLinear_const _ a
    · rfl
  exact ((contraction_map_eq_smul_const_iff _ _ _ (mulLegs_const_tprod _) h1 (polyComul k)
    (Polynomial.aeval (0 : k)) 1).2 mulLegsPlain_polyAntipode_polyComul x).trans
      (congrArg _ (map_one const))

/-- The identity `∑ a₁ S(a₂) = ε(a) 1` of `k[x]`, for series. -/
theorem mulLegs_polyComul_polyAntipode (x : FormalSeries (Polynomial k)) :
    mulLegs k ![LinearMap.id, mapLinear (polyAntipode k).toLinearMap]
        (PowerSeries.map (polyComul k).toRingHom x) =
      PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom x •
        (1 : FormalSeries (Polynomial k)) := by
  have h2 : ∀ (i : Fin 2) (a : Polynomial k),
      (![LinearMap.id, mapLinear (polyAntipode k).toLinearMap] :
        Fin 2 → FormalSeries (Polynomial k) →ₗ[k⟦X⟧] FormalSeries (Polynomial k)) i (const a) =
      const ((![LinearMap.id, (polyAntipode k).toLinearMap] :
        Fin 2 → Polynomial k →ₗ[k] Polynomial k) i a) := by
    intro i a
    fin_cases i
    · rfl
    · exact mapLinear_const _ a
  exact ((contraction_map_eq_smul_const_iff _ _ _ (mulLegs_const_tprod _) h2 (polyComul k)
    (Polynomial.aeval (0 : k)) 1).2 mulLegsPlain_polyComul_polyAntipode x).trans
      (congrArg _ (map_one const))

/-- **All antipodes for an associator depending on `h`.**  For a `ℚ`-algebra `k` and `c` in
`k`, on the series over the polynomial algebra `k[x]` with the coproduct
`Δ x = x ⊗ 1 + 1 ⊗ x`, the counit `x ↦ 0` and the associator `Φ = exp(c h x ⊗ x ⊗ x)`, the
map `S x = -x` with two series `α`, `β` is an antipode if and only if
`β α = exp(c h x³)`. -/
theorem isQuasiAntipode_polynomial_exp_iff [Algebra ℚ k] (c : k)
    (α β : FormalSeries (Polynomial k)) :
    IsQuasiAntipode k (PowerSeries.map (polyComul k).toRingHom)
        (PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom)
        (expSeries k (c • PiTensorProduct.tprod k
          ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
        (mapLinear (polyAntipode k).toLinearMap) α β ↔
      β * α = expSeries k (c • (Polynomial.X : Polynomial k) ^ 3) := by
  have hL : mulLegsAlgHom ![AlgHom.id k (Polynomial k), polyAntipode k, AlgHom.id k (Polynomial k)]
      (c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]) =
      -(c • (Polynomial.X : Polynomial k) ^ 3) := by
    rw [map_smul, ← mulLegsPlain_three_eq, mulLegsPlain_tprod_three, ← smul_neg]
    congr 1
    simp only [AlgHom.toLinearMap_apply, AlgHom.id_apply, polyAntipode_X]
    ring
  have hL' : mulLegsAlgHom ![polyAntipode k, AlgHom.id k (Polynomial k), polyAntipode k]
      (-(c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X])) =
      -(c • (Polynomial.X : Polynomial k) ^ 3) := by
    rw [map_neg, map_smul, ← mulLegsPlain_three_eq, mulLegsPlain_tprod_three]
    congr 2
    simp only [AlgHom.toLinearMap_apply, AlgHom.id_apply, polyAntipode_X]
    ring
  let E : FormalSeries (Polynomial k) := expSeries k (c • (Polynomial.X : Polynomial k) ^ 3)
  let E' : FormalSeries (Polynomial k) :=
    expSeries k (-(c • (Polynomial.X : Polynomial k) ^ 3))
  have hE : E * E' = 1 := expSeries_mul_expSeries_neg _
  have e2 : map (mulLegsAlgHom
        ![AlgHom.id k (Polynomial k), polyAntipode k, AlgHom.id k (Polynomial k)])
      (expSeries k (c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X])) = E' :=
    (map_expSeries _ _).trans (congrArg (expSeries k) hL)
  have e2' : map (mulLegsAlgHom
        ![polyAntipode k, AlgHom.id k (Polynomial k), polyAntipode k])
      (expSeries k (-(c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))) = E' :=
    (map_expSeries _ _).trans (congrArg (expSeries k) hL')
  have hinv : expSeries k (-(c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X])) *
      expSeries k (c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]) = 1 := by
    have h := expSeries_mul_expSeries_neg (k := k) (-(c • PiTensorProduct.tprod k
      ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
    rwa [neg_neg] at h
  have hα : mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ mapLinear (polyAntipode k).toLinearMap,
        LinearMap.id] =
      LinearMap.mulLeft k⟦X⟧ α ∘ₗ
        mulLegs k ![mapLinear (polyAntipode k).toLinearMap, LinearMap.id] :=
    mulLegs_two_eq_comp fun a b => by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        LinearMap.id_apply, mul_comm_of_comm _ α, mul_assoc]
  have hβ : mulLegs k ![LinearMap.mulRight k⟦X⟧ β, mapLinear (polyAntipode k).toLinearMap] =
      LinearMap.mulLeft k⟦X⟧ β ∘ₗ
        mulLegs k ![LinearMap.id, mapLinear (polyAntipode k).toLinearMap] :=
    mulLegs_two_eq_comp fun a b => by
      rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, ← mul_assoc,
        mul_comm_of_comm (const a)]
  constructor
  · intro h
    have h2 : β * α * E' = 1 :=
      (congrArg (fun y => β * α * y) e2).symm.trans
        ((LinearMap.congr_fun (mulLegs_assoc_eq (polyAntipode k) α β) _).symm.trans h.assoc)
    calc β * α = β * α * (E' * E) := by rw [mul_comm_of_comm E', hE, mul_one]
      _ = E := by rw [← mul_assoc, h2, one_mul]
  · intro hβα
    have hαβ : α * β = E := (mul_comm_of_comm α β).trans hβα
    exact
      { map_one := (mapLinear_one_iff _).2 (map_one (polyAntipode k))
        map_mul := (mapLinear_mul_rev_iff _).2 fun a b => by
          rw [AlgHom.toLinearMap_apply, map_mul, mul_comm]
          rfl
        bijective := (mapLinear_bijective_iff _).2 polyAntipode_involutive.bijective
        antipode_mul := fun x =>
          (LinearMap.congr_fun hα _).trans ((congrArg (fun y => α * y)
            (mulLegs_polyAntipode_polyComul x)).trans (by rw [mul_smul_comm, mul_one]))
        mul_antipode := fun x =>
          (LinearMap.congr_fun hβ _).trans ((congrArg (fun y => β * y)
            (mulLegs_polyComul_polyAntipode x)).trans (by rw [mul_smul_comm, mul_one]))
        assoc := (LinearMap.congr_fun (mulLegs_assoc_eq (polyAntipode k) α β) _).trans
          ((congrArg (fun y => β * α * y) e2).trans ((congrArg (· * E') hβα).trans hE))
        assoc_inv := ⟨expSeries k (-(c • PiTensorProduct.tprod k
            ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X])),
          expSeries_mul_expSeries_neg _, hinv,
          (LinearMap.congr_fun (mulLegs_assoc_inv_eq (polyAntipode k) α β) _).trans
            ((congrArg (fun y => α * β * y) e2').trans ((congrArg (· * E') hαβ).trans hE))⟩ }

variable (k) in
/-- **An associator depending on `h`.**  For a `ℚ`-algebra `k` and `c` in `k`, on the series over
the polynomial algebra `k[x]` with the coproduct `Δ x = x ⊗ 1 + 1 ⊗ x`, the counit `x ↦ 0` and
the associator `Φ = exp(c h x ⊗ x ⊗ x)`, the map `S x = -x` with `α = 1` and
`β = exp(c h x³)` is an antipode. -/
theorem isQuasiAntipode_polynomial_exp [Algebra ℚ k] (c : k) :
    IsQuasiAntipode k (PowerSeries.map (polyComul k).toRingHom)
      (PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom)
      (expSeries k (c • PiTensorProduct.tprod k
        ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
      (mapLinear (polyAntipode k).toLinearMap) 1
      (expSeries k (c • (Polynomial.X : Polynomial k) ^ 3)) :=
  (isQuasiAntipode_polynomial_exp_iff c _ _).2 (mul_one _)

/-- With `α = β = 1` the antipode `S x = -x` of the Hopf algebra `k[x]` is an antipode for the
associator `exp(c h x ⊗ x ⊗ x)` only for `c = 0`. -/
theorem isQuasiAntipode_polynomial_exp_one_one_iff [Algebra ℚ k] (c : k) :
    IsQuasiAntipode k (PowerSeries.map (polyComul k).toRingHom)
        (PowerSeries.map (Polynomial.aeval (0 : k)).toRingHom)
        (expSeries k (c • PiTensorProduct.tprod k
          ![(Polynomial.X : Polynomial k), Polynomial.X, Polynomial.X]))
        (mapLinear (polyAntipode k).toLinearMap) 1 1 ↔ c = 0 :=
  (isQuasiAntipode_polynomial_exp_iff c 1 1).trans
    ⟨fun h => (smul_X_pow_three_eq_zero_iff c).1
        ((expSeries_eq_one_iff _).1 ((mul_one 1).symm.trans h).symm),
      fun h => (mul_one 1).trans
        ((expSeries_eq_one_iff _).2 ((smul_X_pow_three_eq_zero_iff c).2 h)).symm⟩

end FormalSeries

end Hadic
