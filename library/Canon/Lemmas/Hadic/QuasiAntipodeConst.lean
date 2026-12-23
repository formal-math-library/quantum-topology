/-
Antipodes of quasi-bialgebras of formal series with constant structure.
-/
import Canon.Hadic.QuasiAntipode
import Canon.Lemmas.Hadic.MulLegs
import Canon.Lemmas.Hadic.FormalSeriesContraction

/-!
# Antipodes of constant quasi-bialgebra structures

Let `U` be an algebra over a commutative ring `k` with an algebra map `Δ₀ : U → U ⊗ U`, an
algebra map `ε₀ : U → k` and an element `Φ₀` of `U ⊗ U ⊗ U`.  Applied to the coefficients of
series they give a coproduct, a counit and an associator on `U[[h]]`.  For a `k`-linear map
`S₀` of `U` and elements `α₀`, `β₀` of `U`, the triple of the coefficientwise map of `S₀` and
the constant series `α₀`, `β₀` is an antipode of this structure exactly when `(S₀, α₀, β₀)`
satisfies the identities of an antipode in `U` itself, with the tensor powers of `U`
(`Hadic.FormalSeries.isQuasiAntipode_const_iff`).
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- **Constant structures.**  Let `Δ₀ : U → U ⊗ U` and `ε₀ : U → k` be algebra maps, `Φ₀` an
element of `U ⊗ U ⊗ U`, `S₀` a `k`-linear map of `U` and `α₀`, `β₀` elements of `U`.  The
coefficientwise map of `S₀` with the constant series `α₀`, `β₀` is an antipode for the coproduct,
the counit and the associator that `Δ₀`, `ε₀` and `Φ₀` give on `U[[h]]` if and only if
`(S₀, α₀, β₀)` is an antipode of `(U, Δ₀, ε₀, Φ₀)` with `S₀` bijective: `S₀` is a unital
antihomomorphism and a bijection, `∑ S₀(a₁) α₀ a₂ = ε₀(a) α₀` and `∑ a₁ β₀ S₀(a₂) = ε₀(a) β₀`
for all `a`, `∑ X β₀ S₀(Y) α₀ Z = 1` for `Φ₀ = ∑ X ⊗ Y ⊗ Z`, and `Φ₀` has an inverse
`∑ X' ⊗ Y' ⊗ Z'` with `∑ S₀(X') α₀ Y' β₀ S₀(Z') = 1`. -/
theorem isQuasiAntipode_const_iff (Δ₀ : U →ₐ[k] ⨂[k] (_ : Fin 2), U) (ε₀ : U →ₐ[k] k)
    (Φ₀ : ⨂[k] (_ : Fin 3), U) (S₀ : U →ₗ[k] U) (α₀ β₀ : U) :
    IsQuasiAntipode k (PowerSeries.map Δ₀.toRingHom) (PowerSeries.map ε₀.toRingHom) (C Φ₀)
        (mapLinear S₀) (const α₀) (const β₀) ↔
      S₀ 1 = 1 ∧ (∀ a b : U, S₀ (a * b) = S₀ b * S₀ a) ∧ Function.Bijective S₀ ∧
      (∀ a : U, mulLegsPlain k ![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id] (Δ₀ a) =
        ε₀ a • α₀) ∧
      (∀ a : U, mulLegsPlain k ![LinearMap.mulRight k β₀, S₀] (Δ₀ a) = ε₀ a • β₀) ∧
      mulLegsPlain k ![LinearMap.mulRight k β₀, LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id]
        Φ₀ = 1 ∧
      ∃ Ψ₀ : ⨂[k] (_ : Fin 3), U, Φ₀ * Ψ₀ = 1 ∧ Ψ₀ * Φ₀ = 1 ∧
        mulLegsPlain k ![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.mulRight k β₀, S₀] Ψ₀ = 1 := by
  have h1 : ∀ (i : Fin 2) (a : U),
      (![LinearMap.mulRight k⟦X⟧ (const α₀ : FormalSeries U) ∘ₗ mapLinear S₀, LinearMap.id] :
        Fin 2 → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) i (const a) =
      const ((![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id] : Fin 2 → U →ₗ[k] U) i a) := by
    intro i a
    fin_cases i
    · exact mulRight_comp_mapLinear_const S₀ α₀ a
    · rfl
  have h2 : ∀ (i : Fin 2) (a : U),
      (![LinearMap.mulRight k⟦X⟧ (const β₀ : FormalSeries U), mapLinear S₀] :
        Fin 2 → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) i (const a) =
      const ((![LinearMap.mulRight k β₀, S₀] : Fin 2 → U →ₗ[k] U) i a) := by
    intro i a
    fin_cases i
    · exact mulRight_const_const β₀ a
    · exact mapLinear_const S₀ a
  have h3 : ∀ (i : Fin 3) (a : U),
      (![LinearMap.mulRight k⟦X⟧ (const β₀ : FormalSeries U),
          LinearMap.mulRight k⟦X⟧ (const α₀ : FormalSeries U) ∘ₗ mapLinear S₀, LinearMap.id] :
        Fin 3 → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) i (const a) =
      const ((![LinearMap.mulRight k β₀, LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.id] :
        Fin 3 → U →ₗ[k] U) i a) := by
    intro i a
    fin_cases i
    · exact mulRight_const_const β₀ a
    · exact mulRight_comp_mapLinear_const S₀ α₀ a
    · rfl
  have h4 : ∀ (i : Fin 3) (a : U),
      (![LinearMap.mulRight k⟦X⟧ (const α₀ : FormalSeries U) ∘ₗ mapLinear S₀,
          LinearMap.mulRight k⟦X⟧ (const β₀ : FormalSeries U), mapLinear S₀] :
        Fin 3 → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) i (const a) =
      const ((![LinearMap.mulRight k α₀ ∘ₗ S₀, LinearMap.mulRight k β₀, S₀] :
        Fin 3 → U →ₗ[k] U) i a) := by
    intro i a
    fin_cases i
    · exact mulRight_comp_mapLinear_const S₀ α₀ a
    · exact mulRight_const_const β₀ a
    · exact mapLinear_const S₀ a
  constructor
  · intro h
    exact ⟨(mapLinear_one_iff S₀).1 h.map_one, (mapLinear_mul_rev_iff S₀).1 h.map_mul,
      (mapLinear_bijective_iff S₀).1 h.bijective,
      (contraction_map_eq_smul_const_iff _ _ _ (mulLegs_const_tprod _) h1 Δ₀ ε₀ α₀).1
        h.antipode_mul,
      (contraction_map_eq_smul_const_iff _ _ _ (mulLegs_const_tprod _) h2 Δ₀ ε₀ β₀).1
        h.mul_antipode,
      (contraction_const_eq_one_iff _ _ _ (mulLegs_const_tprod _) h3 Φ₀).1 h.assoc,
      (contraction_exists_inverse_iff _ _ _ (mulLegs_const_tprod _) h4 Φ₀).1 h.assoc_inv⟩
  · rintro ⟨hS1, hSmul, hSbij, ha, hb, hΦ, hΨ⟩
    exact
      { map_one := (mapLinear_one_iff S₀).2 hS1
        map_mul := (mapLinear_mul_rev_iff S₀).2 hSmul
        bijective := (mapLinear_bijective_iff S₀).2 hSbij
        antipode_mul :=
          (contraction_map_eq_smul_const_iff _ _ _ (mulLegs_const_tprod _) h1 Δ₀ ε₀ α₀).2 ha
        mul_antipode :=
          (contraction_map_eq_smul_const_iff _ _ _ (mulLegs_const_tprod _) h2 Δ₀ ε₀ β₀).2 hb
        assoc := (contraction_const_eq_one_iff _ _ _ (mulLegs_const_tprod _) h3 Φ₀).2 hΦ
        assoc_inv := (contraction_exists_inverse_iff _ _ _ (mulLegs_const_tprod _) h4 Φ₀).2 hΨ }

end FormalSeries

end Hadic
