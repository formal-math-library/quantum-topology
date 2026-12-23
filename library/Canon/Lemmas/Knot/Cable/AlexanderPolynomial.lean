/-
The normalised Alexander polynomial of a cable.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Knot.Complement
import Canon.Lemmas.Alexander.CableGroup
import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.TameKnotModule

/-!
# The normalised Alexander polynomial of a cable

When the group of a knot `C` is the pushout of the group of a knot `K` and an infinite cyclic
group along `μ ^ p * λ ^ q = c ^ q`, the normalised Alexander polynomials satisfy
`Δ_C(T) = Δ_K(T ^ q) Δ_{T(p,q)}(T)`, here written without division.

## Main results

* `Knot.associated_normalizedAlexander_of_isCablePushout`
-/

noncomputable section

open Metric LaurentPolynomial
open scoped Manifold LaurentPolynomial

namespace Knot

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A symmetric Alexander polynomial of a knot is an order of the Alexander module for either
orientation. -/
theorem isOrderB_module_of_invert_eq {x : K.complement}
    {φ : FundamentalGroup K.complement x →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator (FundamentalGroup K.complement x)) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) (hsymm : invert Δ = Δ) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ := by
  obtain ⟨ψ, hψ, hkerψ, hord⟩ := hΔ.forall_basepoint x
  rcases Alexander.eq_or_eq_inv_of_ker_eq hφ hψ (hker.trans hkerψ.symm) with rfl | rfl
  · exact hord
  · rw [← hsymm]
    exact (Alexander.isOrder_inv_iff φ hφ hψ Δ).2 hord

/-- The Alexander module of a knot is finitely generated. -/
theorem finite_alexanderModule {x : K.complement}
    (φ : FundamentalGroup K.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) := by
  obtain ⟨n, P, ⟨E⟩, -⟩ :=
    Alexander.Module.exists_square_presentation_of_knot K x (MulEquiv.refl _) φ hφ
  exact _root_.Module.Finite.equiv E.symm

/-- **The Alexander polynomial of a cable.**  If the group of `C` is that of `K` with a `q`-th
root of `μ ^ p * λ ^ q` adjoined, the normalised polynomials satisfy
`Δ_C(T) (T ^ p - 1) (T ^ q - 1) = Δ_K(T ^ q) (T ^ (p q) - 1) (T - 1)` up to a unit. -/
theorem associated_normalizedAlexander_of_isCablePushout {x : K.complement} {y : C.complement}
    {φ : FundamentalGroup K.complement x →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator (FundamentalGroup K.complement x))
    {μ l : FundamentalGroup K.complement x} (hμ : φ μ = Multiplicative.ofAdd 1) (hl : φ l = 1)
    (hμl : Commute μ l) {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p.Coprime q)
    {j : FundamentalGroup K.complement x →* FundamentalGroup C.complement y}
    {c : FundamentalGroup C.complement y}
    (hP : Alexander.IsCablePushout j c (μ ^ (p : ℤ) * l ^ (q : ℤ)) (q : ℤ))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    {ΔC : ℤ[T;T⁻¹]} (hΔC : Alexander.IsNormalizedAlexanderPolynomial C.complement ΔC) :
    Associated (ΔC * ((T (p : ℤ) - 1) * (T (q : ℤ) - 1)))
      (AddMonoidAlgebra.mapDomain (fun i => (q : ℤ) * i) Δ *
        ((T ((p : ℤ) * q) - 1) * (T 1 - 1))) := by
  have hm : φ (μ ^ (p : ℤ) * l ^ (q : ℤ)) = Multiplicative.ofAdd (p : ℤ) := by
    rw [map_mul, map_zpow, map_zpow, hμ, hl, one_zpow, mul_one, ← Int.ofAdd_mul, one_mul]
  have := finite_alexanderModule φ hφ
  have hpq' : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hpq
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨ψ, hψj, hψc⟩ := Alexander.exists_cableHom hP hm
  obtain ⟨D, hD, -⟩ := Alexander.exists_elementaryIdeal_one_torusGroup hpq' hp' hq'
  have hD' : Associated (D * ((T (p : ℤ) - 1) * (T (q : ℤ) - 1)))
      ((T ((p : ℤ) * q) - 1) * (T 1 - 1)) := by
    refine Associated.of_eq ?_
    rw [← Alexander.geom_mul (p : ℤ), ← Alexander.geom_mul (q : ℤ),
      ← Alexander.geom_mul ((p : ℤ) * q), ← hD]
    ring
  have h0 : Δ ≠ 0 := by
    rintro rfl
    have h := hΔ.2.2
    rw [map_zero] at h
    exact zero_ne_one h
  have hC := Alexander.IsAlexanderPolynomialOfGroup.cable hψj hψc hP hφ hμ hker hm
    (Alexander.crossClass_zpow_mul_zpow_eq_zero φ hφ μ hμ hker hμl _ _) hpq' hq'
    (isOrderB_module_of_invert_eq hφ hker hΔ.1 hΔ.2.1) h0
    ((Alexander.isOrder_module_torusGroupHom_iff hpq' hp' hq' D).2 hD')
  have hassoc : Associated ΔC (LaurentPolynomial.expandHom (q : ℤ) Δ * D) := by
    rcases hC.associated_or (hΔC.1.forall_basepoint y) with h | h
    · exact h.symm
    · rw [hΔC.2.1] at h
      exact h.symm
  have h2 := hassoc.mul_right ((T (p : ℤ) - 1) * (T (q : ℤ) - 1))
  rw [mul_assoc] at h2
  exact h2.trans (hD'.mul_left _)

end Knot
