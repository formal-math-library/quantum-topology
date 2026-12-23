/-
The Gaussian conjugations of the genus two spherical DAHA are the official adjoint actions.
-/
import Canon.Lemmas.DAHA.GenusTwo.MacdonaldUnique
import Canon.Lemmas.DAHA.GenusTwo.TwistFamily

/-!
# The twists of the A loops

For generic parameters the proofs define the twist of the loop `A k` of the genus two spherical
DAHA as the conjugation by a Gaussian operator, on a basis of eigenvectors.  The official
`GenusTwoDAHA.IsAAutomorphism` is the adjoint action of an operator on the Macdonald polynomials.
The two are the same wherever the second exists, that is for all generic parameters at which the
bracket `[-1, 2]` does not vanish; at the others there are no Macdonald polynomials.

## Main statements

* `Published2.Links.ATwist.qtBracket_ne_zero`: the condition for Macdonald polynomials.
* `Published2.Links.ATwist.isAAutomorphism_iff`: the official adjoint actions.
* `Published2.Links.ATwist.eq_twistA_iff`: the twists are their restrictions.
-/

namespace Published2.Links.ATwist

open GenusTwoDAHA

variable {K : Type*} [Field K] [CharZero K] {u w : Kˣ}

/-- If there is a family of Macdonald polynomials, the bracket `[-1, 2]` does not vanish: otherwise
the Pieri rule would say that `x + x⁻¹` is zero. -/
theorem qtBracket_ne_zero {Ψ : (Fin 3 → ℤ) → RatFun K} (h : IsMacdonaldFamily u w Ψ) :
    qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0 := by
  intro h0
  have hb : bracket u w (-2) 4 = 0 := by
    have := bracket_two_mul u w (-1) 2
    rwa [h0, zero_div] at this
  have hrule := h.2.2.1 0 ⟨fun _ => le_rfl, fun _ => le_rfl, by simp⟩ 0
  rw [h.2.1, mul_one] at hrule
  have hx : (X 0 + (X 0)⁻¹ : RatFun K) = 0 := by
    rw [hrule, pieriRightSide]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [pieriCoefficient, hb]
  have := aeval_symVar_injective (K := K) (a₁ := MvPolynomial.X 0) (a₂ := 0)
    (by rw [MvPolynomial.aeval_X, map_zero]; exact hx)
  exact MvPolynomial.X_ne_zero 0 this

/-- For generic parameters the official adjoint action `a_k` exists exactly when the bracket
`[-1, 2]` does not vanish.  It is then the conjugation by the Gaussian operator of the proofs, and
it belongs to their Macdonald polynomials alone. -/
theorem isAAutomorphism_iff (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3)
    {Ψ : (Fin 3 → ℤ) → symmetricPolynomials K}
    {α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)} :
    IsAAutomorphism u w Ψ k α ↔ qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0 ∧
      Ψ = macdonaldElement u w ∧ α = gaussianConj h k := by
  constructor
  · intro hα
    have h₂ := qtBracket_ne_zero hα.1
    have hα' := isAAutomorphism_gaussianConj h h₂ k
    exact ⟨h₂, funext fun j => Subtype.ext (congrFun (hα.1.unique hα'.1) j), hα.unique hα'⟩
  · rintro ⟨h₂, rfl, rfl⟩
    exact isAAutomorphism_gaussianConj h h₂ k

/-- For generic parameters, an automorphism of the spherical DAHA is the twist of the loop `A k` in
the proofs exactly when it is the restriction of the official adjoint action `a_k`, for every such
action. -/
theorem eq_twistA_iff (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {k : Fin 3}
    {Ψ : (Fin 3 → ℤ) → symmetricPolynomials K}
    {α : Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K)}
    (hα : IsAAutomorphism u w Ψ k α) {τ : sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w} :
    τ = twistA h k ↔ ∀ a, (τ a : Module.End K (symmetricPolynomials K)) =
      α (a : Module.End K (symmetricPolynomials K)) := by
  obtain ⟨-, -, rfl⟩ := (isAAutomorphism_iff h k).1 hα
  refine ⟨?_, fun hτ => AlgEquiv.ext fun a => Subtype.ext (hτ a)⟩
  rintro rfl a
  rfl

end Published2.Links.ATwist
