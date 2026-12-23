import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.SharedLemmasB.Proofs.MultivariableAlexander

/-!
# Symmetrised Alexander polynomials of the group of a link

`Canon.IsSymmetrisedAlexanderPolynomial φ` is defined for a group with a homomorphism `φ` to a
lattice, from the first homology of the group with coefficients in the Laurent polynomials.
`Knot.Link.IsSymmetrizedAlexanderPolynomial` is defined for a link in the 3-sphere, from the
commutator subgroup of its group made abelian.  The two agree on the group of every link.

## Main results

* `Published2.Links.Alexander.isMultivariableAlexanderPolynomial_iff`: before symmetrising, the
  polynomials of the group are those of the link with all variables inverted.
* `Published2.Links.Alexander.isSymmetrisedAlexanderPolynomial_iff`: the symmetrised polynomials
  of the group are those of the link.
-/

open AddMonoidAlgebra Metric
open scoped Manifold

namespace Published2.Links.Alexander

variable {n : ℕ}

/-- Inverting all variables in a monomial times a polynomial with integral exponents. -/
theorem mapDomain_neg_single_mul (s : Fin n → ℚ) (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    mapDomain (fun v : Fin n → ℚ => -v)
        (single s (1 : ℤ) * mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ) =
      single (-s) (1 : ℤ) * mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ))
        (mapDomain (fun v : Fin n → ℤ => -v) Δ) := by
  refine (mapDomain_mul (R := ℤ) (negAddMonoidHom : (Fin n → ℚ) →+ (Fin n → ℚ)) _ _).trans ?_
  show mapDomain (fun v : Fin n → ℚ => -v) _ * mapDomain (fun v : Fin n → ℚ => -v) _ = _
  rw [mapDomain_single, mapDomain_mapDomain', mapDomain_mapDomain']
  congr 2

/-- A monomial times a polynomial `Δ` that is symmetric up to sign is a monomial times `± Δ` with
all variables inverted. -/
theorem eq_single_neg_mul {p : AddMonoidAlgebra ℤ (Fin n → ℚ)} {s : Fin n → ℚ}
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (hp : p = single s (1 : ℤ) * mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ)
    (hs : mapDomain (fun v : Fin n → ℚ => -v) p = p ∨
      mapDomain (fun v : Fin n → ℚ => -v) p = -p) :
    ∃ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ), (Δ' = Δ ∨ Δ' = -Δ) ∧
      p = single (-s) (1 : ℤ) * mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ))
        (mapDomain (fun v : Fin n → ℤ => -v) Δ') := by
  rcases hs with h | h
  · exact ⟨Δ, Or.inl rfl, by rw [← mapDomain_neg_single_mul, ← hp, h]⟩
  · refine ⟨-Δ, Or.inr rfl, ?_⟩
    rw [mapDomain_neg', mapDomain_neg', mul_neg, ← mapDomain_neg_single_mul, ← hp, h, neg_neg]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {x : L.complement}
  {φ : FundamentalGroup L.complement x →* Multiplicative (Fin n → ℤ)}

/-- A homomorphism of the group of a link in the 3-sphere to `ℤⁿ` that sends every meridian of the
`i`-th component to the `i`-th basis vector is the abelianisation. -/
theorem surjective_and_ker_eq
    (hφ : ∀ i g, L.IsMeridian i g → φ g = Multiplicative.ofAdd (Pi.single i 1)) :
    Function.Surjective φ ∧ φ.ker = commutator (FundamentalGroup L.complement x) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨ψ, hs, hk, hm⟩ := L.exists_monoidHom_meridian x
  obtain ⟨T, -, ho, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hT : ∀ i, L.IsMeridian i (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath _ x) (T.meridianClass i)) := fun i => ⟨T, ho, _, rfl⟩
  obtain rfl : φ = ψ := Alexander.eq_of_apply_eq_single ψ φ
    (hk.le.trans (Abelianization.commutator_subset_ker φ)) _ (fun i => hm i _ (hT i))
    fun i => hφ i _ (hT i)
  exact ⟨hs, hk⟩

/-- Let `φ` be the homomorphism of the group of a link in the 3-sphere to `ℤⁿ` that sends every
meridian of the `i`-th component to the `i`-th basis vector.  The orders of the first homology of
the group with coefficients twisted by `φ` are the multivariable Alexander polynomials of the link
with all variables inverted. -/
theorem isMultivariableAlexanderPolynomial_iff
    (hφ : ∀ i g, L.IsMeridian i g → φ g = Multiplicative.ofAdd (Pi.single i 1))
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    Canon.IsMultivariableAlexanderPolynomial φ Δ ↔
      L.IsMultivariableAlexanderPolynomial (mapDomain (fun v => -v) Δ) := by
  obtain ⟨hs, hk⟩ := surjective_and_ker_eq hφ
  rw [SharedLemmasB.MultivariableAlexander.isMultivariableAlexanderPolynomial_iff φ hs]
  refine ⟨fun h => ⟨x, φ, hs, hk, hφ, h⟩, fun h => ?_⟩
  have := isGCDMonoid_int_pi n
  obtain ⟨Δ₁, h₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := Alexander.MultiModule φ hs)
  exact h₁.of_associated (Knot.Link.IsMultivariableAlexanderPolynomial.associated_sphere
    ⟨x, φ, hs, hk, hφ, h₁⟩ h)

/-- **The two notions of a symmetrised Alexander polynomial agree on links.**  Let `φ` be the
homomorphism of the group of a link in the 3-sphere to `ℤⁿ` that sends every meridian of the
`i`-th component to the `i`-th basis vector.  The symmetrised Alexander polynomials of the group
with `φ` are the symmetrised multivariable Alexander polynomials of the link. -/
theorem isSymmetrisedAlexanderPolynomial_iff
    (hφ : ∀ i g, L.IsMeridian i g → φ g = Multiplicative.ofAdd (Pi.single i 1))
    (p : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    Canon.IsSymmetrisedAlexanderPolynomial φ p ↔ L.IsSymmetrizedAlexanderPolynomial p := by
  constructor
  · rintro ⟨⟨Δ, k, hΔ, hp⟩, hs⟩
    obtain ⟨Δ', h, hp'⟩ := eq_single_neg_mul hp hs
    have h0 := (isMultivariableAlexanderPolynomial_iff hφ Δ).1 hΔ
    refine ⟨_, _, ?_, hp', hs⟩
    rcases h with rfl | rfl
    · exact h0
    · exact h0.of_associated ⟨-1, by simp [mapDomain_neg']⟩
  · intro h
    obtain ⟨Δ, a, hΔ, hp⟩ := h.exists_int
    obtain ⟨-, -, -, -, hs⟩ := h
    obtain ⟨Δ', h', hp'⟩ := eq_single_neg_mul hp hs
    refine ⟨⟨mapDomain (fun v => -v) Δ', -a, ?_, ?_⟩, hs⟩
    · rw [isMultivariableAlexanderPolynomial_iff hφ, mapDomain_neg_mapDomain_neg]
      rcases h' with rfl | rfl
      · exact hΔ
      · exact hΔ.of_associated ⟨-1, by simp⟩
    · rw [hp', Canon.rationalExponents]
      congr 2
      funext i
      simp [neg_div]

end Published2.Links.Alexander
