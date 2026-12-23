import Canon.Published2.PoissonDerivations

/-!
# Poisson structures of commuting derivations

The constant Poisson structure of a family of commuting derivations and an alternating matrix is the
Poisson algebra of the family, and the Poisson structure of two commuting derivations with a
coefficient is the Poisson algebra of the pair.

## Main results

* `Published2.Links.Poisson.constant_eq`, `Published2.Links.Poisson.planar_eq`
* `Published2.Links.Poisson.constant_bracket_eq_planar`: for two derivations and a scalar
  coefficient the two structures agree.
-/

namespace Published2.Links.Poisson

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The bracket of a constant bivector is the bracket of the family of derivations. -/
theorem bracket_eq {ι : Type*} [Fintype ι] (δ : ι → Derivation R A A) (Ω : ι → ι → R) :
    PoissonDerivations.bracket δ Ω = PoissonAlgebra.familyBracket δ Ω :=
  rfl

/-- The constant Poisson structure is the Poisson algebra of the family of derivations. -/
theorem constant_eq {ι : Type*} [Fintype ι] (δ : ι → Derivation R A A) (Ω : ι → ι → R)
    (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0)
    (hδ : ∀ i j a, δ i (δ j a) = δ j (δ i a)) :
    PoissonDerivations.constant δ hδ Ω hΩ hΩ₀ = PoissonAlgebra.ofDerivationFamily δ Ω hΩ hΩ₀ hδ :=
  rfl

/-- The Poisson structure of two commuting derivations is the Poisson algebra of the pair. -/
theorem planar_eq (D₁ D₂ : Derivation R A A) (hD : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (h : A) :
    PoissonDerivations.planar D₁ D₂ hD h = PoissonAlgebra.ofCommutingDerivations D₁ D₂ hD h :=
  rfl

/-- For two derivations the constant structure of a matrix is the planar one of its entry. -/
theorem constant_bracket_eq_planar (D : Fin 2 → Derivation R A A)
    (hD : ∀ i j a, D i (D j a) = D j (D i a)) (Ω : Fin 2 → Fin 2 → R)
    (hΩ : ∀ i j, Ω i j = -Ω j i) (hΩ₀ : ∀ i, Ω i i = 0) :
    (PoissonDerivations.constant D hD Ω hΩ hΩ₀).bracket =
      (PoissonDerivations.planar (D 0) (D 1) (hD 0 1) (algebraMap R A (Ω 0 1))).bracket := by
  refine LinearMap.ext₂ fun a b => (PoissonAlgebra.familyBracket_apply D Ω a b).trans ?_
  simp only [Fin.sum_univ_two, hΩ₀, hΩ 1 0, zero_smul, zero_add, add_zero, neg_smul]
  rw [← sub_eq_add_neg, ← smul_sub, Algebra.smul_def]
  rfl

end Published2.Links.Poisson
