import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Other.Proofs.FiniteType.GradedCompletion
import Canon.RingTheory.GradedCompletionExp

/-!
# The two completions of a graded algebra

The proofs complete a graded algebra to the algebra of the series whose coefficient of index `n` has
degree `n` (`Canon.gradedCompletion`), and so does the official notion (`GradedCompletion`). An
isomorphism of graded algebras gives an isomorphism from the completion of the proofs to the
official one, and it carries exponentials to exponentials.

## Main statements

* `Published2.Links.Completion.equiv`: the isomorphism, with `component_equiv`.
* `Published2.Links.Completion.equiv_exp`: it respects the exponential of a series without constant
  term.
-/

noncomputable section

namespace Published2.Links.Completion

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]

variable (𝒜) in
/-- The two completions of a graded algebra are the same algebra of series. -/
theorem gradedCompletion_eq : Canon.gradedCompletion 𝒜 = GradedCompletion 𝒜 :=
  SetLike.ext fun _ => Iff.rfl

omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] in
theorem map_mem {φ : A ≃ₐ[R] B} (hφ : ∀ n a, φ a ∈ ℬ n ↔ a ∈ 𝒜 n) (n : ℕ) (a : A)
    (ha : a ∈ 𝒜 n) : (φ : A →ₐ[R] B) a ∈ ℬ n :=
  (hφ n a).2 ha

omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] in
theorem map_symm_mem {φ : A ≃ₐ[R] B} (hφ : ∀ n a, φ a ∈ ℬ n ↔ a ∈ 𝒜 n) (n : ℕ) (b : B)
    (hb : b ∈ ℬ n) : (φ.symm : B →ₐ[R] A) b ∈ 𝒜 n :=
  (hφ n _).1 ((φ.apply_symm_apply b).symm ▸ hb)

/-- The isomorphism from the completion of the proofs to the official one that is induced by an
isomorphism of graded algebras. -/
def equiv (φ : A ≃ₐ[R] B) (hφ : ∀ n a, φ a ∈ ℬ n ↔ a ∈ 𝒜 n) :
    Canon.gradedCompletion 𝒜 ≃ₐ[R] GradedCompletion ℬ :=
  (Subalgebra.equivOfEq _ _ (gradedCompletion_eq 𝒜)).trans <|
    AlgEquiv.ofAlgHom (GradedCompletion.map (φ : A →ₐ[R] B) (map_mem hφ))
      (GradedCompletion.map (φ.symm : B →ₐ[R] A) (map_symm_mem hφ))
      (AlgHom.ext fun x => GradedCompletion.ext fun n => by
        rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
        exact φ.apply_symm_apply _)
      (AlgHom.ext fun x => GradedCompletion.ext fun n => by
        rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
        exact φ.symm_apply_apply _)

variable {φ : A ≃ₐ[R] B} {hφ : ∀ n a, φ a ∈ ℬ n ↔ a ∈ 𝒜 n}

/-- The terms of the image of a series are the images of its terms. -/
theorem component_equiv (n : ℕ) (x : Canon.gradedCompletion 𝒜) :
    GradedCompletion.component ℬ n (equiv φ hφ x) = φ (Canon.GradedCompletion.component n x) :=
  GradedCompletion.component_map (φ : A →ₐ[R] B) (map_mem hφ) n
    (Subalgebra.equivOfEq _ _ (gradedCompletion_eq 𝒜) x)

section Exp

variable {R A B : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {ℬ : ℕ → Submodule R B} [SetLike.GradedMonoid ℬ]
  {φ : A ≃ₐ[R] B} {hφ : ∀ n a, φ a ∈ ℬ n ↔ a ∈ 𝒜 n}

/-- The exponential of a series without constant term is the same in the two completions. -/
theorem equiv_exp (x : Canon.gradedCompletion 𝒜) (hx : Canon.GradedCompletion.component 0 x = 0) :
    equiv φ hφ (Canon.GradedCompletion.exp x hx) = GradedCompletion.exp (equiv φ hφ x) := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_equiv, Canon.GradedCompletion.exp, Canon.GradedCompletion.component_evalSeries,
    map_sum]
  refine Eq.trans ?_ (PowerSeries.coeff_mk n fun d => ∑ k ∈ Finset.range (d + 1),
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) •
      PowerSeries.coeff d ((equiv φ hφ x : PowerSeries B) ^ k)).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← component_equiv (hφ := hφ), map_pow, PowerSeries.coeff_exp, one_div]
  rfl

end Exp

end Published2.Links.Completion
