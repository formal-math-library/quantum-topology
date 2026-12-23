/-
Isomorphisms of graded completions.
-/
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.RingTheory.GradedCompletion

/-!
# Isomorphisms of graded completions

An isomorphism of graded algebras that carries every graded piece onto the graded piece of the same
degree acts on the formal sums of elements of the pieces, term by term.
-/

noncomputable section

namespace Published3

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}

/-- An isomorphism that respects the degrees keeps the degree, as a homomorphism. -/
theorem toAlgHom_mem (e : A ≃ₐ[R] B) (h : ∀ a d, e a ∈ ℬ d ↔ a ∈ 𝒜 d) (d : ℕ) (a : A)
    (ha : a ∈ 𝒜 d) : e.toAlgHom a ∈ ℬ d :=
  (h a d).2 ha

/-- Its inverse keeps the degree, as a homomorphism. -/
theorem symm_toAlgHom_mem (e : A ≃ₐ[R] B) (h : ∀ a d, e a ∈ ℬ d ↔ a ∈ 𝒜 d) (d : ℕ) (b : B)
    (hb : b ∈ ℬ d) : e.symm.toAlgHom b ∈ 𝒜 d :=
  (h (e.symm b) d).1 ((e.apply_symm_apply b).symm ▸ hb)

variable [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]

/-- The isomorphism of graded completions given, term by term, by an isomorphism of algebras that
carries each graded piece onto the one of the same degree. -/
def gradedCompletionEquiv (e : A ≃ₐ[R] B) (h : ∀ a d, e a ∈ ℬ d ↔ a ∈ 𝒜 d) :
    GradedCompletion 𝒜 ≃ₐ[R] GradedCompletion ℬ :=
  AlgEquiv.ofAlgHom (GradedCompletion.map e.toAlgHom (toAlgHom_mem e h))
    (GradedCompletion.map e.symm.toAlgHom (symm_toAlgHom_mem e h))
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact e.apply_symm_apply _)
    (AlgHom.ext fun x => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact e.symm_apply_apply _)

/-- The terms of an image are the images of the terms. -/
theorem component_gradedCompletionEquiv (e : A ≃ₐ[R] B) (h : ∀ a d, e a ∈ ℬ d ↔ a ∈ 𝒜 d)
    (x : GradedCompletion 𝒜) (d : ℕ) :
    GradedCompletion.component ℬ d (gradedCompletionEquiv e h x) =
      e (GradedCompletion.component 𝒜 d x) :=
  GradedCompletion.component_map e.toAlgHom (toAlgHom_mem e h) d x

end Published3

end
