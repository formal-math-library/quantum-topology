/-
The completed associated graded algebra of a group algebra, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.GradedCompletion.Completions
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Realisation
import Canon.Published2.AugmentationGraded

/-!
# The associated graded algebra of a group algebra

The powers of the augmentation ideal of a group algebra are the same submodules in the proofs and
officially.  So the completed associated graded algebras for this filtration are isomorphic, for
every group and over every commutative ring, and an element of the `n`-th power has the same class
of degree `n` in both.

## Main definitions and results

* `Published2.Links.GroupAlgebra.augmentationPower_eq`: the powers of the augmentation ideal.
* `Published2.Links.GroupAlgebra.gradedEquiv`: the isomorphism of algebras.
* `Published2.Links.GroupAlgebra.gradedEquiv_gradedClass`: the classes of elements.
-/

noncomputable section

namespace Published2.Links.GroupAlgebra

open _root_.GroupAlgebra (augPow augSub cls reesIdeal)

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The powers of the augmentation ideal of a group algebra are the same submodules. -/
theorem augmentationPower_eq : Canon.augmentationPower R G = augPow R G := by
  have h1 : Canon.augmentationPower R G 1 = augPow R G 1 :=
    Canon.augmentationPower_one.trans (_root_.GroupAlgebra.augPow_one R G).symm
  have h2 : ∀ n, augPow R G (n + 1) = augSub R G ^ (n + 1) := by
    intro n
    induction n with
    | zero => rw [_root_.GroupAlgebra.augPow_one, pow_one]
    | succ n ih => rw [_root_.GroupAlgebra.augPow_succ, ih, ← pow_succ']
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    induction n with
    | zero => exact h1
    | succ n ih =>
      rw [h2, pow_succ, ← h2, ← ih]
      rfl

/-- The elements of the powers of the augmentation ideal are the same. -/
theorem mem_augPow_iff (n : ℕ) (x : MonoidAlgebra R G) :
    x ∈ augPow R G n ↔ x ∈ Canon.augmentationPower R G n :=
  (SetLike.ext_iff.1 (congrFun (augmentationPower_eq R G) n) x).symm

/-- The algebras of series whose term of index `n` lies in the `n`-th power of the augmentation
ideal are the same. -/
def reesEquiv : Canon.gradedCompletion (Canon.augmentationPower R G) ≃ₐ[R]
    GradedCompletion (augPow R G) :=
  Completion.equiv AlgEquiv.refl (mem_augPow_iff R G)

/-- The terms of a series are kept. -/
theorem component_reesEquiv (n : ℕ) (x : Canon.gradedCompletion (Canon.augmentationPower R G)) :
    GradedCompletion.component (augPow R G) n (reesEquiv R G x) =
      Canon.GradedCompletion.component n x :=
  Completion.component_equiv n x

/-- A series goes to the ideal of the series whose term of index `n` lies in the power `n + 1`
exactly when it comes from that ideal. -/
theorem reesEquiv_mem_reesIdeal (x : Canon.gradedCompletion (Canon.augmentationPower R G)) :
    reesEquiv R G x ∈ reesIdeal R G ↔ x ∈ Canon.raisedIdeal R G :=
  forall_congr' fun n => by
    rw [component_reesEquiv, mem_augPow_iff]

/-- The isomorphism carries the one ideal to the other. -/
theorem reesIdeal_eq_map : reesIdeal R G =
    (Canon.raisedIdeal R G).map (reesEquiv R G : _ →+* GradedCompletion (augPow R G)) := by
  refine le_antisymm (fun y hy => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
  · obtain ⟨x, rfl⟩ := (reesEquiv R G).surjective y
    exact Ideal.mem_map_of_mem _ ((reesEquiv_mem_reesIdeal R G x).1 hy)
  · exact Ideal.mem_comap.2 ((reesEquiv_mem_reesIdeal R G x).2 hx)

/-- **The completed associated graded algebra** of a group algebra in the proofs is isomorphic to
the official one, for every group and over every commutative ring. -/
def gradedEquiv :
    Canon.GradedQuotient R G ≃ₐ[R] AugmentationGraded.CompletedAlgebra R G :=
  Ideal.quotientEquivAlg _ _ (reesEquiv R G) (reesIdeal_eq_map R G)

variable {R G}

/-- The isomorphism on the class of a series. -/
theorem gradedEquiv_mk (x : Canon.gradedCompletion (Canon.augmentationPower R G)) :
    gradedEquiv R G (Ideal.Quotient.mk (Canon.raisedIdeal R G) x) =
      Ideal.Quotient.mk (reesIdeal R G) (reesEquiv R G x) :=
  Ideal.quotientEquivAlg_mk _ (reesEquiv R G) (reesIdeal_eq_map R G) x

/-- The series with one term. -/
theorem reesEquiv_of (n : ℕ) (x : Canon.augmentationPower R G n) :
    reesEquiv R G (Canon.GradedCompletion.of n x) =
      GradedCompletion.ofHomogeneous (augPow R G) n ⟨x, (mem_augPow_iff R G n x).2 x.2⟩ := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_reesEquiv, Canon.GradedCompletion.component_of,
    GradedCompletion.component_ofHomogeneous]

/-- The class of degree `n` of an element of the `n`-th power of the augmentation ideal goes to the
official class of the same element. -/
theorem gradedEquiv_gradedClass (n : ℕ) (x : Canon.augmentationPower R G n) :
    gradedEquiv R G (Canon.gradedClass n x) =
      cls R G n ⟨x, (mem_augPow_iff R G n x).2 x.2⟩ := by
  rw [Canon.gradedClass, gradedEquiv_mk, reesEquiv_of]
  rfl

end Published2.Links.GroupAlgebra
