import Canon.Lemmas.Hopf.FDRepSemisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The dimension of the category of representations of a finite group

Over an algebraically closed field the endomorphisms of a simple finite-dimensional
representation of an algebra are the scalars (Schur's lemma,
`Hopf.FDRep.isSimpleObject_of_simple`). The group algebra of a group is an involutory Hopf
algebra (`Hopf.isInvolutory_monoidAlgebra`). Together with the results on involutory Hopf
algebras this computes the dimension of the category of finite-dimensional representations, in
the sense of Barrett and Westbury:

* `Hopf.FDRep.categoryDim_eq_finrank_of_simple`: for a finite-dimensional involutory Hopf algebra
  `A` whose dimension is not zero in the ground field and whose simple representations have only
  scalar endomorphisms, the dimension of the category of representations is the dimension of `A`;
* `Hopf.FDRep.isFiniteSemisimpleSpherical_monoidAlgebra`, `Hopf.FDRep.categoryDim_monoidAlgebra`:
  for a finite group `G` and an algebraically closed field in which the order of `G` is not
  zero, the representations form a finite semisimple spherical category, whose dimension is the
  order of `G`.
-/

open CategoryTheory MonoidalCategory HopfAlgebra

universe u v

namespace Hopf

namespace FDRep

section Schur

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- Schur's lemma over an algebraically closed field: the endomorphisms of a simple
finite-dimensional representation are the scalars. -/
theorem isSimpleObject_of_simple [IsAlgClosed k] (M : FDRep k A) [Simple M] :
    IsSimpleObject k M := by
  have hM : Nontrivial M.V := ((simple_iff M).1 inferInstance).1
  refine bijective_algebraMap_end_of_forall_exists_smul (id_ne_zero M) fun f => ?_
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f.1
  refine ⟨a, ?_⟩
  by_contra hne
  have hne' : f - a • 𝟙 M ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
  have := isIso_of_simple (f - a • 𝟙 M) hne'
  have hinj := (bijective_of_isIso (f - a • 𝟙 M)).1
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  refine hx.2 (hinj ?_)
  have h1 : (f - a • 𝟙 M).1 x = f.1 x - a • x := rfl
  rw [h1, hx.apply_eq_smul, sub_self, map_zero]

end Schur

section Involutory

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- The dimension of the category of representations of a finite-dimensional involutory Hopf
algebra `A` whose dimension is not zero in the ground field, with the pivotal structure of `1`,
is the dimension of `A`, provided that the endomorphisms of every simple representation are the
scalars: the squares of the dimensions of the simple representations add up to the dimension
of `A`. -/
theorem categoryDim_eq_finrank_of_simple (hS : ∀ x : A, antipode k (antipode k x) = x)
    (hdim : (Module.finrank k A : k) ≠ 0)
    (hsplit : ∀ M : FDRep k A, Simple M → IsSimpleObject k M) :
    letI := pivotalCategory (isPivotalElem_one_iff.2 hS)
    ∀ [IsAdditiveSpherical k (FDRep k A)],
      IsAdditiveSpherical.categoryDim k (FDRep k A) = (Module.finrank k A : k) := by
  let _ := pivotalCategory (isPivotalElem_one_iff.2 hS)
  intro _
  have hiff := simple_iff_isSimpleObject_of_isInvolutory hS hdim hsplit
  obtain ⟨J₀, hJ₀⟩ := (isFiniteSemisimpleSpherical_of_isInvolutory hS hdim hsplit).1.2.2
  rw [IsAdditiveSpherical.categoryDim_eq_of_complete (fun j => hJ₀.isSimpleObject j) hJ₀.2.1
      (fun X hX => hJ₀.exists_iso hX),
    categoryDim_eq_finrank_of_isInvolutory hS hdim hsplit
      (fun j => (hiff _).2 (hJ₀.isSimpleObject j)) hJ₀.2.1
      (fun X hX => hJ₀.exists_iso ((hiff X).1 hX))]

end Involutory

end FDRep

section GroupAlgebra

variable (k : Type u) [Field k] (G : Type v)

/-- The group algebra of a group is an involutory Hopf algebra: its antipode inverts the elements
of the group. -/
theorem isInvolutory_monoidAlgebra [Group G] : IsInvolutory k (MonoidAlgebra k G) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g a => simp

/-- The dimension of the group algebra of a finite group is the order of the group. -/
theorem finrank_monoidAlgebra [Monoid G] [Finite G] :
    Module.finrank k (MonoidAlgebra k G) = Nat.card G := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← Module.finrank_finsupp_self (R := k) (ι := G)]
  exact (MonoidAlgebra.coeffLinearEquiv k).finrank_eq

/-- The finite-dimensional representations of a finite group `G` over an algebraically closed
field in which the order of `G` is not zero, with the pivotal structure of the unit element of
the group algebra, form a finite semisimple spherical category. -/
theorem FDRep.isFiniteSemisimpleSpherical_monoidAlgebra [Group G] [Finite G] [IsAlgClosed k]
    (hG : (Nat.card G : k) ≠ 0) :
    letI := FDRep.pivotalCategory
      (isPivotalElem_one_iff.2 (isInvolutory_monoidAlgebra k G))
    IsFiniteSemisimpleSpherical k (FDRep k (MonoidAlgebra k G)) :=
  FDRep.isFiniteSemisimpleSpherical_of_isInvolutory (isInvolutory_monoidAlgebra k G)
    (by rw [finrank_monoidAlgebra]; exact hG) fun M _ => FDRep.isSimpleObject_of_simple M

/-- The dimension of the category of finite-dimensional representations of a finite group `G`
over an algebraically closed field in which the order of `G` is not zero, with the pivotal
structure of the unit element of the group algebra, is the order of `G`: the sum of the squares
of the dimensions of the simple representations. -/
theorem FDRep.categoryDim_monoidAlgebra [Group G] [Finite G] [IsAlgClosed k]
    (hG : (Nat.card G : k) ≠ 0) :
    letI := FDRep.pivotalCategory
      (isPivotalElem_one_iff.2 (isInvolutory_monoidAlgebra k G))
    ∀ [IsAdditiveSpherical k (FDRep k (MonoidAlgebra k G))],
      IsAdditiveSpherical.categoryDim k (FDRep k (MonoidAlgebra k G)) = (Nat.card G : k) := by
  let _ := FDRep.pivotalCategory (isPivotalElem_one_iff.2 (isInvolutory_monoidAlgebra k G))
  intro _
  rw [FDRep.categoryDim_eq_finrank_of_simple (isInvolutory_monoidAlgebra k G)
    (by rw [finrank_monoidAlgebra]; exact hG) fun M _ => FDRep.isSimpleObject_of_simple M,
    finrank_monoidAlgebra]

end GroupAlgebra

end Hopf
