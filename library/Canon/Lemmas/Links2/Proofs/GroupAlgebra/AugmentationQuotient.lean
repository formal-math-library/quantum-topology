/-
The augmentation quotients of a group algebra, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.GroupAlgebra.AssociatedGraded

/-!
# Augmentation quotients

The quotient of the `n`-th power of the augmentation ideal of a group algebra by the next power is
formed in the proofs (`Canon.AugmentationQuotient`) from the same submodules as in the official
notion (`Published2.AugmentationGraded.Piece`).  So the two quotients are isomorphic modules, for
every group, every commutative ring and every `n`, and an element of the power has the same class in
both.

## Main definitions and results

* `Published2.Links.GroupAlgebra.quotientEquiv`: the isomorphism.
* `Published2.Links.GroupAlgebra.quotientEquiv_mk`: the classes of elements.
-/

noncomputable section

namespace Published2.Links.GroupAlgebra

variable (R : Type*) [CommRing R] (G : Type*) [Group G]

/-- The powers of the augmentation ideal in the proofs are those of the official ideal. -/
theorem augmentationPower_eq_restrictScalars (n : ℕ) : Canon.augmentationPower R G n =
    (MonoidAlgebra.augmentationIdealB R G ^ n).restrictScalars R :=
  (congrFun (augmentationPower_eq R G) n).trans
    (MonoidAlgebra.augmentationIdeal_pow_restrictScalars n).symm

/-- **Augmentation quotients.**  The quotient of the `n`-th power of the augmentation ideal by the
next one in the proofs is isomorphic to the official one. -/
def quotientEquiv (n : ℕ) :
    Canon.AugmentationQuotient R G n ≃ₗ[R] AugmentationGraded.Piece R G n :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofEq _ _ (augmentationPower_eq_restrictScalars R G n)) <| SetLike.ext fun x =>
      (Submodule.mem_map_equiv _).trans
        (SetLike.ext_iff.1 (augmentationPower_eq_restrictScalars R G (n + 1)) x.1)

variable {R G}

/-- The isomorphism takes the class of an element to the official class of the same element. -/
theorem quotientEquiv_mk (n : ℕ) (x : Canon.augmentationPower R G n) :
    quotientEquiv R G n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, augmentationPower_eq_restrictScalars R G n ▸ x.2⟩ :=
  rfl

end Published2.Links.GroupAlgebra
