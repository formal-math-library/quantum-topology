/-
The one-dimensional comodule of a group-like element.
-/
import Canon.Comodule.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The comodule of a group-like element

* `Published2.GroupFunctor.groupLikeLine a ha`: the coaction `c ↦ c ⊗ a` on the ground field, for a
  group-like element `a` of a coalgebra.
* `Published2.GroupFunctor.isGroupLikeElem_T`: the variable of the Laurent polynomials is
  group-like.
-/

universe u

open TensorProduct

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [Field k] {H : Type u} [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- The comodule on the ground field in which a group-like element `a` coacts by `c ↦ c ⊗ a`. -/
def groupLikeLine (a : H) (ha : IsGroupLikeElem k a) : Comod.{u, u, u} k H where
  carrier := k
  coact := (TensorProduct.mk k k H).flip a
  coassoc := by
    ext
    simp [ha.comul_eq_tmul_self]
  counit := by
    ext
    simp [ha.counit_eq_one]

theorem groupLikeLine_coact (a : H) (ha : IsGroupLikeElem k a) (c : k) :
    (groupLikeLine a ha).coact c = c ⊗ₜ[k] a := rfl

/-- The variable of the Laurent polynomials is group-like. -/
theorem isGroupLikeElem_T (k : Type u) [Field k] :
    IsGroupLikeElem k (LaurentPolynomial.T 1 : LaurentPolynomial k) :=
  AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (1 : ℤ)

end Published2.GroupFunctor
