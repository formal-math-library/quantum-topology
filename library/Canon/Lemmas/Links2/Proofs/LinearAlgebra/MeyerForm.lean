import Canon.Lemmas.LinearAlgebra.MeyerSignature
import Canon.Published2.LinearAlgebra.MeyerForm

/-!
# Meyer's form: the proofs' version and the official one

The proofs on signatures attach to two automorphisms `A` and `B` of a real vector space with a
bilinear form `ω` the space `LinearMap.BilinForm.meyerSpace A B` and the form
`LinearMap.BilinForm.meyerForm ω A B` on it.  These are the official `Published2.Meyer.space A B`
and `Published2.Meyer.form ω A B`, which are defined over every commutative ring.

## Main results

* `Published2.Links.Meyer.meyerSpace_eq_space`
* `Published2.Links.Meyer.meyerForm_eq_form`
-/

open LinearMap.BilinForm (meyerSpace meyerForm)

namespace Published2.Links.Meyer

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Meyer's spaces are equal**, for all automorphisms `A` and `B` of every real vector space. -/
theorem meyerSpace_eq_space (A B : V ≃ₗ[ℝ] V) : meyerSpace A B = Published2.Meyer.space A B :=
  rfl

/-- **Meyer's forms are equal** on this space, for all automorphisms `A` and `B` of every real
vector space and every bilinear form `ω`. -/
theorem meyerForm_eq_form (ω : LinearMap.BilinForm ℝ V) (A B : V ≃ₗ[ℝ] V) (p q : meyerSpace A B) :
    meyerForm ω A B p q =
      Published2.Meyer.form ω A B (LinearEquiv.ofEq _ _ (meyerSpace_eq_space A B) p)
        (LinearEquiv.ofEq _ _ (meyerSpace_eq_space A B) q) :=
  rfl

end Published2.Links.Meyer
