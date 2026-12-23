import Canon.Lemmas.Alexander.Split
import Canon.Published.Alexander.SplitExtension

/-!
# The Alexander module of a split extension

The infinite cyclic group acts on a group `N` through `θ`. The Alexander module of `N ⋊ ℤ` is
identified with the abelianisation of `N` in two places. `Published.Alexander.splitExtensionEquiv θ`
uses the quotient of `N` by its commutator subgroup, the module
`Published.Alexander.monodromyModule θ`. `Alexander.Module.ofSplit` uses any module `A` over the
Laurent polynomials with a surjective homomorphism `f : N → A` whose kernel is the commutator
subgroup and that respects the action.

## Main results

* `Published.Links.SplitExtension.ofSplit_eq`: the second isomorphism is the first, followed by the
  isomorphism from the quotient to `A` that `f` induces.
* `Published.Links.SplitExtension.ofSplit_toMonodromyModule`: when `A` is the quotient itself, the
  two isomorphisms are equal.
-/

open LaurentPolynomial SemidirectProduct Published.Alexander

namespace Published.Links.SplitExtension

variable {N : Type*} [Group N] (θ : Multiplicative ℤ →* MulAut N)

/-- The homomorphism from a group `N` to its monodromy module, written multiplicatively: it sends an
element to its class in the abelianisation. -/
def toMonodromyModule : N →* Multiplicative (monodromyModule θ) :=
  show N →* Multiplicative (Additive (Abelianization N)) from Abelianization.of

theorem toMonodromyModule_smul (n : Multiplicative ℤ) (x : N) :
    (toMonodromyModule θ (θ n x)).toAdd =
      (T n.toAdd : ℤ[T;T⁻¹]) • (toMonodromyModule θ x).toAdd :=
  (monodromyModule_T_smul θ n.toAdd (toMonodromyModule θ x).toAdd).symm

theorem toMonodromyModule_surjective : Function.Surjective (toMonodromyModule θ) :=
  QuotientGroup.mk_surjective

theorem ker_toMonodromyModule : (toMonodromyModule θ).ker = commutator N :=
  QuotientGroup.ker_mk' (commutator N)

/-- When the abelianisation of `N` is the quotient by the commutator subgroup, the isomorphism
`Alexander.Module.ofSplit` is `Published.Alexander.splitExtensionEquiv`. -/
theorem ofSplit_toMonodromyModule :
    Alexander.Module.ofSplit θ (toMonodromyModule θ) (toMonodromyModule_smul θ)
      (toMonodromyModule_surjective θ) (ker_toMonodromyModule θ) = splitExtensionEquiv θ := by
  apply LinearEquiv.toLinearMap_injective
  exact Alexander.Module.linearMap_ext _ _ fun k => rfl

variable {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]

/-- The isomorphism `Alexander.Module.ofSplit` from the Alexander module of `N ⋊ ℤ` to an
abelianisation `f : N → A` of the group `N` is `Published.Alexander.splitExtensionEquiv`, followed
by the isomorphism from the quotient of `N` by its commutator subgroup to `A` that sends the class
of `x` to `f x`. -/
theorem ofSplit_eq (f : N →* Multiplicative A)
    (hθ : ∀ (n : Multiplicative ℤ) (x : N),
      (f (θ n x)).toAdd = (T n.toAdd : ℤ[T;T⁻¹]) • (f x).toAdd)
    (hsurj : Function.Surjective f) (hker : f.ker = commutator N) :
    ∃ e : monodromyModule θ ≃ₗ[ℤ[T;T⁻¹]] A,
      (∀ x : N, e (toMonodromyModule θ x).toAdd = (f x).toAdd) ∧
        Alexander.Module.ofSplit θ f hθ hsurj hker = (splitExtensionEquiv θ).trans e := by
  refine ⟨(splitExtensionEquiv θ).symm.trans (Alexander.Module.ofSplit θ f hθ hsurj hker),
    fun x => ?_, ?_⟩
  · rfl
  · ext x
    simp

end Published.Links.SplitExtension
