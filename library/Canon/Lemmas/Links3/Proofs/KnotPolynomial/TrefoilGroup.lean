import Canon.Lemmas.Alexander.TorusKnot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Trefoil.Group
import Canon.Published3.Alexander.MetabelianGroup

/-!
# The Alexander module of the trefoil and its metabelian group

## Main results

* `Published3.Links.TrefoilGroup.isAlexanderPolynomial_iff`: the polynomial `Canon.trefoilOrder` is
  the Alexander polynomial of the trefoil.
* `Published3.Links.TrefoilGroup.trefoilTargetEquiv`: the group `Canon.trefoilTarget` is the
  metabelian group of the module `ℤ[T;T⁻¹] / (T² - T + 1)`.
-/

open LaurentPolynomial

namespace Published3.Links.TrefoilGroup

/-- **The Alexander polynomials of the trefoil** are the unit multiples of `Canon.trefoilOrder`. -/
theorem isAlexanderPolynomial_iff (h : Int.gcd 2 3 = 1) (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial ↥(Knot.torusKnot 2 3 h).complement Δ ↔
      Associated Δ Canon.trefoilOrder :=
  Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff h Δ

/-- The two actions of the integers on a quotient of the Laurent polynomials by powers of the
variable agree. -/
theorem shiftAction_eq (I : Ideal ℤ[T;T⁻¹]) :
    Canon.AlexanderModule.shiftAction I = powerAction (ℤ[T;T⁻¹] ⧸ I) :=
  MonoidHom.ext fun n => MulEquiv.ext fun x => by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- **The metabelian group of the trefoil**: the group `Λ / (T² - T + 1) ⋊ ℤ` of
`Canon.trefoilTarget` is the official metabelian group of the module `Λ / (T² - T + 1)` over the
Laurent polynomials `Λ`. -/
noncomputable def trefoilTargetEquiv : Canon.trefoilTarget ≃*
    MetabelianGroup (ℤ[T;T⁻¹] ⧸ Ideal.span {Canon.trefoilOrder}) :=
  SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun g => by
    rw [shiftAction_eq]
    rfl

/-- The isomorphism keeps the two factors of every element. -/
theorem trefoilTargetEquiv_apply (x : Canon.trefoilTarget) :
    (trefoilTargetEquiv x).left = x.left ∧ (trefoilTargetEquiv x).right = x.right :=
  ⟨rfl, rfl⟩

end Published3.Links.TrefoilGroup
