/-
The Alexander polynomial of a fibred knot is monic.
-/
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.Alexander.Module
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.LaurentPolynomial.MonicOrder

/-!
# The Alexander polynomial of a fibred knot is monic

The commutator subgroup of the group of a fibred knot of the 3-sphere is finitely generated: it
is the fundamental group of the interior of a fibre surface (`Knot.IsFibred.fg_commutator`).
The Alexander module of the knot, the abelianised commutator subgroup, is then a finitely
generated abelian group, and the orders of such a module over the Laurent polynomials are monic
(`LaurentPolynomial.exists_monic_associated_of_isOrder`).

## Main results

* `Alexander.IsAlexanderPolynomialOfGroup.exists_monic_associated`: the Alexander polynomials of
  a group with finitely generated commutator subgroup are monic.
* `Knot.IsFibred.exists_monic_associated_of_isAlexanderPolynomial`: the Alexander polynomials of
  a fibred knot of the 3-sphere are monic.
* `Knot.not_isFibred_of_isAlexanderPolynomial_toLaurent`: a knot with an Alexander polynomial
  whose leading coefficient is not `± 1` is not fibred.
-/

open scoped Polynomial Manifold
open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G]

/-- If the kernel of a homomorphism `φ` of `G` onto the infinite cyclic group is finitely
generated, the Alexander module of `(G, φ)` is finitely generated as an abelian group. -/
theorem Module.finite_int_of_fg_ker (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (h : φ.ker.FG) : _root_.Module.Finite ℤ (Alexander.Module φ hφ) := by
  rw [Module.Finite.iff_addGroup_fg]
  have hfg : Group.FG φ.ker := (Group.fg_iff_subgroup_fg _).2 h
  have hadd : AddGroup.FG (Additive φ.ker) := GroupFG.iff_add_fg.1 hfg
  let f : Additive φ.ker →+ Alexander.Module φ hφ :=
    AddMonoidHom.mk' (fun k => Module.mk φ hφ k.toMul) fun a b => Module.mk_mul φ hφ _ _
  exact AddGroup.fg_of_surjective (f := f) fun x =>
    (Module.mk_surjective φ hφ x).imp fun k hk => hk

/-- **The Alexander polynomial of a group with finitely generated commutator subgroup is
monic.**  If the commutator subgroup of `G` is finitely generated, every Alexander polynomial of
`G` is the product of a unit of the Laurent polynomial ring and a monic polynomial whose constant
coefficient is `1` or `-1`. -/
theorem IsAlexanderPolynomialOfGroup.exists_monic_associated (hfg : (commutator G).FG)
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomialOfGroup G Δ) :
    ∃ f : ℤ[X], f.Monic ∧ IsUnit (f.coeff 0) ∧ Associated Δ (Polynomial.toLaurent f) := by
  obtain ⟨φ, hφ, hker, hΔ⟩ := h
  have := Module.finite_int_of_fg_ker φ hφ (hker ▸ hfg)
  exact exists_monic_associated_of_isOrder hΔ

end Alexander

namespace Knot

/-- **The Alexander polynomial of a fibred knot is monic.**  Let `K` be a fibred knot of the
3-sphere.  Every Alexander polynomial of `K` is the product of a unit of the Laurent polynomial
ring and a monic polynomial whose constant coefficient is `1` or `-1`: its highest and its lowest
coefficient are `± 1`. -/
theorem IsFibred.exists_monic_associated_of_isAlexanderPolynomial
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsFibred K)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    ∃ f : ℤ[X], f.Monic ∧ IsUnit (f.coeff 0) ∧ Associated Δ (Polynomial.toLaurent f) := by
  obtain ⟨-, x, hx⟩ := (Alexander.isAlexanderPolynomial_iff_exists _ Δ).1 hΔ
  exact hx.exists_monic_associated (h.fg_commutator x)

/-- **A knot whose Alexander polynomial is not monic is not fibred.**  If an Alexander polynomial
of a knot `K` of the 3-sphere is a polynomial whose leading coefficient is neither `1` nor `-1`,
then `K` is not fibred. -/
theorem not_isFibred_of_isAlexanderPolynomial_toLaurent
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ[X]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement (Polynomial.toLaurent p))
    (hp : ¬ IsUnit p.leadingCoeff) : ¬ IsFibred K := by
  intro h
  obtain ⟨f, hf, -, hassoc⟩ := h.exists_monic_associated_of_isAlexanderPolynomial hΔ
  obtain ⟨k, e, he⟩ := exists_dvd_X_pow_mul_of_toLaurent_dvd hassoc.dvd
  have h4 := congrArg Polynomial.leadingCoeff he
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow,
    hf.leadingCoeff, mul_one] at h4
  exact hp (IsUnit.of_mul_eq_one _ h4.symm)

end Knot
