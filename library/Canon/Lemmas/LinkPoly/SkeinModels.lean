/-
Base change of the skein characterisations of the link polynomials, and the Jones polynomial as
a model of the HOMFLY-PT and Kauffman relations.
-/
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Jones
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# Base change and models of the skein relations

The relations that characterise the HOMFLY-PT polynomial, Kauffman's invariant of regular
isotopy, the Kauffman polynomial and the Q polynomial are equations in a commutative ring, so a
ring homomorphism carries a function that satisfies them to a function that satisfies them with
the images of the parameters.  In particular the polynomials in two variables give, by
substitution, functions that satisfy the relations at any pair of units of a commutative ring.
Together with the uniqueness of such functions this identifies the values of the polynomials.

The Jones state sum satisfies the HOMFLY-PT relations and the relations of the Kauffman
polynomial at the parameters of the classical specialisations.

## Main results

* `LinkPoly.IsHomflyPT.map`, `LinkPoly.IsKauffmanLambda.map`, `LinkPoly.IsKauffmanF.map`,
  `LinkPoly.IsQPolynomial.map`: base change along a ring homomorphism.
* `LinkPoly.isHomflyPT_jonesAt`: the Jones state sum at `t ^ (1 / 2) = x` satisfies the
  HOMFLY-PT relations with `a = (x ^ 2)⁻¹` and `z = x - x⁻¹`.
* `LinkPoly.isKauffmanLambda_normBracket`, `LinkPoly.isKauffmanF_jonesAt`: the normalised
  Kauffman bracket is Kauffman's invariant of regular isotopy at `a = -A ^ 3`, `z = A + A⁻¹`,
  and the Jones state sum at `t ^ (1 / 2) = A⁻¹ ^ 2` is the corresponding Kauffman polynomial.
-/

namespace LinkPoly

open Diagram

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### Base change -/

/-- The HOMFLY-PT relations are carried along ring homomorphisms: the image of a function
satisfying the relations under a ring homomorphism `f` satisfies the relations with the images
of the parameters. -/
theorem IsHomflyPT.map (f : R →+* S) {a : Rˣ} {z : R} {P : (Σ D : PD, D.Orientation) → R}
    (h : IsHomflyPT a z P) :
    IsHomflyPT (Units.map (f : R →* S) a) (f z) (fun X => f (P X)) := by
  refine ⟨fun D D' hD hD' hm => congrArg f (h.invariant D D' hD hD' hm),
    fun D hn hl => by rw [h.unknot D hn hl, map_one], fun Dp Dm D0 hp hs => ?_⟩
  have h1 := congrArg f (h.skein Dp Dm D0 hp hs)
  simpa only [map_sub, map_mul, ← map_inv, Units.coe_map, MonoidHom.coe_coe] using h1

/-- The rules of Kauffman's invariant of regular isotopy are carried along ring
homomorphisms. -/
theorem IsKauffmanLambda.map (f : R →+* S) {a : Rˣ} {z : R} {Λ : PD → R}
    (h : IsKauffmanLambda a z Λ) :
    IsKauffmanLambda (Units.map (f : R →* S) a) (f z) (fun D => f (Λ D)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isKauffmanLambda_iff.1 h
  refine isKauffmanLambda_iff.2 ⟨fun D D' hm => congrArg f (h1 D D' hm), fun D h0 hl => ?_,
    fun D D' hm => ?_, fun D D' hm => ?_, fun Dp Dm D0 Di hq => ?_⟩
  · rw [h2 D h0 hl, map_one]
  · rw [h3 D D' hm, map_mul]
    rfl
  · rw [h4 D D' hm, map_mul, ← map_inv]
    rfl
  · rw [← map_add, h5 Dp Dm D0 Di hq, map_mul, map_add]

/-- The rules of the Kauffman polynomial of oriented diagrams are carried along ring
homomorphisms. -/
theorem IsKauffmanF.map (f : R →+* S) {a : Rˣ} {z : R} {F : (Σ D : PD, D.Orientation) → R}
    (h : IsKauffmanF a z F) :
    IsKauffmanF (Units.map (f : R →* S) a) (f z) (fun X => f (F X)) := by
  obtain ⟨Λ, hΛ, hF⟩ := isKauffmanF_iff.1 h
  refine ⟨fun D => f (Λ D), hΛ.map f, fun D o _ => ?_⟩
  beta_reduce
  rw [hF D o, map_mul, ← map_zpow]
  rfl

/-- The rules of the Q polynomial are carried along ring homomorphisms. -/
theorem IsQPolynomial.map (f : R →+* S) {z : R} {Q : PD → R} (h : IsQPolynomial z Q) :
    IsQPolynomial (f z) (fun D => f (Q D)) := by
  obtain ⟨h1, h2, h3⟩ := isQPolynomial_iff.1 h
  refine isQPolynomial_iff.2 ⟨fun D D' hm => congrArg f (h1 D D' hm), fun D h0 hl => ?_,
    fun Dp Dm D0 Di hq => ?_⟩
  · rw [h2 D h0 hl, map_one]
  · rw [← map_add, h3 Dp Dm D0 Di hq, map_mul, map_add]

/-! ### The Jones state sum as a model -/

/-- **The Jones polynomial is a value of the HOMFLY-PT polynomial.**  The Jones state sum at a
unit `x` of a commutative ring, `x` standing for `t ^ (1 / 2)`, satisfies the HOMFLY-PT relations
with `a = x⁻² = t⁻¹` and `z = x - x⁻¹ = t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem isHomflyPT_jonesAt (x : Rˣ) :
    IsHomflyPT (x ^ 2)⁻¹ ((x : R) - ((x⁻¹ : Rˣ) : R))
      (fun X : Σ D : PD, D.Orientation => jonesAt x X.1 X.2) := by
  rw [← inv_pow]
  exact ⟨fun _ _ _ _ h => h.elim (jonesAt_eq_of_isoCarrying x) fun ⟨_, hm⟩ =>
      hm.elim (fun hm => jonesAt_eq_of_isOrientedMove x hm.1)
        fun hm => (jonesAt_eq_of_isOrientedMove x hm.1).symm,
    fun D h0 h1 => by rw [jonesAt_of_crossingless x D.1 D.2 h0, h1, pow_zero],
    fun _ _ _ _ h => jonesAt_skein_units x h⟩

/-- The normalised Kauffman bracket satisfies the rules of Kauffman's invariant of regular
isotopy with `a = -A ^ 3` and `z = A + A⁻¹`. -/
theorem isKauffmanLambda_normBracket (A : Rˣ) :
    IsKauffmanLambda (-A ^ 3) ((A : R) + ((A⁻¹ : Rˣ) : R)) (normBracket A) := by
  refine isKauffmanLambda_iff.2 ⟨fun D D' h => ?_, fun D h0 h1 => ?_, fun D D' h => ?_,
    fun D D' h => ?_, fun Dp Dm D0 Di h => normBracket_add_of_isKauffmanQuadruple A h⟩
  · exact normBracket_eq_of_moves A h
  · exact (normBracket_of_numCrossings_eq_zero A D h0).trans (by rw [h1, pow_zero])
  · exact (normBracket_of_addsCurl_true A h).trans
      (by rw [Units.val_neg, Units.val_pow_eq_pow_val])
  · exact (normBracket_of_addsCurl_false A h).trans (by rw [val_inv_neg_pow_three])

/-- **The Jones polynomial is a value of the Kauffman polynomial.**  At `t ^ (1 / 2) = A⁻¹ ^ 2`
the Jones state sum of oriented diagrams satisfies the rules of the Kauffman polynomial with
`a = -A ^ 3` and `z = A + A⁻¹`. -/
theorem isKauffmanF_jonesAt (A : Rˣ) :
    IsKauffmanF (-A ^ 3) ((A : R) + ((A⁻¹ : Rˣ) : R))
      (fun X : Σ D : PD, D.Orientation => jonesAt (A⁻¹ ^ 2) X.1 X.2) :=
  ⟨normBracket A, isKauffmanLambda_normBracket A,
    fun D o _ => jonesAt_eq_zpow_mul_normBracket A D o⟩

end LinkPoly
