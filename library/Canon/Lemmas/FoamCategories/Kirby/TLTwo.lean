import Canon.TemperleyLieb.Presented
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Equiv

/-!
# Rings that are Temperley–Lieb algebras

A ring with chosen elements is the Temperley–Lieb algebra `TL_(n+1)(β)` if an isomorphism from the
presented algebra takes its generators to these elements.  The loop value `β` is a scalar of the
ring, `2` unless another one is given.

## Main definitions

* `FoamCat.Kirby.TLTwo`: the ring is the algebra, and the elements are its generators.

`Canon.Lemmas.FoamCategories.Kirby.TLTwo.Relations` derives the relations between the elements.
-/

namespace FoamCat.Kirby

open TemperleyLiebB

/-- The ring `A` is the Temperley–Lieb algebra `TL_(n+1)(β)` with the generators `e i`: for some
ring of scalars in the centre of `A` that contains the loop value `β`, the algebra given by
generators and relations over these scalars is isomorphic to `A`, and its generators correspond to
the `e i`. The scalars may be any commutative ring over which `A` is an algebra
(`FoamCat.Kirby.tlTwo_iff_exists_algEquiv`), and in place of the generators and relations one can
take planar diagrams and those that join two neighbouring points on either side
(`FoamCat.Kirby.tlTwo_iff_exists_diagrams`).

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: the source's complex numbers are any ring of central scalars that contains `β`, which is `2` unless given; the `n` generators are counted from `0`. -/
structure TLTwo {A : Type*} [Ring A] {n : ℕ} (e : Fin n → A) (β : Subring.center A := 2) :
    Prop where
  /-- An isomorphism from the presented algebra takes its generators to the elements. -/
  exists_algEquiv : ∃ (R : Subring (Subring.center A)) (b : R)
    (φ : PresentedTL R b (n + 1) ≃ₐ[R] A),
    b = β ∧ ∀ i : Fin n, φ (PresentedTL.gen R b (n + 1) i) = e i

end FoamCat.Kirby
