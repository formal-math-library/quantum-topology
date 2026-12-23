/-
The division map of a torsor and the translations of the proofs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Translation
import Canon.Lemmas.Links2.AffineTorsor
import Canon.Published2.AffineTorsor.Division

/-!
# The division map of a torsor

Two points `p` and `q` of a torsor over the same point of the base differ by exactly one point of
the group. The proofs choose it, as `FactorizationHomology.Bridge.Stack.translation p q`. It is the
value of the official division map `Published2.AffineTorsor.divide`.

## Main result

* `Published2.Links.TorsorDivision.translation_eq_divide`
-/

universe u

open AffineGroup FactorizationHomology.Bridge.Stack

namespace Published2.Links.TorsorDivision

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {T : Type u} [CommRing T] [Algebra k T]

/-- **Division in a torsor.** For every torsor `P` under an affine group scheme and all points `p`
and `q` of `P` over the same point of the base, the translation of the proofs that carries `p` to
`q` is the official quotient of `q` by `p`. -/
theorem translation_eq_divide (P : Torsor k H R) (p q : P.carrier →ₐ[k] T)
    (h : q.comp P.str = p.comp P.str) :
    translation p q h = AffineTorsor.divide P h.symm :=
  (AffineTorsor.act_eq_iff_of_comp (AlgHom.liftOfSurjective_comp ..) _).1 (act_translation p q h)

end Published2.Links.TorsorDivision
