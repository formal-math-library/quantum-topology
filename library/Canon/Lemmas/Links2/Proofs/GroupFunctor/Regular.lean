import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepRegular
import Canon.Published2.GroupFunctor.Regular

/-!
# Regular representations of an affine group scheme

The proofs let a group functor act on the functions on an affine group scheme through two
homomorphisms, by translation from both sides.  These are the official regular representations.

## Main results

* `Published2.Links.GroupFunctor.translate_eq`: the translations of functions agree.
* `Published2.Links.GroupFunctor.toRep_regular`: the regular representations agree.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]

/-- The translation of functions by two points of the group scheme is the official one. -/
theorem translate_eq {R : CommAlgCat.{u} k} (a b : (Canon.affineGroupPoints k O).obj R) :
    Canon.AlgebraicRep.translate a b = GroupFunctor.translate (k := k) (O := O) (R := R) a b := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_) (AlgHom.ext fun f => ?_)
  · exact (AlgHom.commutes (Canon.AlgebraicRep.translate a b) r).trans
      (AlgHom.commutes (GroupFunctor.translate (k := k) (O := O) (R := R) a b) r).symm
  · refine Eq.trans ?_ (translate_one_tmul (k := k) (O := O) (R := R) a b f).symm
    exact (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _).trans
      (by rw [map_one, one_mul]; rfl)

/-- **Regular representations agree.**  For any two homomorphisms from a group functor to an affine
group scheme, the representation of the proofs on the functions on this scheme is the official
regular representation. -/
theorem toRep_regular {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α β : H ⟶ Canon.affineGroupPoints k O) :
    (toRep H).obj (Canon.AlgebraicRep.regular O α β) = Rep.regular (k := k) (O := O) α β := by
  have h : ∀ (R : CommAlgCat.{u} k) (x : H.obj R), ((toRep H).obj
      (Canon.AlgebraicRep.regular O α β)).act R x = (Rep.regular (k := k) (O := O) α β).act R x :=
    fun R x => congrArg AlgHom.toLinearMap (translate_eq (α.app R x) (β.app R x))
  exact congrArg (fun ρ => Rep.mk O ρ) (NatTrans.ext (funext fun R =>
    GrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (h R x))))

end Published2.Links.GroupFunctor
