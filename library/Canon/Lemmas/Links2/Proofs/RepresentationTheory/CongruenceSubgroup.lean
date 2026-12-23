/-
Congruence subgroups: the notions of the representation theory files and the official ones.
-/
import Canon.Published2.CongruenceSubgroup
import Canon.RepresentationTheory.Smooth.Coefficient

/-!
# Congruence subgroups in two versions

The congruence subgroups of the general linear group are the same in both versions. The congruence
subgroups of a group given by its points over all commutative rings are the official ones of the
group that it gives over the integers, and over every other base ring.
-/

universe u v

open CategoryTheory

namespace Published2.Links.CongruenceSubgroup

/-- The principal congruence subgroups of the general linear group are the official ones. -/
theorem generalLinear_eq (n : Type*) [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (I : Ideal R) : Matrix.GeneralLinearGroup.congruenceSubgroup n I =
      Published2.CongruenceSubgroup.generalLinear n I := rfl

/-- The congruence subgroups of a group given by its points over all commutative rings are the
official ones of its restriction to the algebras over any ring `k`. -/
theorem ofFunctor_eq (G : CommRingCat.{u} ⥤ GrpCat.{u}) (k : Type v) [CommRing k]
    (R : CommAlgCat.{u} k) (I : Ideal R) :
    G.congruenceSubgroup ((forget₂ (CommAlgCat k) CommRingCat).obj R) I =
      Published2.CongruenceSubgroup.ofFunctor (forget₂ (CommAlgCat k) CommRingCat ⋙ G) R I := rfl

end Published2.Links.CongruenceSubgroup
