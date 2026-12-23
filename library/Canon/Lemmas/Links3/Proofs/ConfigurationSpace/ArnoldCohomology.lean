/-
Arnold's algebra and the cohomology of configurations of the plane in the proofs.
-/
import Canon.Lemmas.Braid.Arnold.Cohomology
import Canon.Lemmas.Braid.Arnold.Family
import Canon.Lemmas.ConfigurationSpace.ConfigurationBetti
import Canon.Published3.Braid.ArnoldHom
import Canon.Published3.ConfigurationSpace.CohomologySplitting

/-!
# The cohomology of configurations of the plane

The proofs of Arnold's theorem have their own homomorphism from Arnold's algebra, their own form of
Arnold's relations and their own maps of Leray and Hirsch.  They are the official ones.

## Main results

* `Published3.Links.ArnoldCohomology.toCohomology_eq`: Arnold's homomorphism.
* `Published3.Links.ArnoldCohomology.isArnoldFamily_iff`: Arnold's relations.
* `Published3.Links.ArnoldCohomology.avoidSum_eq`: the map of Leray and Hirsch.
* `Published3.Links.ArnoldCohomology.addPointEquiv_eq`: the splitting when a point is added.
-/

open AlgebraicTopology Braid

namespace Published3.Links.ArnoldCohomology

/-- The homomorphism of the proofs from Arnold's algebra to the cohomology ring is the official
one. -/
theorem toCohomology_eq (n : ℕ) (x : ArnoldAlgebra n) :
    ArnoldAlgebra.toCohomology n x = arnoldHom n x := by
  have h : (ArnoldAlgebra.toCohomology n).toRingHom.toIntAlgHom =
      (isArnoldFamily_arnoldClass n).lift := arnoldAlgebra_algHom_ext fun i j _ => by
    refine Eq.trans ?_ ((isArnoldFamily_arnoldClass n).lift_gen i j).symm
    rw [arnoldClass_eq_directionClass]
    exact ArnoldAlgebra.toCohomology_gen i j
  exact DFunLike.congr_fun h x

/-- The two forms of Arnold's relations agree: the relation with three terms follows from the others
if two of the points are equal. -/
theorem isArnoldFamily_iff {A : Type*} [Ring A] {n : ℕ} (g : Fin n → Fin n → A) :
    BraidArnold.IsArnoldFamily g ↔ IsArnoldFamily g := by
  refine ⟨fun h => ⟨h.symm, h.self, h.sq, fun i j k l => eq_neg_of_add_eq_zero_left
    (h.comm i j k l), fun i j k _ _ _ => h.arnold i j k⟩, fun h => ⟨h.symm, h.diag, h.sq,
    fun i j k l => ?_, fun i j k => ?_⟩⟩
  · rw [h.anticomm i j k l, neg_add_cancel]
  by_cases hij : i = j
  · subst hij
    rw [h.diag, zero_mul, mul_zero, zero_add, add_zero, h.symm k i, h.sq]
  by_cases hjk : j = k
  · subst hjk
    rw [h.diag, mul_zero, zero_mul, zero_add, zero_add, h.symm j i, h.sq]
  by_cases hki : k = i
  · subst hki
    rw [h.diag, mul_zero, zero_mul, add_zero, add_zero, h.symm k j, h.sq]
  exact h.threeTerm i j k hij hjk hki

open AvoidSections in
/-- The map of the proofs for disjoint sections is the official map of Leray and Hirsch, in one
degree, for the projection to the base, the unit class and the classes of the sections. -/
theorem avoidSum_eq (R : Type*) [CommRing R] {X : Type} [TopologicalSpace X] {m : ℕ}
    (s : Fin m → C(X, ℂ)) (k : ℕ) (a : singularCohomologyB R X R (k + 1))
    (b : Fin m → singularCohomologyB R X R k) :
    DirectSum.of (fun k => singularCohomologyB R (AvoidSections s) R k) (k + 1)
        (avoidSum R s k (a, b)) =
      lerayHirschMap R (proj s) (d := fun j : Option (Fin m) => j.elim 0 fun _ => 1)
        (fun | none => GradedMonoid.GOne.one | some j => cls R s j)
        (Finsupp.single none (DirectSum.of _ (k + 1) a) +
          ∑ j, Finsupp.single (some j) (DirectSum.of _ k (b j))) := by
  rw [map_add, map_sum, avoidSum, map_add, map_sum]
  simp only [lerayHirschMap, Finsupp.lsum_single]
  refine congrArg₂ (· + ·) (Eq.trans ?_ (DirectSum.toModule_lof R (k + 1) a).symm)
    (Finset.sum_congr rfl fun j _ => Eq.trans ?_ (DirectSum.toModule_lof R k (b j)).symm)
  · exact (mul_one _).symm.trans (DirectSum.of_mul_of _ _)
  · rfl

/-- The step of the proofs from `n` to `n + 1` points is the inverse of the official splitting. -/
theorem addPointEquiv_eq (R : Type*) [CommRing R] (n k : ℕ) :
    _root_.ConfigurationSpace.addPointEquiv R n k =
      (Published3.ConfigurationSpace.cohomologySplitting R n k).symm := by
  have key : ∀ (a : singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1))
      (b : Fin n → singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k),
      (Published3.ConfigurationSpace.cohomologySplitting R n k).symm (a, b) =
        singularCohomologyB.map R R (k + 1) (Published3.ConfigurationSpace.forgetLast ℂ n) a +
          ∑ j, cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R k
              (Published3.ConfigurationSpace.forgetLast ℂ n) (b j))
            (_root_.ConfigurationSpace.pairClass R (n + 1) (Fin.last n) j.castSucc) := by
    intro a b
    refine (LinearMap.coprod_apply _ _ _).trans (congrArg _ ?_)
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.ConfigurationSpace.pairClass_of_ne R (n + 1) (Fin.castSucc_lt_last j).ne']
    rfl
  exact LinearEquiv.ext fun ab =>
    (_root_.ConfigurationSpace.addPointDegree_apply R n k ab).trans (key ab.1 ab.2).symm

end Published3.Links.ArnoldCohomology
