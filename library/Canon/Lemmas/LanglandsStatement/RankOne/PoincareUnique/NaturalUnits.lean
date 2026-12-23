import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Canon.Lemmas.LanglandsStatement.RankOne.TimesGmFrames
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Natural units on a reduced scheme

A unit of `R` for every point of a scheme over an algebra `R`, natural in the point, is a map to the
multiplicative group.  So on a reduced scheme locally of finite type over an algebraically closed
field it is determined by its values at the rational points.

## Main results

* `LanglandsSpectral.RankOne.exists_hom_gmSpec`: the map to the multiplicative group.
* `LanglandsSpectral.RankOne.eq_one_of_forall_point`: units that are one at the rational points.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open LanglandsStatement.RankOne (gmSpec gmPointsEquiv gmPointsEquiv_map)

noncomputable section

namespace LanglandsSpectral.RankOne

/-- **Natural units are maps to the multiplicative group.** -/
theorem exists_hom_gmSpec {k : CommRingCat.{u}} {W : Over (Spec k)}
    (δ : ∀ R : CommAlgCat.{u} k, ((Scheme.schemePoints k).obj W).obj R → Rˣ)
    (hδ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) x,
      δ S (((Scheme.schemePoints k).obj W).map f x) =
        Units.map f.hom.toRingHom.toMonoidHom (δ R x)) :
    ∃ g : W ⟶ gmSpec k, ∀ (R : CommAlgCat.{u} k) x,
      ((Scheme.schemePoints k).map g).app R x = (gmPointsEquiv R).symm (δ R x) := by
  let τ : (Scheme.schemePoints k).obj W ⟶ (Scheme.schemePoints k).obj (gmSpec k) :=
    { app R := TypeCat.ofHom fun x => (gmPointsEquiv R).symm (δ R x)
      naturality R S f := by
        ext x
        exact (gmPointsEquiv S).injective (((gmPointsEquiv S).apply_symm_apply _).trans
          ((hδ f x).trans ((congrArg _ ((gmPointsEquiv R).apply_symm_apply _).symm).trans
            (gmPointsEquiv_map f _).symm))) }
  obtain ⟨g, hg⟩ := Scheme.exists_hom_schemePoints τ
  exact ⟨g, fun R x => ConcreteCategory.congr_hom (NatTrans.congr_app hg R) x⟩

variable {k : Type u} [Field k]

/-- The multiplicative group is of finite type. -/
theorem locallyOfFiniteType_gmSpec : LocallyOfFiniteType (gmSpec (CommRingCat.of k)).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    ((RingHom.finiteType_algebraMap (A := k) (B := LaurentPolynomial k)).2
      (inferInstanceAs (Algebra.FiniteType k (AddMonoidAlgebra k ℤ))))

/-- **A natural unit on a reduced scheme is one if it is one at the rational points.** -/
theorem eq_one_of_forall_point [IsAlgClosed k] {W : Over (Spec (CommRingCat.of k))}
    [IsReduced W.left] [LocallyOfFiniteType W.hom]
    (δ : ∀ R : CommAlgCat.{u} k, ((Scheme.schemePoints (CommRingCat.of k)).obj W).obj R → Rˣ)
    (hδ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) x,
      δ S (((Scheme.schemePoints (CommRingCat.of k)).obj W).map f x) =
        Units.map f.hom.toRingHom.toMonoidHom (δ R x))
    (h : ∀ x, δ (CommAlgCat.of k k) x = 1) (R : CommAlgCat.{u} k) (x) : δ R x = 1 := by
  obtain ⟨g, hg⟩ := exists_hom_gmSpec (k := CommRingCat.of k) δ hδ
  obtain ⟨e, he⟩ := exists_hom_gmSpec (k := CommRingCat.of k) (W := W) (fun _ _ => 1)
    fun _ _ => (map_one _).symm
  have : LocallyOfFiniteType (g.left ≫ (gmSpec (CommRingCat.of k)).hom) := by
    rw [Over.w g]
    infer_instance
  have : IsSeparated (gmSpec (CommRingCat.of k)).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have : LocallyOfFiniteType (gmSpec (CommRingCat.of k)).hom := locallyOfFiniteType_gmSpec
  have hge : g = e := by
    refine Over.OverMorphism.ext (ext_of_apply_eq (gmSpec (CommRingCat.of k)).hom Set.univ
      isClosed_univ.isLocallyClosed dense_univ (fun p _ hp => ?_)
        ((Over.w g).trans (Over.w e).symm))
    let y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ W :=
      Over.homMk (pointOfClosedPoint W.hom p hp) ((pointOfClosedPoint_comp W.hom p hp).trans
        (Spec.map_id _).symm)
    have hy : y ≫ g = y ≫ e := (hg _ y).trans ((congrArg (gmPointsEquiv (k := CommRingCat.of k)
      (CommAlgCat.of k k)).symm (h y)).trans (he _ y).symm)
    have hp' : y.left (IsLocalRing.closedPoint k) = p := pointOfClosedPoint_apply W.hom p hp _
    have h' := congrArg (fun φ => φ.left (IsLocalRing.closedPoint k)) hy
    exact (congrArg g.left hp').symm.trans (h'.trans (congrArg e.left hp'))
  rw [hge] at hg
  exact (gmPointsEquiv (k := CommRingCat.of k) R).symm.injective ((hg R x).symm.trans (he R x))

end LanglandsSpectral.RankOne

end
