import Canon.Lemmas.Links2.Proofs.LinkComplement.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingHom

/-!
# Weighted linking numbers

Elements of an abelian group, one for each component of a link, weight the linking numbers with the
components.  `Canon.Link.linkingHom` is the sum as a homomorphism on the first homology group of the
complement of the link in space, and the official `Published2.LinkHomology.linkingHom` is the sum on
the complement in the 3-sphere.  They agree along the inclusion of the one complement into the
other.

## Main results

* `Published2.Links.LinkComplement.linkingHom_toPeriodOne`
-/

open scoped Manifold
open AlgebraicTopology CategoryTheory

noncomputable section

namespace Published2.Links.LinkComplement

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The inclusion of the complement of a link in space into its complement in the 3-sphere. -/
def spaceInclusion : C(↥K.toPeriodOne.complement, K.toSphere.complement) :=
  ((complementEquiv K).symm : C(_, _)).comp K.toPeriodOne.complementMap

/-- It is the inverse of the stereographic projection. -/
theorem spaceInclusion_apply (x : ↥K.toPeriodOne.complement) :
    (spaceInclusion K x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Knot.stereoInv x := by
  rw [← Knot.toSphereThree_eq_stereoInv]
  rfl

/-- **Weighted linking numbers.**  For every link and all weights of its components, the
homomorphism of the proofs on the homology of the complement in space is the official homomorphism,
applied to the images of the classes in the complement in the 3-sphere. -/
theorem linkingHom_toPeriodOne {A : Type*} [AddCommGroup A] (a : Fin n → A)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of ↥K.toPeriodOne.complement)) :
    K.toPeriodOne.linkingHom a (otherHomologyEquiv 1 _ c) = LinkHomology.linkingHom K.toSphere a
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (spaceInclusion K))).hom c) := by
  have e : TopCat.ofHom (spaceInclusion K) ≫ TopCat.ofHom (complementEquiv K : C(_, _)) =
      TopCat.ofHom K.toPeriodOne.complementMap := rfl
  have h : complementHomology K
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (spaceInclusion K))).hom c) =
      Canon.singularHomologyMap 1 K.toPeriodOne.complementMap (otherHomologyEquiv 1 _ c) := by
    refine Eq.trans ?_ (otherHomologyEquiv_naturality _ 1 c)
    rw [← e, Functor.map_comp]
    rfl
  show _ = ∑ i, LinkHomology.linkingEquiv K.toSphere _ i • a i
  rw [← linkingEquiv_toPeriodOne, h]
  simp only [Canon.Link.linkingHom, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
  rfl

end Published2.Links.LinkComplement
