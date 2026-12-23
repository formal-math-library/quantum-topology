/-
Lemmas only: the sheaves with micro-support in the conormal of a knot.
-/
import Canon.Lemmas.Knot.ConormalSheaf.ClosedExtension
import Canon.Lemmas.Knot.ConormalSheaf.Glued
import Canon.Lemmas.Knot.ConormalSheaf.LinkComplement
import Canon.Lemmas.MicrolocalSheaf.Strata.Extensions
import Canon.Lemmas.MicrolocalSheaf.Strata.KnotClass
import Canon.Lemmas.MicrolocalSheaf.Strata.Stalks

/-!
# The sheaves of a knot are glued from local systems

The objects of the derived category of sheaves on three-space with micro-support in the conormal of
a knot are glued from the locally constant sheaves on the complement of the knot and those on the
knot.

## Main result

* `Knot.ConormalSheaf.isGlued_knotConormal`
-/

universe w

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal KnotContact
open scoped Manifold

noncomputable section

namespace Knot.ConormalSheaf

open MicrolocalSheaf

variable {k : Type} [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The sheaves with micro-support in the conormal of a knot are **glued** from the locally constant
sheaves on the complement and those on the knot. -/
theorem isGlued_knotConormal (K : SpaceKnot) {m : TopCat.of Space} (hm : (m : Space) ∉ K.carrier) :
    IsGlued (stratumSheaves k (X := TopCat.of Space) K.carrierᶜ)
      (stratumSheaves k (X := TopCat.of Space) K.carrier) (moduleStalk k m)
      (microClass 𝓘(ℝ, Space) (knotConormal K)) where
  prop_iff F := by
    have hK : IsClosed (X := TopCat.of Space) K.carrier := isOpen_compl_iff.1 K.isOpen_compl_carrier
    rw [microClass_knotConormal_iff, hasBoundedStalks_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun i ↦ isLocallyConstantOn_compl_and_iff hK _
  hom_eq_zero {G N} hG hN i f := by
    have hj : Topology.IsOpenEmbedding (subspaceInclusion (X := TopCat.of Space) K.carrierᶜ) :=
      K.isOpen_compl_carrier.isOpenEmbedding_subtypeVal
    have hr : Set.range (subspaceInclusion (X := TopCat.of Space) K.carrierᶜ) = K.carrierᶜ :=
      Subtype.range_coe
    exact IsSupportedIn.shift_hom_eq_zero hj (by rw [hr]; exact hG.1)
      (by rw [hr, compl_compl]; exact hN.1) f
  hom_eq_zero' {G N} hG hN f := by
    have hr : Set.range (subspaceInclusion (X := TopCat.of Space) K.carrierᶜ) = K.carrierᶜ :=
      Subtype.range_coe
    exact IsSupportedIn.hom_eq_zero (by rw [hr, compl_compl]; exact hN.1)
      (by rw [hr]; exact hG.1) f
  isZero_obj hN := hN.1 m hm
  isZero_of_obj hG h := isZero_of_isZero_moduleStalk (isPreconnected_iff_preconnectedSpace.2
    (inferInstanceAs (PreconnectedSpace ↥K.carrierᶜ))) hG hm h

end Knot.ConormalSheaf
