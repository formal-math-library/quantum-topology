import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.ZeroSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# The determinant bundle over schemes that are no curves

Over a scheme that is neither a smooth projective curve over an algebraically closed field nor a
point, determinants of cohomology are taken of zero modules.  So the determinant bundle `det_G` is
trivialised compatibly with all maps of families.

## Main results

* `ClassicalLanglands.Bun.defaultTriv`, `trivCompat_defaultTriv`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- A trivialisation pulled back. -/
def pullbackTriv {X Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules} (t : M ≅ structureModule Y) :
    (pullback g).obj M ≅ structureModule X :=
  haveI := isIso_unitPullback g
  (pullback g).mapIso t ≪≫ asIso (unitPullback g)

/-- The comparison of pullbacks respects pulled back trivialisations. -/
theorem trivCompat_pullbackTriv {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) {h' : X ⟶ Z}
    (e : g ≫ h = h') {M : Z.Modules} (t : M ≅ structureModule Z) :
    TrivCompat g (pullbackTriv h t) (pullbackTriv h' t)
      ((pullbackComp g h).hom.app M ≫ (pullbackCongr e).hom.app M) := by
  subst e
  have hc : ∀ N : Z.Modules, (pullbackCongr (rfl : g ≫ h = g ≫ h)).hom.app N = 𝟙 _ := fun N => by
    simp [pullbackCongr]
  have h₂ := unitPullback_comp g h (rfl : g ≫ h = g ≫ h)
  rw [pullbackCompCongrIso_rfl] at h₂
  rw [TrivCompat, hc, Category.comp_id]
  simp only [pullbackTriv, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Functor.map_comp,
    Category.assoc]
  rw [h₂]
  exact ((pullbackComp g h).hom.naturality_assoc t.hom _).symm

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

open Scheme.Modules AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} (hC : ¬ IsCurveOrPoint C.hom)

include hC in
/-- No module is a perfect twist. -/
theorem isZero_perfectTwist_of_not_isCurveOrPoint (L : C.left.Modules) :
    IsZero (perfectTwist L) := by
  rw [perfectTwist, if_neg fun h => hC h.2]
  exact isZero_zero _

/-- The trivialisation of `det_G`. -/
def defaultTriv (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (detAdjoint H C).obj a ≅ structureModule (Bun.toBase.obj a).left :=
  tensorTriv (zeroTriv (subsingleton_of_isZero (isZero_twistedBundle a _
      (isZero_perfectTwist_of_not_isCurveOrPoint hC _))))
    (pullbackTriv _ (dualTriv (zeroTriv (subsingleton_of_isZero (isZero_tensorObj _
      (Functor.map_isZero _ (isZero_perfectTwist_of_not_isCurveOrPoint hC _)))))))

/-- The maps of `det_G` respect the trivialisations. -/
theorem trivCompat_defaultTriv
    {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    TrivCompat (Bun.toBase.map φ).left (defaultTriv hC b) (defaultTriv hC a)
      ((detAdjoint H C).map φ) := by
  have h (c : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
    isZero_twistedBundle c (HopfAlgebra.adjointComodule k H)
      (isZero_perfectTwist_of_not_isCurveOrPoint hC (structureModule C.left))
  refine TrivCompat.tensor _ ?_ (trivCompat_pullbackTriv _ _ _ _)
  obtain ⟨β, hβ, ht⟩ := exists_baseChange_zeroTriv φ.base (subsingleton_of_isZero (h b))
    (subsingleton_of_isZero (Functor.map_isZero _ (h b)))
  refine (Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) (detBaseChange_eq _ hβ)
    ((congrArg (· ≫ _) (detCohomologyHom_of_isIso _)).trans
      (detCohomologyMap_zeroTriv _ _ (asIso _)))).trans ht)

end ClassicalLanglands.Bun

end
