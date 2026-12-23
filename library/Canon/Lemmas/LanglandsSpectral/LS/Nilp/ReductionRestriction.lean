import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.InverseTorsors
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies

/-!
# Inverse images of reductions

A bundle with connection with a compatible reduction has an inverse image along a map of curves,
and the maps to the induced torsors at classical points commute with the isomorphisms of torsors
of inverse images.

## Main definitions

* `LanglandsSpectral.Reduction.restrictObj`: the inverse image.

## Main results

* `LanglandsSpectral.Reduction.along_comp_inverseHom`
* `LanglandsSpectral.Reduction.inverseTorsorApp_comp_toInduced`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal LanglandsStatement HopfAlgebra RightComodule
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstMap)
open AlgebraicGeometry.SchemeTorsor (pointAlong pointAlong_mapOver pointAlong_congr pointAlong_proj
  AffineRestriction)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X U : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] (i : U ⟶ X)

namespace Reduction

/-- The inverse image of the map of a reduction. -/
abbrev restrictTorsorMap (a : Reduction π X) :
    TorsorMapAlong π (LocalSystemPoint.restrictObj i a.small).toBunPoint.torsor
      (LocalSystemPoint.restrictObj i a.bundle).toBunPoint.torsor :=
  a.map.pullback (LocalSystemPoint.restrictBaseMap i a.bundle)

/-- It lies over the map of the reduction. -/
theorem restrictTorsorMap_hom (a : Reduction π X) :
    (a.restrictTorsorMap i).hom ≫ (LocalSystemPoint.restrictMap i a.bundle).hom =
      (LocalSystemPoint.restrictMap i a.small).hom ≫ a.map.hom :=
  (a.map.pullback_hom_pullbackFst _).symm

/-- The inverse image of a compatible map is compatible. -/
theorem isCompatible_restrictTorsorMap (a : Reduction π X) :
    (a.restrictTorsorMap i).IsCompatible (LocalSystemPoint.restrictConnection i a.small)
      (LocalSystemPoint.restrictConnection i a.bundle) := by
  refine (a.restrictTorsorMap i).isCompatible_of_affinePointAlong fun A _ _ z p hp => ?_
  refine (LocalSystemPoint.restrictMap i a.bundle).isPullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictTorsorMap_hom i a)).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ a.map.hom)
      (pointAlong_mapOver _ _ (LocalSystemPoint.restrictMap_commutes i a.small) z p hp)).trans ?_
    refine (a.map.pointAlong_comp a.isCompatible _ _ _).trans ?_
    refine Eq.trans ?_
      (pointAlong_mapOver _ _ (LocalSystemPoint.restrictMap_commutes i a.bundle) z _ _).symm
    exact pointAlong_congr _ _ _ _ rfl ((Category.assoc _ _ _).trans
      ((congrArg (p ≫ ·) (restrictTorsorMap_hom i a).symm).trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (a.restrictTorsorMap i).hom_proj).trans
      ((pointAlong_proj _ _ _ _).trans (pointAlong_proj _ _ _ _).symm))

/-- **The inverse image of a reduction.** -/
def restrictObj (a : Reduction π X) : Reduction π U where
  bundle := LocalSystemPoint.restrictObj i a.bundle
  torsor := (LocalSystemPoint.restrictObj i a.small).toBunPoint.torsor
  connection := LocalSystemPoint.restrictConnection i a.small
  map := a.restrictTorsorMap i
  isCompatible := a.isCompatible_restrictTorsorMap i

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k H']

set_option maxHeartbeats 400000 in
omit [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- **The restrictions of a reduction at classical points commute with the maps of the torsors of
inverse images.** -/
theorem along_comp_inverseHom (a : Reduction π X) (x : ReductionPoint U) :
    ((a.restrictObj i).along x).toAlgHom.comp
        (inverseHom a.bundle.connection (LocalSystemPoint.restrictConnection i a.bundle)
          (LocalSystemPoint.restrictMap i a.bundle) x).toAlgHom =
      (inverseHom a.small.connection (LocalSystemPoint.restrictConnection i a.small)
          (LocalSystemPoint.restrictMap i a.small) x).toAlgHom.comp
        (a.along ((ReductionPoint.map i).obj x)).toAlgHom := by
  let y := (ReductionPoint.map i).obj x
  let R := a.bundle.toBunPoint.algebra
  let φ := inverseHom a.bundle.connection (LocalSystemPoint.restrictConnection i a.bundle)
    (LocalSystemPoint.restrictMap i a.bundle) x
  let φ' := inverseHom a.small.connection (LocalSystemPoint.restrictConnection i a.small)
    (LocalSystemPoint.restrictMap i a.small) x
  refine (pointRestriction a.bundle y).point_ext ?_ (AlgHom.ext fun s => ?_)
  · let τ := connectionTransport a.bundle
    let rU := pointRestriction (bundleOf (LocalSystemPoint.restrictConnection i a.bundle)) x
    let rU' := pointRestriction (bundleOf (LocalSystemPoint.restrictConnection i a.small)) x
    let r := rU.alongMap (LocalSystemPoint.restrictMap i a.bundle)
    let r' := rU'.alongMap (LocalSystemPoint.restrictMap i a.small)
    let m := (𝟙 (bundleOf a.bundle.connection) : bundleOf a.bundle.connection ⟶ _).toBunHom.torsor
    let m' := (𝟙 (bundleOf a.small.connection) : bundleOf a.small.connection ⟶ _).toBunHom.torsor
    have h₀ := isParameterClose_point (m := m) (isParameterClose_pushedLift (R := R) x) r
    have h₁ := isParameterClose_point (m := m') (isParameterClose_pushedLift (R := R) x) r'
    let b := algHomEquivSpec (AlgHom.id k (pointValues x R)) ≫
      parameterLift ((ReductionPoint.map i).obj x) R
    have hp : r.point ≫ m.hom = rU.point ≫ (LocalSystemPoint.restrictMap i a.bundle).hom :=
      (Category.comp_id _).trans (AffineRestriction.alongMap_point _ _)
    have hp' : r'.point ≫ m'.hom = rU'.point ≫ (LocalSystemPoint.restrictMap i a.small).hom :=
      (Category.comp_id _).trans (AffineRestriction.alongMap_point _ _)
    have e₁ : algHomEquivSpec ((a.restrictObj i).along x).toAlgHom ≫ r.point ≫ m.hom =
        (r'.point ≫ m'.hom) ≫ a.map.hom := by
      refine (congrArg (algHomEquivSpec _ ≫ ·) hp).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (spec_along_point (a.restrictObj i) x)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (rU'.point ≫ ·)
        (restrictTorsorMap_hom i a)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.map.hom) hp'.symm)
    have e₂ : algHomEquivSpec ((a.restrictObj i).along x).toAlgHom ≫
        algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues x R) rU.torsor.A) ≫ b =
        algHomEquivSpec (IsScalarTower.toAlgHom k (pointValues x R) rU'.torsor.A) ≫ b :=
      (algHomEquivSpec_comp_assoc _ _ _).symm.trans (congrArg (algHomEquivSpec · ≫ b)
        (AlgHom.ext fun s => ((a.restrictObj i).along x).map_algebraMap s))
    have h₀' := Eq.subst (motive := fun z => IsParameterClose _ z _) (Category.assoc _ _ _).symm
      (h₀.comp ((a.restrictObj i).along x).toAlgHom)
    have h₂ := Eq.subst (motive := fun z => IsParameterClose _ (z ≫ _) _) e₁
      (Eq.subst (motive := fun z => IsParameterClose _ _ z) e₂ h₀')
    refine (algHomEquivSpec_comp_assoc _ _ _).trans ?_
    refine (congrArg (algHomEquivSpec _ ≫ ·) (isTransported_inverseHom a.bundle.connection
      (LocalSystemPoint.restrictConnection i a.bundle) (LocalSystemPoint.restrictMap i a.bundle) x
        h₀)).trans ((τ.comp_map _ _ _ h₀ h₀').trans ?_)
    refine (τ.map_congr e₁ e₂ (h' := h₂)).trans
      ((a.map.map_comp_transport a.isCompatible _ _ h₁ h₂).trans ?_)
    refine (congrArg (· ≫ a.map.hom) (isTransported_inverseHom a.small.connection
      (LocalSystemPoint.restrictConnection i a.small) (LocalSystemPoint.restrictMap i a.small) x
        h₁).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (algHomEquivSpec _ ≫ ·) (spec_along_point a y).symm).trans ?_
    exact (algHomEquivSpec_comp_assoc _ _ _).symm
  · refine (congrArg ((a.restrictObj i).along x).toAlgHom (φ.map_algebraMap s)).trans ?_
    refine (((a.restrictObj i).along x).map_algebraMap _).trans ?_
    exact ((congrArg φ'.toAlgHom ((a.along y).map_algebraMap s)).trans (φ'.map_algebraMap s)).symm

variable {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) [Algebra.Smooth k H]

/-- **The maps to the induced torsors commute with inverse images.** -/
theorem inverseTorsorApp_comp_toInduced (a : Reduction π X) (x : ReductionPoint U) :
    (inverseTorsorApp a.bundle.connection (LocalSystemPoint.restrictConnection i a.bundle)
        (LocalSystemPoint.restrictMap i a.bundle) x).hom ≫
        (toInduced hμ).app (a.restrictObj i, x) =
      (toInduced hμ).app (a, (ReductionPoint.map i).obj x) ≫
        (inducedFunctor π hμ).map (inverseTorsorApp a.small.connection
          (LocalSystemPoint.restrictConnection i a.small)
          (LocalSystemPoint.restrictMap i a.small) x).hom := by
  have key : ∀ z : Reduction π U × ReductionPoint U,
      (inducedAlong π hμ ((smallTorsors π U).obj z)).toAlgHom.comp
          ((toInduced hμ).app z).map.toAlgHom = (z.1.along z.2).toAlgHom := fun z =>
    ((inducedAlong π hμ ((smallTorsors π U).obj z)).existsUnique_lift hμ
      (z.1.along z.2)).exists.choose_spec
  have key' : ∀ z : Reduction π X × ReductionPoint X,
      (inducedAlong π hμ ((smallTorsors π X).obj z)).toAlgHom.comp
          ((toInduced hμ).app z).map.toAlgHom = (z.1.along z.2).toAlgHom := fun z =>
    ((inducedAlong π hμ ((smallTorsors π X).obj z)).existsUnique_lift hμ
      (z.1.along z.2)).exists.choose_spec
  refine hom_inducedTorsor_ext π hμ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun u => AlgHom.comp u _)
      (key (a.restrictObj i, x))).trans ((along_comp_inverseHom i a x).trans ?_))
    refine Eq.trans ?_ ((AlgHom.comp_assoc _ _ _).symm.trans ((congrArg (fun u => AlgHom.comp u _)
      (inducedAlong_inducedHom π hμ (inverseTorsorApp a.small.connection
        (LocalSystemPoint.restrictConnection i a.small)
        (LocalSystemPoint.restrictMap i a.small) x).hom)).trans ((AlgHom.comp_assoc _ _ _).trans
          (congrArg _ (key' (a, (ReductionPoint.map i).obj x)))))).symm
    rfl

end Reduction

end LanglandsSpectral

end
