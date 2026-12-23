import Canon.FiniteGauge.IsoClassMeasure
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction

/-!
# Principal bundles with a discrete group

`Canon.FiniteGauge.PrincipalBundle` and `FiniteGauge.PrincipalBundleB` hold the same data: a total
space, a right action of the group and a projection that is the quotient by the action.  An
isomorphism of the first kind is an equivariant homeomorphism over the base, and a morphism of the
second kind an equivariant continuous map over the base, which is always a homeomorphism.

## Main results

* `bundleEquiv`: the two types of bundles are in bijection.
* `isoEquiv`: isomorphisms correspond to morphisms.
* `isoClassEquiv`: isomorphism classes correspond.
* `isoClassMeasure_isoClassEquiv`: a class has the same mass for both.
* `partitionFunction_eq`: the untwisted partition functions are equal.
-/

universe u v

open CategoryTheory

namespace Published3.Links.GaugeBundle

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- A bundle of the proofs as an official one, with the same total space, action and projection. -/
@[reducible]
def toOfficial (P : Canon.FiniteGauge.PrincipalBundle G X) : FiniteGauge.PrincipalBundleB G X where
  TotalSpace := P.TotalSpace
  proj := P.proj
  isQuotientCoveringMap := P.isQuotientCoveringMap

/-- An official bundle as one of the proofs, with the same total space, action and projection. -/
@[reducible]
def ofOfficial (P : FiniteGauge.PrincipalBundleB G X) : Canon.FiniteGauge.PrincipalBundle G X where
  TotalSpace := P.TotalSpace
  proj := P.proj
  isQuotientCoveringMap := P.isQuotientCoveringMap

variable (G X) in
/-- The two types of bundles are in bijection. -/
@[simps]
def bundleEquiv :
    Canon.FiniteGauge.PrincipalBundle G X ≃ FiniteGauge.PrincipalBundleB G X where
  toFun := toOfficial
  invFun := ofOfficial
  left_inv _ := rfl
  right_inv _ := rfl

variable {P Q : Canon.FiniteGauge.PrincipalBundle G X}

/-- An isomorphism of bundles of the proofs is a morphism of official bundles. -/
def isoHom (φ : P.Iso Q) : toOfficial P ⟶ toOfficial Q where
  toFun := φ
  continuous_toFun := φ.toHomeomorph.continuous
  map_smul' := φ.map_smul
  proj_toFun := φ.proj_apply

/-- Isomorphisms of bundles of the proofs correspond to morphisms of official bundles. -/
noncomputable def isoEquiv (P Q : Canon.FiniteGauge.PrincipalBundle G X) :
    P.Iso Q ≃ (toOfficial P ⟶ toOfficial Q) where
  toFun := isoHom
  invFun f :=
    { toHomeomorph :=
        { toFun := f.toFun
          invFun := (inv f).toFun
          left_inv := fun p => congrArg (fun g : toOfficial P ⟶ toOfficial P => g.toFun p)
            (IsIso.hom_inv_id f)
          right_inv := fun q => congrArg (fun g : toOfficial Q ⟶ toOfficial Q => g.toFun q)
            (IsIso.inv_hom_id f)
          continuous_toFun := f.continuous_toFun
          continuous_invFun := (inv f).continuous_toFun }
      map_smul' := f.map_smul'
      proj_apply' := f.proj_toFun }
  left_inv _ := Canon.FiniteGauge.PrincipalBundle.Iso.ext fun _ => rfl
  right_inv _ := rfl

/-- Two bundles are isomorphic in one sense exactly when they are in the other. -/
theorem nonempty_iso_iff : Nonempty (P.Iso Q) ↔ IsIsomorphic (toOfficial P) (toOfficial Q) :=
  (isoEquiv P Q).nonempty_congr.trans isIsomorphic_iff_nonempty_hom.symm

variable (G X) in
/-- The isomorphism classes of bundles of the two kinds correspond. -/
def isoClassEquiv : Canon.FiniteGauge.IsoClasses G X ≃
    Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB G X)) :=
  Quot.congr (bundleEquiv G X) fun _ _ => nonempty_iso_iff

/-- The class of a bundle corresponds to the class of the same bundle. -/
@[simp]
theorem isoClassEquiv_isoClass (P : Canon.FiniteGauge.PrincipalBundle G X) :
    isoClassEquiv G X P.isoClass = Quotient.mk _ (toOfficial P) :=
  rfl

/-- A bundle has as many automorphisms in one sense as in the other. -/
theorem card_aut (P : Canon.FiniteGauge.PrincipalBundle G X) :
    Nat.card P.Aut = Nat.card (Aut (toOfficial P)) :=
  (Nat.card_congr (isoEquiv P P)).trans (card_aut_eq_card_end (toOfficial P)).symm

/-- The mass of a class of bundles is its official measure. -/
theorem isoClassMeasure_isoClassEquiv (c : Canon.FiniteGauge.IsoClasses G X) :
    FiniteGauge.isoClassMeasure (isoClassEquiv G X c) = c.mass := by
  obtain ⟨P, rfl⟩ := Canon.FiniteGauge.PrincipalBundle.exists_isoClass_eq c
  show 1 / (Nat.card (Aut (toOfficial P)) : ℚ) = (Nat.card P.Aut : ℚ)⁻¹
  rw [card_aut, one_div]

variable (G X) in
/-- The partition functions of the untwisted theory are equal. -/
theorem partitionFunction_eq :
    Canon.FiniteGauge.partitionFunction G X = FiniteGauge.partitionFunction G X :=
  finsum_eq_of_bijective _ (isoClassEquiv G X).bijective fun c =>
    (isoClassMeasure_isoClassEquiv c).symm

end Published3.Links.GaugeBundle
