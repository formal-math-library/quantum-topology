import Canon.FiniteGauge.PartitionFunction
import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction

/-!
# Two forms of the partition function of untwisted finite gauge theory

The library describes principal bundles with discrete structure group twice, by
`Canon.FiniteGauge.PrincipalBundle` and by `FiniteGauge.PrincipalBundleB`. This file identifies the
two kinds of bundles, their isomorphisms, their gauge groups and their isomorphism classes, and
deduces that the two partition functions have the same value for every group and every space.

## Main results

* `Published.Links.Gauge.principalBundleEquiv`: the two kinds of principal bundles correspond.
* `Published.Links.Gauge.isoEquiv`: so do their isomorphisms, compatibly with composition.
* `Published.Links.Gauge.isoClassesEquiv`: so do their isomorphism classes.
* `Published.Links.Gauge.partitionFunction_eq`: the two partition functions are equal.
-/

universe u v

namespace Published.Links.Gauge

open CategoryTheory

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- Principal bundles in the sense of `Canon.FiniteGauge.PrincipalBundle` correspond to those of
`FiniteGauge.PrincipalBundleB`, with the same total space, topology, action and projection. -/
@[simps]
def principalBundleEquiv :
    Canon.FiniteGauge.PrincipalBundle G X ≃ FiniteGauge.PrincipalBundleB G X where
  toFun P := ⟨P.TotalSpace, P.proj, P.isQuotientCoveringMap⟩
  invFun P := ⟨P.TotalSpace, P.proj, P.isQuotientCoveringMap⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {P Q R : Canon.FiniteGauge.PrincipalBundle G X}

/-- An equivariant homeomorphism over the base, `Canon.FiniteGauge.PrincipalBundle.Iso`, is the same
as an isomorphism in the category of the bundles `FiniteGauge.PrincipalBundleB`. -/
def isoEquiv : P.Iso Q ≃ (principalBundleEquiv P ≅ principalBundleEquiv Q) where
  toFun φ :=
    { hom := ⟨φ, φ.toHomeomorph.continuous, φ.map_smul, φ.proj_apply⟩
      inv := ⟨φ.symm, φ.symm.toHomeomorph.continuous, φ.symm.map_smul, φ.symm.proj_apply⟩
      hom_inv_id := FiniteGauge.PrincipalBundleB.Hom.ext <|
        funext φ.toHomeomorph.symm_apply_apply
      inv_hom_id := FiniteGauge.PrincipalBundleB.Hom.ext <|
        funext φ.toHomeomorph.apply_symm_apply }
  invFun e :=
    { toHomeomorph :=
        { toFun := e.hom.toFun
          invFun := e.inv.toFun
          left_inv := congrFun (congrArg FiniteGauge.PrincipalBundleB.Hom.toFun e.hom_inv_id)
          right_inv := congrFun (congrArg FiniteGauge.PrincipalBundleB.Hom.toFun e.inv_hom_id)
          continuous_toFun := e.hom.continuous_toFun
          continuous_invFun := e.inv.continuous_toFun }
      map_smul' := e.hom.map_smul'
      proj_apply' := e.hom.proj_toFun }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two descriptions of an isomorphism have the same underlying map of total spaces. -/
@[simp]
theorem isoEquiv_hom_toFun (φ : P.Iso Q) : (isoEquiv φ).hom.toFun = φ :=
  rfl

/-- The correspondence of isomorphisms respects composition. -/
@[simp]
theorem isoEquiv_trans (φ : P.Iso Q) (ψ : Q.Iso R) :
    isoEquiv (φ.trans ψ) = isoEquiv φ ≪≫ isoEquiv ψ :=
  rfl

/-- The gauge group of a bundle, `Canon.FiniteGauge.PrincipalBundle.Aut`, is its group of
automorphisms in the category of the bundles `FiniteGauge.PrincipalBundleB`. -/
def autEquiv (P : Canon.FiniteGauge.PrincipalBundle G X) :
    P.Aut ≃* Aut (principalBundleEquiv P) where
  __ := isoEquiv
  map_mul' _ _ := rfl

/-- The isomorphism classes `Canon.FiniteGauge.IsoClasses` correspond to those of the category of
the bundles `FiniteGauge.PrincipalBundleB`. -/
def isoClassesEquiv :
    Canon.FiniteGauge.IsoClasses G X ≃
      Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB G X)) :=
  Quot.congr principalBundleEquiv fun _ _ ↦ isoEquiv.nonempty_congr

/-- The class of a bundle goes to the class of the corresponding bundle. -/
@[simp]
theorem isoClassesEquiv_isoClass (P : Canon.FiniteGauge.PrincipalBundle G X) :
    isoClassesEquiv P.isoClass = Quotient.mk _ (principalBundleEquiv P) :=
  rfl

/-- The mass of a class, `Canon.FiniteGauge.IsoClasses.mass`, is the mass
`FiniteGauge.PrincipalBundleB.mass` of any bundle in it. -/
theorem mass_isoClass (P : Canon.FiniteGauge.PrincipalBundle G X) :
    P.isoClass.mass = (principalBundleEquiv P).mass := by
  rw [FiniteGauge.PrincipalBundleB.mass, one_div, ← Nat.card_congr (autEquiv P).toEquiv]
  rfl

/-- **Partition functions.** The partition functions `Canon.FiniteGauge.partitionFunction` and
`FiniteGauge.partitionFunction` of untwisted finite gauge theory are equal, for every structure
group `G` and every space `X`. -/
theorem partitionFunction_eq (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] :
    Canon.FiniteGauge.partitionFunction G X = FiniteGauge.partitionFunction G X := by
  refine finsum_eq_of_bijective isoClassesEquiv isoClassesEquiv.bijective fun c ↦ ?_
  obtain ⟨P, rfl⟩ := Canon.FiniteGauge.PrincipalBundle.exists_isoClass_eq c
  exact mass_isoClass P

end Published.Links.Gauge
