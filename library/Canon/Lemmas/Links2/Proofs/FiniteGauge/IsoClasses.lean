/-
The isomorphism classes of principal bundles with their masses: the versions of the proofs and the
official ones.
-/
import Canon.FiniteGauge.IsoClassMeasure
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.TQFT.FiniteGauge.PartitionFunction

/-!
# The masses of the isomorphism classes of principal bundles

The isomorphism classes of principal bundles with a discrete structure group are the same in the
proofs and officially, and so are their masses: one over the order of the group of automorphisms of
a bundle in the class.

## Main definitions

* `Published2.Links.FiniteGauge.isoClassesEquiv`: the bijection of the isomorphism classes.

## Main results

* `Published2.Links.FiniteGauge.isoClassMeasure_isoClassesEquiv`: the masses agree.
* `Published2.Links.FiniteGauge.partitionFunction_eq`: the total masses agree.
-/

universe u v

open CategoryTheory FiniteGauge

namespace Published2.Links.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- Two bundles are isomorphic in the proofs exactly when they are in the category of bundles. -/
theorem isIsomorphic_principalBundle_iff {P Q : Canon.FiniteGauge.PrincipalBundle G X} :
    IsIsomorphic (principalBundle P) (principalBundle Q) ↔ Nonempty (P.Iso Q) :=
  ⟨fun ⟨e⟩ => ⟨isoEquivHom.symm e.hom⟩, fun ⟨φ⟩ => ⟨asIso (isoEquivHom φ)⟩⟩

/-- **The isomorphism classes of bundles agree**, for every discrete group and every base. -/
def isoClassesEquiv : Canon.FiniteGauge.IsoClasses G X ≃
    Quotient (isIsomorphicSetoid (PrincipalBundleB G X)) :=
  Quot.congr principalBundle fun _ _ => isIsomorphic_principalBundle_iff.symm

/-- The class of a bundle goes to the class of the official bundle. -/
@[simp]
theorem isoClassesEquiv_isoClass (P : Canon.FiniteGauge.PrincipalBundle G X) :
    isoClassesEquiv P.isoClass = Quotient.mk _ (principalBundle P) :=
  rfl

/-- The automorphisms of a bundle are the automorphisms of the official bundle. -/
noncomputable def autEquiv (P : Canon.FiniteGauge.PrincipalBundle G X) :
    P.Aut ≃ Aut (principalBundle P) where
  toFun φ := asIso (isoEquivHom φ)
  invFun e := isoEquivHom.symm e.hom
  left_inv φ := isoEquivHom.symm_apply_apply φ
  right_inv e := Iso.ext (isoEquivHom.apply_symm_apply e.hom)

/-- **The masses of the isomorphism classes agree**: for every discrete group and every base, the
official measure of a class of bundles is the mass of the class in the proofs. -/
theorem isoClassMeasure_isoClassesEquiv (c : Canon.FiniteGauge.IsoClasses G X) :
    isoClassMeasure (isoClassesEquiv c) = c.mass := by
  obtain ⟨P, rfl⟩ := Canon.FiniteGauge.PrincipalBundle.exists_isoClass_eq c
  change 1 / (Nat.card (Aut (principalBundle P)) : ℚ) = (Nat.card P.Aut : ℚ)⁻¹
  rw [one_div, Nat.card_congr (autEquiv P)]

variable (G X) in
/-- The partition functions of the untwisted theory agree, for every discrete group and every
space. -/
theorem partitionFunction_eq :
    Canon.FiniteGauge.partitionFunction G X = partitionFunction G X :=
  finsum_eq_of_bijective isoClassesEquiv isoClassesEquiv.bijective fun c =>
    (isoClassMeasure_isoClassesEquiv c).symm

end Published2.Links.FiniteGauge
