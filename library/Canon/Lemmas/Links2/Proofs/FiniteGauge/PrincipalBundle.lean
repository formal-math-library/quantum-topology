/-
Principal bundles with discrete structure group of the two parts of the library.
-/
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Other.Proofs.Lemmas.FiniteGauge.Bundle

/-!
# Principal bundles with discrete structure group

The principal bundles `Canon.FiniteGauge.PrincipalBundle G X` of the proofs and the official
`FiniteGauge.PrincipalBundleB G X` have the same data, and the isomorphisms of the first are the
morphisms of the second.

## Main definitions

* `Published2.Links.FiniteGauge.principalBundle`: the equivalence of the two types of bundles.
* `Published2.Links.FiniteGauge.isoEquivHom`: the equivalence of isomorphisms and morphisms.
-/

universe u v

open CategoryTheory FiniteGauge

noncomputable section

namespace Published2.Links.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]

/-- The principal bundles of the two parts of the library correspond: the total space, the action and the
projection are the same. -/
@[simps]
def principalBundle : Canon.FiniteGauge.PrincipalBundle G X ≃ PrincipalBundleB G X where
  toFun P :=
    { TotalSpace := P.TotalSpace
      proj := P.proj
      isQuotientCoveringMap := P.isQuotientCoveringMap }
  invFun P :=
    { TotalSpace := P.TotalSpace
      proj := P.proj
      isQuotientCoveringMap := P.isQuotientCoveringMap }
  left_inv _ := rfl
  right_inv _ := rfl

variable {P Q : Canon.FiniteGauge.PrincipalBundle G X}

/-- The isomorphisms of bundles in the proofs are the official morphisms, with the same maps of
total spaces: every morphism of principal bundles is invertible. -/
def isoEquivHom : P.Iso Q ≃ (principalBundle P ⟶ principalBundle Q) where
  toFun φ := ⟨φ.toHomeomorph, φ.toHomeomorph.continuous, φ.map_smul', φ.proj_apply'⟩
  invFun φ :=
    { toHomeomorph :=
        { toFun := φ.toFun
          invFun := (inv φ).toFun
          left_inv := fun p => congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.hom_inv_id φ)) p
          right_inv := fun q => congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.inv_hom_id φ)) q
          continuous_toFun := φ.continuous_toFun
          continuous_invFun := (inv φ).continuous_toFun }
      map_smul' := φ.map_smul'
      proj_apply' := φ.proj_toFun }
  left_inv _ := Canon.FiniteGauge.PrincipalBundle.Iso.ext fun _ => rfl
  right_inv _ := rfl

/-- The map of total spaces of the morphism of an isomorphism is the isomorphism. -/
@[simp]
theorem isoEquivHom_toFun (φ : P.Iso Q) (p : P.TotalSpace) :
    (isoEquivHom φ).toFun p = φ p :=
  rfl

end Published2.Links.FiniteGauge

end
