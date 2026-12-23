/-
The isomorphism of principal bundles with the same holonomy, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.Lemmas.FiniteGauge.Classification
import Canon.Published2.FiniteGauge.HolonomyIso

/-!
# Principal bundles with the same holonomy

Two principal bundles with chosen points over one point of the base and with the same holonomy there
have one isomorphism that respects the points. The proofs construct it by transport along paths;
officially it is the isomorphism with this property.
-/

universe u v

open Canon.FiniteGauge.PrincipalBundle

namespace Published2.Links.FiniteGauge

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] {P Q : Canon.FiniteGauge.PrincipalBundle G X} {x : X}
  {e : P.proj ⁻¹' {x}} {e' : Q.proj ⁻¹' {x}}

/-- **The isomorphisms agree**: for all principal bundles with chosen points and the same holonomy
over a path-connected and locally path-connected space, the isomorphism of the proofs is the
official one. -/
theorem isoEquivHom_isoOfMonodromyEq (h : P.monodromyHom e = Q.monodromyHom e') :
    isoEquivHom (isoOfMonodromyEq h) = (Published2.FiniteGauge.isoOfHolonomyEq
      (P := principalBundle P) (Q := principalBundle Q) (e := e) (e' := e') h).hom :=
  FiniteGauge.PrincipalBundleB.hom_ext_of_apply_eq _ _ e.1 <|
    (congrArg Subtype.val (mapFiber_isoOfMonodromyEq h)).trans
      (Published2.FiniteGauge.existsUnique_iso_apply_eq (P := principalBundle P)
        (Q := principalBundle Q) (e := e) (e' := e') h).choose_spec.1.symm

end Published2.Links.FiniteGauge
