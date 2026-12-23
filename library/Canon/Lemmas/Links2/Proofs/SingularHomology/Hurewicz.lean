/-
The Hurewicz isomorphism in degree one of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Links2.Proofs.SingularHomology.HurewiczCommutative
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz

/-!
# The two Hurewicz isomorphisms in degree one

`Canon.Hurewicz.toOpcycles x` and its linear form `toOpcyclesHom x` send the class of a loop at `x`
to the singular simplex of the loop, in the group `C₁ / B₁` of singular 1-chains modulo boundaries;
`Canon.Hurewicz.hurewiczIso x` is the isomorphism of `π₁(X, x)ᵃᵇ` with the first homology group that
they give.  The official notions are the Hurewicz map `Published2.Homology.hurewiczMap` and the
Hurewicz isomorphism `Published2.Homology.hurewiczIso`.

The two homology groups differ only in the coefficients, `ℤ` or its copy `ULift ℤ`, and are
identified by `AlgebraicTopology.otherHomologyEquiv`.

## Main results

* `Published2.Links.Hurewicz.toOpcycles_eq`, `toOpcyclesHom_eq`: for every space the map to
  `C₁ / B₁` is the official Hurewicz map, followed by the inclusion of the homology group.
* `Published2.Links.Hurewicz.hurewiczIso_eq`: for every path-connected space the two isomorphisms
  agree.
-/

open AlgebraicTopology CategoryTheory

noncomputable section

namespace Published2.Links.Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- The map from the fundamental group to the chains modulo boundaries is the official Hurewicz
map, followed by the inclusion of first homology. -/
theorem toOpcycles_abelianizedClass (x : X) (p : FundamentalGroup X x) :
    Canon.Hurewicz.toOpcycles x (Canon.abelianizedClass p) =
      ((Canon.singularChainComplex X).homologyι 1).hom
        (otherHomologyEquiv 1 X (Homology.hurewiczMap x p).toAdd) := by
  rw [Homology.toAdd_hurewiczMap]
  refine Eq.trans ?_ (congrArg ((Canon.singularChainComplex X).homologyι 1).hom
    (map_loopClass (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (B := ModuleCat.of ℤ ℤ)
      ULift.moduleEquiv (LinearEquiv.refl ℤ ℤ) intCoeffIso.hom rfl x (Additive.ofMul p)).symm)
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  exact (_root_.Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
    γ).symm

/-- **The map to chains modulo boundaries.**  For every space `X` and every base point the map from
`π₁(X, x)ᵃᵇ` to the chains modulo boundaries is the map that the official Hurewicz map gives on the
abelianisation, followed by the inclusion of first homology. -/
theorem toOpcycles_eq (x : X) (a : Abelianization (FundamentalGroup X x)) :
    Canon.Hurewicz.toOpcycles x (Additive.ofMul a) =
      ((Canon.singularChainComplex X).homologyι 1).hom
        (otherHomologyEquiv 1 X (Abelianization.lift (Homology.hurewiczMap x) a).toAdd) := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
  exact toOpcycles_abelianizedClass x p

/-- The same for the linear form of the map. -/
theorem toOpcyclesHom_eq (x : X) (a : Abelianization (FundamentalGroup X x)) :
    (Canon.Hurewicz.toOpcyclesHom x).hom (Additive.ofMul a) =
      ((Canon.singularChainComplex X).homologyι 1).hom
        (otherHomologyEquiv 1 X (Abelianization.lift (Homology.hurewiczMap x) a).toAdd) :=
  toOpcycles_eq x a

/-- **The Hurewicz isomorphism.**  For every path-connected space `X` and every base point the
isomorphism of the proofs is the official one. -/
theorem hurewiczIso_eq [PathConnectedSpace X] (x : X)
    (a : Abelianization (FundamentalGroup X x)) :
    (Canon.Hurewicz.hurewiczIso x).hom.hom (Additive.ofMul a) =
      otherHomologyEquiv 1 X (Homology.hurewiczIso x a).toAdd := by
  apply (ModuleCat.mono_iff_injective ((Canon.singularChainComplex X).homologyι 1)).1 inferInstance
  exact (ConcreteCategory.congr_hom (Canon.Hurewicz.toHomology_ι x) (Additive.ofMul a)).trans
    (toOpcycles_eq x a)

end Published2.Links.Hurewicz
