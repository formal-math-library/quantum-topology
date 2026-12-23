/-
The states of finite gauge theory twisted by a cocycle: the invariant sections of the proofs and the
official states.
-/
import Canon.Lemmas.FiniteGauge.BundleLineState
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Line
import Canon.Other.Proofs.Lemmas.FiniteGauge.StateSpace

/-!
# The state space of twisted finite gauge theory

A circle-valued cocycle of degree `d + 1` of a finite group gives every closed oriented manifold of
dimension `d` a space of states.  In the proofs a state is a family of elements of the lines of all
principal bundles that is invariant under the isomorphisms of bundles.  Officially it is a function
of the path transport of a flat bundle and of a fundamental cycle.  The two spaces are isomorphic in
every dimension, and the isomorphism keeps the values: the value of the official state at the
transport of a bundle, relative to a choice of a point in every fibre, is the value of the family at
the bundle and the labelling of the chosen points.

## Main definitions

* `Published2.Links.FiniteGauge.invariantSectionEquiv`: the invariant sections of the lines.
* `Published2.Links.FiniteGauge.twistedStateEquiv`: the state spaces.

## Main results

* `Published2.Links.FiniteGauge.twistedStateEquiv_apply`: the values of a state.
-/

open AlgebraicTopology CategoryTheory groupCohomology
open BordismB (ClosedOrientedManifold FundamentalCycle)

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (Y : ClosedOrientedManifold d)

/-- **The invariant sections agree**: the families of elements of the lines of all bundles that are
invariant under the isomorphisms of bundles are the official sections of the line bundle. -/
def invariantSectionEquiv :
    (Canon.FiniteGauge.invariantSections Y.orientation.toOther fun g => Additive.ofMul (α g)).1
      ≃ₗ[ℂ] invariantSectionSpace Y (bundleLineFunctor α hα Y) where
  toFun s := invariantSectionSpace.mk
    (fun Q => lineEquiv hα (principalBundle.symm Q) ⟨s.1 (principalBundle.symm Q), s.2.1 _⟩)
    fun {Q Q'} φ => (lineEquiv_lineMap hα (isoEquivHom.symm φ)
      ⟨s.1 (principalBundle.symm Q), s.2.1 _⟩).symm.trans
        (congrArg (lineEquiv hα (principalBundle.symm Q'))
          (s.2.2 (principalBundle.symm Q) (principalBundle.symm Q') (isoEquivHom.symm φ)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s := ⟨fun P => ((lineEquiv hα P).symm (s (official P))).1,
    fun P => ((lineEquiv hα P).symm (s (official P))).2, fun P Q φ => by
      refine (lineEquiv hα Q).injective ?_
      rw [lineEquiv_lineMap]
      refine (congrArg (nerveBundleLine.map (isoHom φ))
        ((lineEquiv hα P).apply_symm_apply (s (official P)))).trans ?_
      refine Eq.trans ?_ ((lineEquiv hα Q).apply_symm_apply (s (official Q))).symm
      exact invariantSectionSpace.map_apply s (isoHom φ)⟩
  left_inv s := Subtype.ext (funext fun P => congrArg Subtype.val
    ((lineEquiv hα P).symm_apply_apply ⟨s.1 P, s.2.1 P⟩))
  right_inv s := Subtype.ext (funext fun Q =>
    (lineEquiv hα (principalBundle.symm Q)).apply_symm_apply (s Q))

/-- **The state spaces agree**, for every closed oriented manifold and every cocycle of a finite
group. -/
def twistedStateEquiv :
    (Canon.FiniteGauge.twistedStateSpace Y.orientation.toOther
      fun g => Additive.ofMul (α g)).1 ≃ₗ[ℂ] StateSpace α hα Y :=
  (Canon.FiniteGauge.stateSpaceEquivInvariantSections _ _).trans
    ((invariantSectionEquiv hα Y).trans StateSpace.sectionsEquiv.symm)

/-- The value of the official state of a family at the transport of a bundle, relative to chosen
points, is the value of the family at the bundle and at the choice of these points. -/
theorem twistedStateEquiv_apply
    (v : (Canon.FiniteGauge.twistedStateSpace Y.orientation.toOther
      fun g => Additive.ofMul (α g)).1)
    (P : Canon.FiniteGauge.PrincipalBundle G Y.carrier) (S : ∀ x, P.proj ⁻¹' {x})
    (y : FundamentalCycle Y) :
    twistedStateEquiv hα Y v ((official P).toPathTransport S) y.chain =
      v.1 P.isoClass ⟨P, rfl⟩ (choiceEquiv P (S, y)) := by
  have h := StateSpace.sectionsEquiv_apply (twistedStateEquiv hα Y v) (official P) S y
  rw [← h]
  exact congrArg (fun s : invariantSectionSpace Y (bundleLineFunctor α hα Y) =>
    (show nerveBundleLine α hα (official P) from s (official P)) S y)
      (StateSpace.sectionsEquiv.apply_symm_apply _)

end Published2.Links.FiniteGauge
