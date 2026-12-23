/-
The class of a punctured closed oriented 3-manifold.
-/
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.Puncture
import Canon.Bordism.Basic
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Punctured closed 3-manifolds

A connected closed oriented 3-manifold without the open cube of a ball is a cobordism between discs.
Its class depends on the closed manifold alone.

## Main definitions and results

* `FurtherTheorems.FiniteTypeHomologySphere.IsPunctured C N`: the cobordism `C` is the closed manifold
  `N` without an open cube.
* `FurtherTheorems.FiniteTypeHomologySphere.isPunctured_puncture`: existence.
* `FurtherTheorems.FiniteTypeHomologySphere.IsPunctured.mk_eq`: uniqueness of the class.
-/

open Set FiniteTypeFoundations
open FurtherTheorems.HomologySphereFiltration (IsReversedBall)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

/-- The cobordism `C` between discs is equivalent to the connected closed oriented 3-manifold `N`
without the open cube of a ball. -/
def IsPunctured (C : Cobordism 0 0) (N : BordismB.ClosedOrientedManifold 3) : Prop :=
  ∃ (_ : ConnectedSpace N.carrier) (_ : SecondCountableTopology N.carrier) (i : Space → N.carrier)
    (hi : IsReversedBall N.orientation i), C.Equivalent hi.puncture

variable {C C' : Cobordism 0 0} {N N' : BordismB.ClosedOrientedManifold 3}

/-- A punctured manifold is connected. -/
theorem IsPunctured.connectedSpace (h : IsPunctured C N) : ConnectedSpace N.carrier :=
  h.choose

/-- The punctured manifold is the manifold, punctured. -/
theorem isPunctured_puncture [ConnectedSpace N.carrier] [SecondCountableTopology N.carrier]
    {i : Space → N.carrier} (hi : IsReversedBall N.orientation i) : IsPunctured hi.puncture N :=
  ⟨inferInstance, inferInstance, i, hi, Cobordism.equivalent_of_homeomorph (.refl _) fun _ => rfl⟩

/-- **The class of a punctured manifold depends on the manifold alone.** -/
theorem IsPunctured.mk_eq (h : IsPunctured C N) (h' : IsPunctured C' N')
    (hN : N.orientation.Diffeomorphic N'.orientation) :
    (Quot.mk _ C : CobordismClass 0 0) = Quot.mk _ C' := by
  obtain ⟨_, _, i, hi, hC⟩ := h
  obtain ⟨_, _, i', hi', hC'⟩ := h'
  obtain ⟨φ, hφ⟩ := hN
  have hφi : IsReversedBall N'.orientation (φ ∘ i) :=
    { contMDiff := φ.contMDiff.comp hi.contMDiff
      injective := φ.injective.comp hi.injective
      reverses := fun x => (hφ (i x)).neg.comp (hi.reverses x)
        (φ.contMDiff.mdifferentiableAt (by simp)) (hi.contMDiff.mdifferentiableAt (by simp)) }
  exact (Quot.sound hC).trans ((Quot.sound (hi.equivalent_puncture_of_homeomorph hφi φ.toHomeomorph
    fun _ _ => rfl)).trans ((Quot.sound (hφi.equivalent_puncture hi')).trans (Quot.sound hC').symm))

end FurtherTheorems.FiniteTypeHomologySphere

end
