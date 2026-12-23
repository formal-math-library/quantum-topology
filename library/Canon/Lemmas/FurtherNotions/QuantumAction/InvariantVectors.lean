/-
Diffeomorphic 3-manifolds with framed links have one vector where a mapping cylinder acts.
-/
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.CGP.GluingDiffeomorphic
import Canon.Lemmas.FurtherNotions.MappingCylinder.CylinderGluing
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.Vectors
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# Vectors of diffeomorphic 3-manifolds

The vector in `V_p(S)` of a 3-manifold with boundary `S` and a framed link should depend on the two
only up to diffeomorphism.  This holds where the values of `θ_p` are unique.  It also holds where
the mapping cylinder of some diffeomorphism of `S` has an injective operator, since a gluing of the
mapping cylinder to one of two diffeomorphic 3-manifolds is a gluing to the other.

## Main definitions

* `FurtherNotions.QuantumAction.HasInvariantVectors p A S`: diffeomorphic 3-manifolds have one vector.

## Main results

* `WRT.HasUniqueValues.hasInvariantVectors`, where the values of `θ_p` are unique.
* `FurtherNotions.QuantumAction.hasInvariantVectors_of_isBordismOperator`, where a mapping cylinder
  acts.
* `FurtherNotions.QuantumAction.HasInvariantVectors.mk_eq_mk_of_isGluing`: the vector of a gluing.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

/-- Diffeomorphic 3-manifolds with boundary `S`, of one weight and with framed links which the
diffeomorphism carries to each other, have one vector in `V_p(S)`. -/
def HasInvariantVectors (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) : Prop :=
  ∀ ⦃E : ExtendedSurface⦄ [IsEmpty E.surface.carrier] ⦃M M' : ExtendedBordismB E S⦄
    ⦃φ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier⦄,
    CGP.IsBordismEquiv M.toBordismB M'.toBordismB φ → M'.weight = M.weight →
      ∀ (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
        (L' : FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier),
        (L' : Set M'.toBordismB.carrier) = φ '' L → StateSpace.mk p A M L = StateSpace.mk p A M' L'

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- Diffeomorphic 3-manifolds have one vector where the values of `θ_p` are unique. -/
theorem _root_.WRT.HasUniqueValues.hasInvariantVectors (hu : HasUniqueValues p A) :
    HasInvariantVectors p A S := by
  intro E hE M M' φ hφ hw L L' hL
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  exact e.injective ((he E hE M L).trans
    ((hu.mk_eq_mk_of_diffeomorph _ φ hφ.1 hφ.2.2 hw hL).trans (he E hE M' L').symm))

/-- **Diffeomorphic 3-manifolds have one vector** where the mapping cylinder of some diffeomorphism
of their boundary has an injective operator. -/
theorem hasInvariantVectors_of_isBordismOperator
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f}
    {U : Module.End ℂ (StateSpace p A S)} (hi : Injective U)
    (hU : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U) :
    HasInvariantVectors p A S := by
  intro E _ M M' φ hφ hw L L' hL
  obtain ⟨X, K, j₁, j₂, ⟨hg, β, hβ, hX⟩, hK⟩ :=
    MappingCylinder.exists_isGluing_mappingCylinder M' L' f hf
  refine hi ((hU M X L K (j₁ ∘ φ) j₂ ⟨hg.congr_left hφ, β, hβ, ?_⟩ ?_).trans
    (hU M' X L' K j₁ j₂ ⟨hg, β, hβ, hX⟩ hK).symm)
  · rw [hX, hw, hφ.pushLagrangian_eq]
  · rw [hK, hL, image_comp]

/-- Two gluings of a 3-manifold and one bordism, with framed links which are the unions of the
images of the same sets, have one vector. -/
theorem HasInvariantVectors.mk_eq_mk_of_isGluing (hS : HasInvariantVectors p A S)
    {S₀ : ExtendedSurface} {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
    {W : ExtendedBordismB E.1 S₀} {L : Set W.toBordismB.carrier} {C : ExtendedBordismB S₀ S}
    {K : Set C.toBordismB.carrier} {X X' : ExtendedBordismB E.1 S} {LX : Set X.toBordismB.carrier}
    {hLX : (BandedPoints.empty S).IsTangle X.toBordismB.outCollar LX}
    {LX' : Set X'.toBordismB.carrier}
    {hLX' : (BandedPoints.empty S).IsTangle X'.toBordismB.outCollar LX'}
    {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : C.toBordismB.carrier → X.toBordismB.carrier}
    {i₁ : W.toBordismB.carrier → X'.toBordismB.carrier}
    {i₂ : C.toBordismB.carrier → X'.toBordismB.carrier}
    (h : W.IsGluing C X j₁ j₂) (h' : W.IsGluing C X' i₁ i₂) (hX : LX = j₁ '' L ∪ j₂ '' K)
    (hX' : LX' = i₁ '' L ∪ i₂ '' K) :
    PointStateSpace.mk p A (⟨E, X, LX, hLX⟩ : PointFilling (BandedPoints.empty S)) =
      PointStateSpace.mk p A ⟨E, X', LX', hLX'⟩ := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hg.exists_isBordismEquiv hg'
  obtain ⟨N, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff X _).1 hLX
  obtain ⟨N', rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff X' _).1 hLX'
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  have := E.2
  refine (he E.1 E.2 X N).symm.trans ((congrArg e (hS hψ ?_ N N' ?_)).trans (he E.1 E.2 X' N'))
  · rw [hw, hw', hβ.eq (k := 1) hβ']
  · rw [hX, hX', image_union, image_image, image_image]
    simp only [hψ₁, hψ₂]

end FurtherNotions.QuantumAction
