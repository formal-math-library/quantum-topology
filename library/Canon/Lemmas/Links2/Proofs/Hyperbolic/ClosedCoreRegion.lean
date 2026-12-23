/-
Hyperbolic space without the translates of open horoballs.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCover
import Canon.Published2.Cusp.TruncatedSpace

/-!
# Hyperbolic space without the translates of open horoballs

The proofs write a horoball by a Möbius transformation and a height. The set that is left of
hyperbolic space when the translates of such open horoballs under a group are removed,
`Canon.closedCoreRegion`, is the official truncated space of these horoballs.

## Main results

* `Published2.Links.Cusp.preimage_closedCoreRegion`: the comparison, for all heights.
* `Published2.Links.Cusp.preimage_closedCoreRegion_horoball`: the same with official horoballs.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published2.Links.Cusp

variable (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {ι : Type*} (g : ι → SL(2, ℂ))
  (h : ι → ℝ)

/-- **Truncated hyperbolic space**: the points outside all translates of the open horoballs in the
sense of the proofs are the official truncated space, for every group of isometries and all
horoballs. -/
theorem preimage_closedCoreRegion :
    UpperHalfSpace.toOther ⁻¹' Canon.closedCoreRegion (otherGroup Γ) g h =
      Published2.Cusp.truncatedSpace Γ fun i => (fun p => g i • p) '' {p | h i < p.t} := by
  ext p
  have h1 (γ : Γ) (i : ι) : ((g i)⁻¹ • otherGroupEquiv Γ γ • p.toOther).height ≤ h i ↔
      p ∉ (γ⁻¹ : Γ).1 '' ((fun p => g i • p) '' {p | h i < p.t}) := by
    rw [otherGroupEquiv_smul, ← UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_height,
      ← not_lt, not_iff_not]
    constructor
    · exact fun hp => ⟨_, ⟨_, hp, smul_inv_smul _ _⟩, γ.1.inv_apply_self p⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have : γ.1 ((γ⁻¹ : Γ).1 (g i • q)) = g i • q := γ.1.apply_inv_self _
      rwa [this, inv_smul_smul]
  constructor
  · intro hp γ hγ i
    have := (h1 ⟨γ, hγ⟩⁻¹ i).1 (hp i _)
    rwa [inv_inv] at this
  · intro hp i δ
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv Γ).surjective δ
    exact (h1 γ i).2 (hp _ (γ⁻¹).2 i)

/-- The same for positive heights, with the official open horoballs. -/
theorem preimage_closedCoreRegion_horoball (hh : ∀ i, 0 < h i) :
    UpperHalfSpace.toOther ⁻¹' Canon.closedCoreRegion (otherGroup Γ) g h =
      Published2.Cusp.truncatedSpace Γ fun i => horoball (g i * dilationMatrix (h i) (hh i)) := by
  simp only [preimage_closedCoreRegion, horoball_mul_dilationMatrix]

end Published2.Links.Cusp
