/-
Hyperbolic space without the translates of closed horoballs.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData
import Canon.Published2.Cusp.TruncatedSpace

/-!
# Hyperbolic space without the translates of closed horoballs

The deformation theory of the proofs writes a closed horoball by a Möbius transformation and a
height. The set that is left of hyperbolic space when the translates of such horoballs under a group
are removed, `Canon.coreRegion`, is the official truncated space of these horoballs.

## Main results

* `Published2.Links.Cusp.preimage_coreRegion`: the comparison, for all heights.
* `Published2.Links.Cusp.preimage_coreRegion_closedHoroball`: the same with official horoballs.
-/

open Hyperbolic
open scoped MatrixGroups

namespace Published2.Links.Cusp

variable (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {ι : Type*} (g : ι → SL(2, ℂ))
  (h : ι → ℝ)

/-- **Truncated hyperbolic space**: the points outside all translates of the closed horoballs in the
sense of the proofs are the official truncated space, for every group of isometries and all
horoballs. -/
theorem preimage_coreRegion :
    UpperHalfSpace.toOther ⁻¹' Canon.coreRegion (otherGroup Γ) g h =
      Published2.Cusp.truncatedSpace Γ fun i => (fun p => g i • p) '' {p | h i ≤ p.t} := by
  have h1 (γ : Γ) (i : ι) (p : UpperHalfSpace) :
      ((g i)⁻¹ • otherGroupEquiv Γ γ • p.toOther).height < h i ↔
        γ.1 p ∉ (fun p => g i • p) '' {p | h i ≤ p.t} := by
    rw [otherGroupEquiv_smul, ← UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_height,
      ← not_le, Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  ext p
  constructor
  · rintro hp γ hγ i ⟨q, hq, rfl⟩
    refine (h1 ⟨γ, hγ⟩⁻¹ i (γ q)).1 (hp i _) ?_
    exact (γ.symm_apply_apply q).symm ▸ hq
  · intro hp i δ
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv Γ).surjective δ
    exact (h1 γ i p).2 fun hq => hp _ (γ⁻¹).2 i ⟨_, hq, γ.1.symm_apply_apply p⟩

/-- The same for positive heights, with the official closed horoballs. -/
theorem preimage_coreRegion_closedHoroball (hh : ∀ i, 0 < h i) :
    UpperHalfSpace.toOther ⁻¹' Canon.coreRegion (otherGroup Γ) g h =
      Published2.Cusp.truncatedSpace Γ fun i =>
        closedHoroball (g i * dilationMatrix (h i) (hh i)) := by
  simp only [preimage_coreRegion, closedHoroball_mul_dilationMatrix]

end Published2.Links.Cusp
