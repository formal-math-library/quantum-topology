/-
Frames are carried by diffeomorphisms of surfaces.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Room

/-!
# Frames on diffeomorphic surfaces

An orientation preserving diffeomorphism carries the frames on a surface to frames on another one,
and the circles that follow them and have room.

## Main definitions

* `FurtherProofs.ContactClass.carriedWindow φ Ψ`: the window on the other surface.

## Main results

* `FurtherProofs.ContactClass.IsFrame.map`: carried frames.
* `FurtherProofs.ContactClass.followsFreely_map_iff`: circles that follow them.
-/

open Set Metric Topology FloerAnalysis
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {κ : Type*} {Z : Set S}
  {Ψ : κ → OpenPartialHomeomorph S ℂ} {ζ : ℂ} {a : Set (Set S)}

/-- Curves that follow a frame are carried with it, and with their room. -/
private theorem FollowsFreely.map (h : FollowsFreely Z Ψ ζ a) (e : S ≃ₜ S')
    {Ψ' : κ → OpenPartialHomeomorph S' ℂ} (hΨ : ∀ j z, (Ψ' j).symm z = e ((Ψ j).symm z)) :
    FollowsFreely (e '' Z) Ψ' ζ (image e '' a) where
  disjoint := by
    rw [← image_sUnion]
    exact disjoint_image_of_injective e.injective h.disjoint
  exists_isGraphOn j := by
    obtain ⟨r, g, h1, h2, hg⟩ := h.exists_isGraphOn j
    refine ⟨r, g, h1, h2, hg.contDiffAt, hg.abs_lt, fun x hx y hy => ?_⟩
    rw [← image_sUnion, hΨ, e.injective.mem_set_image]
    exact hg.mem_iff x hx y hy
  exists_leavesRoom := by
    obtain ⟨C, hC⟩ := h.exists_leavesRoom
    refine ⟨e '' C, e.isClosed_image.2 hC.isClosed, image_mono hC.subset, fun j => ?_, ?_, ?_, ?_⟩
    · rw [← e.image_interior]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hC.image_subset j ⟨z, hz, rfl⟩, (hΨ j z).symm⟩
    · rw [← image_sUnion, ← image_union, ← image_compl_eq e.bijective]
      exact hC.isPreconnected.image _ e.continuous.continuousOn
    · rintro _ ⟨c, hc, rfl⟩ h'
      exact hC.notSubset c hc ((image_subset_image_iff e.injective).1 h')
    · rw [← image_compl_eq e.bijective, ← e.image_closure, ← image_inter e.injective]
      exact hC.nonempty.image e

/-- The window `Ψ` on the surface to which the homeomorphism `e` leads. -/
def carriedWindow (e : S ≃ₜ S') (Ψ : OpenPartialHomeomorph S ℂ) : OpenPartialHomeomorph S' ℂ :=
  e.symm.transOpenPartialHomeomorph Ψ

/-- The square of a carried window. -/
theorem square_carriedWindow (e : S ≃ₜ S') (Ψ : OpenPartialHomeomorph S ℂ) :
    square (carriedWindow e Ψ) = e '' square Ψ :=
  (image_comp e Ψ.symm _)

/-- **Curves follow a frame** on the one surface when their images follow it on the other. -/
theorem followsFreely_map_iff (e : S ≃ₜ S') :
    FollowsFreely (e '' Z) (fun j => carriedWindow e (Ψ j)) ζ (image e '' a) ↔
      FollowsFreely Z Ψ ζ a := by
  refine ⟨fun h => ?_, fun h => h.map e fun _ _ => rfl⟩
  have h' := h.map e.symm (Ψ' := Ψ) fun j z => (e.symm_apply_apply _).symm
  have hs : ∀ c : Set S, e.symm '' (e '' c) = c := e.toEquiv.symm_image_image
  rwa [hs, ← image_comp, show image e.symm ∘ image e = id from funext hs, image_id] at h'

variable [ChartedSpace ℂ S] [ChartedSpace ℂ S']

/-- **Orientation preserving diffeomorphisms carry frames.** -/
theorem IsFrame.map (h : IsFrame Z Ψ) {φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
    (hφ : IsOrientationPreservingOn φ univ) :
    IsFrame (φ.toHomeomorph '' Z) fun j => carriedWindow φ.toHomeomorph (Ψ j) where
  isClosed := φ.toHomeomorph.isClosed_image.2 h.isClosed
  isPathConnected := h.isPathConnected.image φ.toHomeomorph.continuous
  isWindow j := by
    have hj := h.isWindow j
    refine ⟨hj.target_eq, ?_, ?_, ?_⟩
    · exact hj.contMDiffOn.comp (φ.symm.contMDiff.of_le (by norm_cast)).contMDiffOn
        fun x hx => hx
    · exact (φ.contMDiff.of_le (by norm_cast)).comp_contMDiffOn hj.contMDiffOn_symm
    · intro x hx
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Ψ j).symm x :=
        ((hj.contMDiffOn_symm x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt
          one_ne_zero
      have h2 := mfderiv_comp x ((φ.contMDiff _).mdifferentiableAt (by simp)) h1
      show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ (Ψ j).symm) x : ℂ →L[ℝ] ℂ).det
      rw [h2]
      exact (mul_pos (hφ _ (mem_univ _)) (hj.isOrientationPreservingOn x hx)).trans_eq
        (LinearMap.det_comp _ _).symm
  corner_mem j := ⟨⟨_, (h.corner_mem j).1, rfl⟩, ⟨_, (h.corner_mem j).2, rfl⟩⟩

end FurtherProofs.ContactClass

end
