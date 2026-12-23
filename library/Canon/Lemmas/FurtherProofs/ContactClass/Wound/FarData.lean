/-
Lemmas only: winding frames with far data beside the half bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FrameTransport

/-!
# Frames with far data

A winding frame has far data when its lower circles and its cores have them off the half bands about
the cores, with a far point on the radius of the longitude.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.HasFarData`.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.HasFarData.transport`: frames carried along.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d : ℕ} {F : WindingFrame S d}

variable (F) in
/-- There are far data of the lower circles and the cores off the half bands, with a far point above
the core on the radius of the longitude. -/
def HasFarData : Prop :=
  ∃ (Q K : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
    HS.IsFarData F.lower F.core Q K circ lo hi ch q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K

/-- **Far data of a frame carried along.** -/
theorem HasFarData.transport [RiemannSurface S] [RiemannSurface S'] (h : F.HasFarData)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) :
    (F.transport e he).HasFarData := by
  obtain ⟨Q, K, circ, lo, hi, ch, q, hfar, hQ, hK⟩ := h
  refine ⟨e '' Q, e '' K, _, _, _, _, _, F.core_transport e he ▸ hfar.map_diffeomorph e
    F.lower_isSmoothEmbedding F.isCurveFamily_lower
    (fun j => (F.isCurveFamily_core.continuous j)) he, mem_image_of_mem e hQ, ?_⟩
  rintro j p hp ⟨x, hx, hxp⟩
  exact hK j p hp (e.injective hxp ▸ hx)

end FloerAnalysis.Surgery.WindingFrame

end
