/-
Discs in a connected open part of the interior of a surface are moved to each other by isotopies.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.LowDimensionalTopology.Topology.DiscIsotopy
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.PlaneDisc

/-!
# Discs may be moved

A disc in the interior of an e-surface with some room about it continues to an open plane.  In a
connected open part of the interior any two such discs correspond by an isotopy which fixes every
point outside.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_plane_eqOn_disc`: discs continue to planes.
* `FurtherTheorems.MaximalMarkings.exists_disc_isotopy`: discs may be moved.
-/

open scoped Manifold ContDiff
open Metric Set Topology BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {U : Set S}

/-- **A disc with some room about it continues to an open plane.** -/
theorem exists_plane_eqOn_disc (X : ESurface I S) (hUb : Disjoint U (I.boundary S)) {W : Set ℂ}
    (hW : IsOpen W) (hWd : closedBall 0 1 ⊆ W) {ψ : ℂ → S} (hψ : ContinuousOn ψ W)
    (hi : InjOn ψ W) (hm : MapsTo ψ W U) :
    ∃ Ψ : ℂ → S, IsOpenEmbedding Ψ ∧ EqOn Ψ ψ (closedBall 0 1) ∧ range Ψ ⊆ U := by
  have := X.t2Space
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hW hWd
  rw [thickening_closedBall hδ zero_le_one] at hsub
  obtain ⟨σ, hσ, hσe, hσr⟩ := exists_isOpenEmbedding_ball (lt_add_of_pos_left 1 hδ)
  have hσW : ∀ z, σ z ∈ W := fun z => hsub (hσr (mem_range_self z))
  have hc : Continuous (ψ ∘ σ) := hψ.comp_continuous hσ.continuous hσW
  have hinj : Function.Injective (ψ ∘ σ) := fun z w h => hσ.injective (hi (hσW z) (hσW w) h)
  refine ⟨ψ ∘ σ, .of_continuous_injective_isOpenMap hc hinj fun O hO => ?_,
    fun z hz => congrArg ψ (hσe hz), range_subset_iff.2 fun z => hm (hσW z)⟩
  exact isOpen_image_of_injOn hO hc.continuousOn hinj.injOn fun z _ =>
    isPlanarAt_of_notMem_boundary X (disjoint_left.1 hUb (hm (hσW z)))

variable [FiniteDimensional ℝ E]

/-- **Discs may be moved** in a connected open part of the interior. -/
theorem exists_disc_isotopy (X : ESurface I S) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUb : Disjoint U (I.boundary S)) {f g : ℂ → S} (hf : IsOpenEmbedding f) (hfU : range f ⊆ U)
    (hg : IsOpenEmbedding g) (hgU : range g ⊆ U) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧ (∀ x ∉ U, (h : S ≃ₜ S) x = x) ∧
      (h : S ≃ₜ S) '' (f '' sphere 0 1) = g '' sphere 0 1 ∧ (h : S ≃ₜ S) (f 1) = g 1 := by
  have := X.t2Space
  obtain ⟨h, r, hh, hr, hfg⟩ := LowDimensionalTopology.exists_isMovedWithin_disc hU hUc
    (fun x hx => isPlanarAt_of_notMem_boundary X (disjoint_left.1 hUb hx)) hf hg hfU hgU
  have hiso : Homeomorph.IsotopicThrough (Homeomorph.fixing (I.boundary S)) h 1 := by
    obtain ⟨F, K, -, hKU, hF, h0, h1, hfix⟩ := hh
    have hmem : ∀ t, F t ∈ Homeomorph.fixing (I.boundary S) := fun t x hx =>
      hfix t x fun hxK => disjoint_left.1 hUb (hKU hxK) hx
    exact (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hF⟩, fun x => congrArg (fun k : S ≃ₜ S => k x) h0,
      fun x => congrArg (fun k : S ≃ₜ S => k x) h1, fun t => ⟨F t, hmem t, fun _ => rfl⟩⟩).symm
  refine ⟨⟨h, mem_homeoGroup_of_isotopic hiso⟩, hiso, fun x hx => hh.apply_eq hx, ?_, ?_⟩
  · have hrS : r '' sphere 0 1 = sphere 0 1 := by
      rcases hr with rfl | rfl
      · exact image_id _
      · exact Subset.antisymm (image_subset_iff.2 fun z hz => by simpa using hz) fun z hz =>
          ⟨starRingEnd ℂ z, by simpa using hz, Complex.conj_conj z⟩
    conv_rhs => rw [← hrS]
    rw [image_image, image_image]
    exact image_congr fun z hz => hfg z (mem_sphere_zero_iff_norm.1 hz).le
  · show h (f 1) = g 1
    rw [hfg 1 norm_one.le]
    rcases hr with rfl | rfl <;> simp

end FurtherTheorems.MaximalMarkings
