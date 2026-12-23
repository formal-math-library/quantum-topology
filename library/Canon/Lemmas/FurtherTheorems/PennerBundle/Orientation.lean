/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.PositiveCharts
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Orientation-preserving homeomorphisms and ideal triangulations

A homeomorphism of a punctured surface that preserves the orientation of an ideal triangulation
carries it to a triangulation with the same orientation.

## Main results

* `FurtherTheorems.PennerBundle.mem_positiveCharts_congr`: the positive charts of the image of a
  triangulation.
* `FurtherTheorems.PennerBundle.positiveCharts_congr`: the orientation of the image of a triangulation.
-/

open Topology Filter Set Surface FurtherTheory

namespace FurtherTheorems.PennerBundle

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- A chart that turns, near every point, the positive charts of `T` into positive charts of the
image of `T` under a homeomorphism is a positive chart of the image. -/
theorem mem_positiveCharts_congr {T : IdealTriangulation S F E}
    (hT : ∀ x, ∃ e ∈ positiveCharts T, x ∈ e.source) (m : S ≃ₜ S) {e' : OpenPartialHomeomorph S ℂ}
    (he' : ∀ e ∈ positiveCharts T, ∀ x ∈ e.source, m x ∈ e'.source →
      IsOrientationPreservingAt (e' ∘ m ∘ e.symm) (e x)) : e' ∈ positiveCharts (T.congr m) := by
  intro f σ hσ w h0 h1 h2 hw
  have hσ' : ∀ y : ℂ, 0 < y.re → 0 < y.im → y.re + y.im < 1 →
      σ y = m (T.faceMap f (complexTriangle y)) := fun y h0 h1 h2 => by
    have := hσ (complexTriangle y)
    rw [coe_complexTriangle h0 h1.le h2] at this
    simpa using this
  obtain ⟨e, he, hwe⟩ := hT (T.faceMap f (complexTriangle w))
  have hface := he f (fun y => T.faceMap f (complexTriangle y))
    (fun x => by rw [complexTriangle_coordinate]) w h0 h1 h2 hwe
  refine ((he' e he _ hwe (by rwa [← hσ' w h0 h1 h2])).comp hface).congr ?_
  have hc := (T.continuous_faceMap f).continuousAt.comp (continuousAt_complexTriangle h0 h1 h2)
  filter_upwards [isOpen_openTriangle.mem_nhds ⟨h0, h1, h2⟩,
    hc.preimage_mem_nhds (e.open_source.mem_nhds hwe)] with y ⟨h0, h1, h2⟩ hy
  exact (congrArg (fun s => e' (m s)) (e.left_inv hy)).trans (congrArg e' (hσ' y h0 h1 h2)).symm

/-- **The orientation of the image of a triangulation** under a homeomorphism that preserves the
orientation of the triangulation. -/
theorem positiveCharts_congr (hS : IsPuncturedSurface ι g n) (T : IdealTriangulation S F E)
    (m : S ≃ₜ S) (hm : ∀ e ∈ positiveCharts T, ∀ e' ∈ positiveCharts T, ∀ x ∈ e.source,
      m x ∈ e'.source → IsOrientationPreservingAt (e' ∘ m ∘ e.symm) (e x)) :
    positiveCharts (T.congr m) = positiveCharts T := by
  have hT := isOrientedAtlas_positiveCharts hS T
  have hsub : positiveCharts T ⊆ positiveCharts (T.congr m) := fun e' he' =>
    mem_positiveCharts_congr hT.1 m fun e he x hx hx' => hm e he e' he' x hx hx'
  refine Subset.antisymm (fun e' he' => ?_) hsub
  have hrefl : T.congr (Homeomorph.refl S) = T := rfl
  rw [← hrefl]
  exact mem_positiveCharts_congr hT.1 (Homeomorph.refl S) fun e he x hx hx' =>
    (isOrientedAtlas_positiveCharts hS (T.congr m)).2 e (hsub he) e' he' x ⟨hx, hx'⟩

end FurtherTheorems.PennerBundle
