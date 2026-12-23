/-
Ends of framed manifolds which are invariant under translations of the time.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductShift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Shift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations.Basic

/-!
# Ends with translations

On the ends of a framed manifold the translations of the time may be identifications of the frame.
This holds for torus ends and for product ends.  Then the structure functions of the frame are
bounded, since every point far out is the translate of a point in a compact piece of the ends.

## Main definition

* `FurtherProofs.PropertyP.HasTranslations e τ`: the translations.

## Main results

* `FurtherProofs.PropertyP.HasTranslations.exists_structureFunction_le`: the bound.
* `FurtherProofs.PropertyP.IsTorusTime.hasTranslations`,
  `FurtherProofs.PropertyP.IsProductEnd.hasTranslations`: the two kinds of ends.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {G : Type*} [Group G] [MulAction G M]

/-- **Torus ends have translations.** -/
theorem IsTorusTime.hasTranslations [FiniteDimensional ℝ E] [IsManifold I ∞ M] {κ : Type*}
    {Φ : κ → TorusEnd e G} (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) :
    HasTranslations e τ := fun s hs => by
  obtain ⟨σ, hσ, hσs, hσk⟩ := h.exists_translation he s
  refine ⟨σ, hσ, fun x hx => ⟨(hσs x).2 ⟨hx, by linarith⟩, ?_⟩, fun x hx => ?_⟩
  · obtain ⟨k, y, hy⟩ := h.exists_eq x hx
    have h1 := hσk k (τ x) y hx (by linarith)
    rw [hy] at h1
    rw [h1, h.height k _ y (by linarith)]
  · obtain ⟨k, y, hy⟩ := h.exists_eq x (hs.trans_lt hx)
    refine ⟨(Φ k).toFun (τ x - s, y), ?_, ?_⟩
    · rw [h.height k _ y (by linarith)]
      linarith
    · rw [hσk k _ y (by linarith) (by linarith), sub_add_cancel, hy]

end FurtherProofs.PropertyP
