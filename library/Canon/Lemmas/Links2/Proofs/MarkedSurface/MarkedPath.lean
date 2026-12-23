/-
Marked paths of a surface are its ideal arcs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces
import Canon.Published2.MarkedSurface.IdealArc
import Mathlib.Topology.LocalAtTarget

/-!
# Marked paths

The proofs on ideal triangulations use paths between marked points that are injective and free of
marked points strictly between.  These are the ideal arcs: such a path is an embedding of the open
interval, since the closed interval is compact and its ends do not return to the rest of the arc.

## Main results

* `Published2.Links.MarkedSurface.isMarkedPath_iff`
-/

open Set Topology Canon.IdealTriangulation Published2.MarkedSurface

namespace Published2.Links.MarkedSurface

/-- A path in a Hausdorff space that meets a set only at its two ends is embedded between them as
soon as it is injective there. -/
theorem isEmbedding_of_injOn {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X}
    (c : C(unitInterval, X)) (h0 : c 0 ∈ M) (h1 : c 1 ∈ M)
    (hM : ∀ t ∈ Ioo (0 : unitInterval) 1, c t ∉ M) (hc : InjOn c (Ioo 0 1)) :
    IsEmbedding fun t : Ioo (0 : unitInterval) 1 => c t := by
  have e : c ⁻¹' Mᶜ = Ioo 0 1 := by
    ext t
    refine ⟨fun ht =>
      ⟨unitInterval.pos_iff_ne_zero.2 ?_, unitInterval.lt_one_iff_ne_one.2 ?_⟩, hM t⟩
    · rintro rfl
      exact ht h0
    · rintro rfl
      exact ht h1
  have h : IsEmbedding (Mᶜ.restrictPreimage c) :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap c.continuous.restrictPreimage
      (fun s t h => Subtype.ext (hc (e ▸ s.2) (e ▸ t.2) (congrArg Subtype.val h)))
      (IsClosedMap.restrictPreimage c.continuous.isClosedMap Mᶜ)).isEmbedding
  exact (IsEmbedding.subtypeVal.comp h).comp (Homeomorph.setCongr e.symm).isEmbedding

/-- **Marked paths are ideal arcs.** -/
theorem isMarkedPath_iff {S : Canon.MarkedSurface} {γ : ℝ → S.carrier} :
    IsMarkedPath γ ↔ ∃ h : ContinuousOn γ (Icc 0 1),
      IsIdealArc (S.marked : Set S.carrier) ⟨(Icc 0 1).domRestrict γ, h.domRestrict⟩ := by
  constructor
  · rintro ⟨h, h0, h1, hM, hi⟩
    exact ⟨h, h0, h1, fun t ht => hM t ht, isEmbedding_of_injOn _ h0 h1 (fun t ht => hM t ht)
      fun s hs t ht e => Subtype.ext (hi hs ht e)⟩
  · rintro ⟨h, h0, h1, hM, he⟩
    refine ⟨h, h0, h1, fun t ht => hM ⟨t, Ioo_subset_Icc_self ht⟩ ht, fun s hs t ht e => ?_⟩
    have := @he.injective ⟨⟨s, Ioo_subset_Icc_self hs⟩, hs⟩ ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht⟩ e
    exact congrArg (fun x => (x.1 : ℝ)) this

end Published2.Links.MarkedSurface
