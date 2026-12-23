/-
Based stages with a strip.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.LineMaps
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.OpenStrip
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TrackedStage

/-!
# From full stages to based ones

A short segment from the collar misses a compact set on the side of the diagram.  So a strip of a
full stage whose regions lie in such a set is one of a based stage.

## Main results

* `FurtherProofs.BorderedSlides.IsTrackedStage.exists_based`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Sutured.Nice (LineMap)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- **Full stages are based**, with a segment that ends off a compact set on the side of the
diagram. -/
theorem IsFull.exists_isBased_notMem (h : IsFull γ w b₀ b) {K : Set (Capped C H)}
    (hK : IsClosed K) (hKo : K ⊆ outer C H) :
    ∃ ρ, IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ ∧ segPoint C H ρ ∉ K := by
  obtain ⟨ρ, hb, -⟩ := h.exists_isBased
  have hρ := hb.radius_mem
  have hhalf : segPoint C H (1 / 2) ∉ K := fun hk => collar_notMem_outer C H 1
    (segPoint_half (C := C) (H := H) ▸ hKo hk)
  have := left_nhdsWithin_Ioc_neBot hρ.1
  have hoff : ∀ᶠ t in 𝓝[Ioc (1 / 2) ρ] (1 / 2), segPoint C H t ∉ K :=
    nhdsWithin_mono _ Ioc_subset_Icc_self
      ((continuousOn_segPoint C H hρ.2 _ ⟨le_rfl, hρ.1.le⟩).preimage_mem_nhdsWithin
        (hK.isOpen_compl.mem_nhds hhalf))
  obtain ⟨t, htK, ht⟩ := (hoff.and self_mem_nhdsWithin).exists
  exact ⟨t, { hb with
      radius_mem := ⟨ht.1, ht.2.trans_lt hρ.2⟩
      disjoint_segment := fun j =>
        (hb.disjoint_segment j).mono_left (image_mono (Ioc_subset_Ioc_right ht.2)) },
    fun R hR => h.disc R fun l => hR l.succ, htK⟩

/-- **A strip of a full stage** whose regions lie in a compact set on the side of the diagram is one
of a based stage. -/
theorem IsTrackedStage.exists_based {K : Set (Capped C H)} (hK : IsCompact K) (hKo : K ⊆ outer C H)
    {i j : Fin H.genus} {L : LineMap} {p pI pJ : L.toMap.Dart → Prop} {u v : L.toMap.Dart}
    (hL : IsTrackedStage γ w b₀ (fun b => IsFull γ w b₀ b) K i j L p pI pJ)
    (hs : IsOpenStrip L.toMap p pI pJ u v) :
    ∃ ρ ∈ Ioo (1 / 2 : ℝ) 1, ∃ (L' : LineMap) (p' pI' pJ' : L'.toMap.Dart → Prop)
      (u' v' : L'.toMap.Dart), IsTrackedStage γ (stageBase C H ρ w) b₀
        (fun b => IsBased γ w b₀ b ρ ∧ IsPolygonal γ w b ρ) K i j L' p' pI' pJ' ∧
        IsOpenStrip L'.toMap p' pI' pJ' u' v' := by
  obtain ⟨φ, hφ, h, G, g, hp, hI, hJ⟩ := hL
  have hφK : φ '' K ⊆ outer C H := (hφ.mapsTo.mono_left hKo).image_subset
  obtain ⟨ρ, hb, hpoly, hρ⟩ := h.exists_isBased_notMem
    (hK.image hφ.contMDiff.continuous).isClosed hφK
  let G₁ : (stageSystem γ (fun j => φ ∘ b₀ j) (stageBase C H ρ w)).CurveFrame
      (cappedFrame C H).orientation :=
    ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
  let m : L.toMap.Dart → Prop := fun x => (lineMap G₁).toMap.marked (g.symm.toEquiv x)
  let L' : LineMap :=
    { toMap := { L.toMap with
        marked := m
        marked_sA := fun x => (congrArg (lineMap G₁).toMap.marked (g.symm.sA x)).symm.to_iff.trans
          ((lineMap G₁).toMap.marked_sA _)
        marked_sB := fun x => (congrArg (lineMap G₁).toMap.marked (g.symm.sB x)).symm.to_iff.trans
          ((lineMap G₁).toMap.marked_sB _) }
      fixedA := L.fixedA
      fixedB := L.fixedB }
  have hm : ∀ x, m (g.toEquiv x) ↔ (lineMap G₁).toMap.marked x := fun x =>
    iff_of_eq (congrArg (lineMap G₁).toMap.marked (g.toEquiv.symm_apply_apply x))
  refine ⟨ρ, hb.radius_mem, L', p, pI, pJ, u, v,
    ⟨φ, hφ, ⟨hb, hpoly⟩, G₁, { g with marked := hm }, hp, hI, hJ⟩, { hs with not_marked := ?_ }⟩
  rintro x hx ⟨l, hl⟩
  have hl := hp (g.symm.toEquiv x) ((g.toEquiv.apply_symm_apply x).symm ▸ hx) hl
  cases l using Fin.cases with
  | zero => exact hρ hl
  | succ l => exact (h.isCapBase.mem l).1 (.inl (hφK hl))

end FurtherProofs.BorderedSlides
