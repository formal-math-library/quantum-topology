/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.PartSheets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Weight

/-!
# The sheets of an embedded cut graph

A cut graph is embedded in a larger one.  Over the halves of its arcs the sheets of the larger graph
are its sheets, with their triangles and corners.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsOver.sheet_eq`, `cellFace_cell`, `corner_corner`:
  the sheets, the triangles and the corners.
-/

open Set Function
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior
open FurtherProofs.HQFTComparison (poleBox_mem)

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {V V' W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Γ' : CutGraph V'} {Δ : CutGraph W}

/-- The end of the slit of a strand over other halves. -/
theorem Halves.half_endBox (H : Δ.Halves) (a : Δ.Arc) (e b : Bool) :
    H.half a e (endBox b) = H.corner (.inr (Δ.strand a e, b)) := by
  refine Eq.trans ?_ (H.thick_eq (Δ.strand a e) ⟨_, endPlace_mem_arcOuter (Δ.strand a e) b⟩)
  show _ = H.thick (Δ.strand a e) (Δ.endPlace (Δ.strand a e) b)
  have hs := Δ.strand_fst a e
  by_cases ha : a ∈ Δ.cut
  · have he : (Δ.strand a e).1 = (a, e) := by rw [strand, dif_pos ha]
    have hl : Δ.slitLevel (Δ.strand a e) = RibbonGraphB.level e := by
      rw [slitLevel, if_pos (hs.symm ▸ ha), he]
    rw [H.thick_of_mem (hs.symm ▸ ha), he]
    refine congrArg (H.half a e) (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [CutGraph.endPlace, hl]
    cases e <;> norm_num [endBox, RibbonGraphB.level]
  · have hp : Δ.endPlace (Δ.strand a e) b = endBox b :=
      Prod.ext rfl (Prod.ext (if_neg (hs.symm ▸ ha)) rfl)
    rw [hp, H.thick_of_notMem (hs.symm ▸ ha) (endBox_mem_halfBox e b), hs]

namespace Part

variable (F : Part Γ Δ)

/-- Two parts with all coupons have all triangles. -/
theorem bijective_cell {F' : Part Γ' Δ} (h : Bijective (Sum.elim F.coupon F'.coupon)) :
    Bijective (Sum.elim F.cell F'.cell) := by
  have inj : ∀ {V : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {F : Part Γ Δ} (_ : Injective F.coupon),
      Injective F.cell := by
    rintro V Γ F hF ⟨c, b, j, m⟩ ⟨c', b', j', m'⟩ e
    obtain rfl : c = c' := hF (congrArg Sigma.fst e)
    simpa [cell] using e
  refine ⟨(inj (h.1.comp Sum.inl_injective)).sumElim (inj (h.1.comp Sum.inr_injective))
    fun a b hab => Sum.inl_ne_inr (h.1 (a₁ := .inl a.1) (a₂ := .inr b.1) (congrArg Sigma.fst hab)),
    ?_⟩
  rintro ⟨c, b, j, m⟩
  obtain ⟨c | c, rfl⟩ := h.2 c
  · exact ⟨.inl ⟨c, b, j.cast (F.size_eq c).symm, m⟩, rfl⟩
  · exact ⟨.inr ⟨c, b, j.cast (F'.size_eq c).symm, m⟩, rfl⟩

end Part

namespace Embedding.IsOver

variable {F : Embedding Γ Δ} {H : Δ.Halves} (h : F.IsOver H)

include h

/-- **The sheets of an embedded graph** are sheets of the larger one. -/
theorem sheet_eq (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    {z' : couponPage (Δ.size (F.coupon c))} (hz : (z' : ℂ) = z) :
    H.sheet (F.coupon c) b z' = F.map (Γ.sheet c b z) := by
  show sheetMap _ (Δ.coupon (F.coupon c)) (fun j => H.half (Δ.sideArc (F.coupon c) b j) b) b z' =
    F.map (sheetMap _ (Γ.coupon c) (fun j => Γ.half (Γ.sideArc c b j) b) b z)
  rw [hz]
  refine sheetMap_eq (F.size_eq c) _ _ F.map (fun p hp => (F.map_coupon c p hp).symm)
    (fun j p _ => ?_) z.2
  rw [F.sideArc_eq]
  exact h _ _ p

theorem cellFace_cell (x : Γ.Cell) (q : stdSimplex ℝ (Fin 3)) :
    H.cellFace (F.cell x) q = F.map (Γ.cellFace x q) :=
  h.sheet_eq _ _ (ColouredCutGraph.coe_stdFace_cast (F.size_eq x.1) _ _ _ _ q)

theorem corner_corner (v : Γ.Corner) : H.corner (F.corner v) = F.map (Γ.corner v) := by
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · exact (F.map_coupon c _ (poleBox_mem b)).symm
  · rw [Γ.corner_inr, ← h]
    exact (H.half_endBox _ _ b).symm

end Embedding.IsOver

end CutGraph

end FurtherTheorems.GraphHQFT

end
