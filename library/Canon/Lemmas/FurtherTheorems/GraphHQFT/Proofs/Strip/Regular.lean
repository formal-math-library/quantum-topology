/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Exterior
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.PairedPattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Pattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The sheets of a ribbon graph bound a regular region

The exterior of a ribbon graph in a closed manifold, with the triangles of the sheets, is a regular
region.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.isRegular_region`
-/

open Set RibbonGraphB Function FieldTheoryResults.DeltaSurface
open FurtherTheorems.GraphHQFT (IsPairedPattern)
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {X : Type v'} [TopologicalSpace X] {x : X}
  (ρ : Γ.Flank → Bool) (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) (g : C(↥Γ.supportᶜ, X))
  (η : ∀ q, Path (g q) x)

include hΓ in
/-- **The exterior of a ribbon graph in a closed manifold is a regular region**, with the triangles
of the sheets. -/
theorem isRegular_region (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅) :
    (Γ.region g η fun a : Γ.Flank × Bool => sheetFace a.1 (ρ a.1) a.2).IsRegular := by
  obtain ⟨mate, H⟩ := Γ.exists_isSheetPattern hΓ ρ
  have hr := iUnion_range_sheetFace hΓ ρ
  refine RibbonGraph.isRegular (P := Γ.region g η fun a : Γ.Flank × Bool =>
    sheetFace a.1 (ρ a.1) a.2) Γ rfl ?_ ?_ ?_ ?_
  · change _ = Γ.exterior ∩ (Γ.body ∪ (𝓡∂ (2 + 1)).boundary W.W)
    rw [hW, union_empty]
    exact hr
  · let P := Γ.region g η fun a : Γ.Flank × Bool => sheetFace a.1 (ρ a.1) a.2
    have H' : IsPairedPattern P.rimFace (fun a => a.1.2) mate Empty.elim id :=
      { mate_symm := H.mate_symm
        mate_ne := H.mate_ne
        mate_eq_none := fun a => iff_of_false (fun h => by
          obtain ⟨l, hl⟩ := exists_tip hW a.1.1.1
          exact ((H.mate_eq_none a).1 h).1 l hl) fun ⟨x, _⟩ => x.elim
        free_injective := fun x => x.elim
        swap_swap := fun x => x.elim
        swap_ne := fun x => x.elim
        tri_edge := fun a b h q => Subtype.ext (H.tri_edge a b h q)
        tri_free := fun x => x.elim
        direction := H.direction
        direction_free := fun x => x.elim
        glued := fun z z' h => (H.glued z z' (congrArg Subtype.val h)).mono fun _ _ => Or.inl
        surjective := fun p => by
          obtain ⟨i, q, h⟩ := mem_iUnion.1 p.2
          exact ⟨i, q, Subtype.ext h⟩ }
    let e : P.Index ≃ Fin _ := Fintype.equivFin (Γ.Flank × Bool)
    exact ⟨_, e.symm, H'.exists_isClosedPattern e.symm⟩
  · rintro _ (h | h)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Γ.mem_body_iff.2 (Or.inl ⟨c, mem_image_of_mem _ ⟨hq.1, hq.2.1, by
        rw [show q.2.2 = 0 from hq.2.2]; norm_num⟩⟩)
    · obtain ⟨r, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Γ.mem_body_iff.2 (Or.inr ⟨r, mem_image_of_mem _ ⟨by
        rw [show q.1 = 1 / 2 from hq.1]; norm_num, hq.2.1, by
        rw [show q.2.2 = 0 from hq.2.2]; norm_num⟩⟩)
  · rintro a i
    have h : sheetFace a.1 (ρ a.1) a.2 (stdSimplex.vertex i) = sheet a.1 (corner (ρ a.1) a.2 i) :=
      congrArg (sheet a.1) (vertex_sum_corner _ _ _)
    change sheetFace a.1 (ρ a.1) a.2 (stdSimplex.vertex i) ∉ Γ.support
    rw [h]
    exact sheet_corner_notMem _ _ _

end FurtherTheory.GraphHQFT.RibbonGraph

end
