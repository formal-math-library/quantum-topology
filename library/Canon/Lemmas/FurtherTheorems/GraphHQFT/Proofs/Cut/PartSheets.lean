/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner

/-!
# The sheets of a part of a cut graph

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Part.cell`, `corner`: the triangles on the sheets of a part and
  their corners in the larger graph.
-/

open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The point under a point of a copy of the rectangle of a coupon, carried along. -/
theorem sheetMap_eq {Y Y' : Type*} {n n' : ℕ} (e : n = n') (hn : 0 < n) (hn' : 0 < n')
    {f : ℝ × ℝ × ℝ → Y} {f' : ℝ × ℝ × ℝ → Y'} {h : Fin n → ℝ × ℝ × ℝ → Y}
    {h' : Fin n' → ℝ × ℝ × ℝ → Y'} {b : Bool} (i : Y → Y') (hf : ∀ p ∈ box, f' p = i (f p))
    (hh : ∀ j, ∀ p ∈ halfBox b, h' (j.cast e) p = i (h j p)) {z : ℂ} (hz : z ∈ couponPage n) :
    sheetMap hn' f' h' b z = i (sheetMap hn f h b z) := by
  subst e
  by_cases H : ∃ j : Fin n, ‖z - (j : ℕ)‖ < 1 / 20 + stripWidth / 2
  · obtain ⟨j, hj⟩ := H
    rw [sheetMap_of_lt _ _ _ _ hj, sheetMap_of_lt _ _ _ _ hj]
    exact hh j _ (tubeBox_mem_halfBox b (hz.2.2 j) hj.le)
  · push Not at H
    rw [sheetMap_of_forall_le _ _ _ _ H, sheetMap_of_forall_le _ _ _ _ H]
    exact hf _ (pushBox_narrowed_mem hn b ⟨hz, H⟩)

namespace CutGraph.Part

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W} (F : Part Γ Δ)

theorem sideArc_eq (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) :
    Δ.sideArc (F.coupon c) b (j.cast (F.size_eq c)) = F.arc (Γ.sideArc c b j) b := by
  cases b
  · rfl
  · exact congrArg (fun a => Δ.perm.symm (F.slot a)) (Γ.perm.apply_symm_apply ⟨c, j⟩).symm

/-- A triangle on the sheets of a part, in the larger graph. -/
def cell (y : Γ.Cell) : Δ.Cell :=
  ⟨F.coupon y.1, y.2.1, y.2.2.1.cast (F.size_eq y.1), y.2.2.2⟩

/-- A corner of these triangles, in the larger graph. -/
def corner : Γ.Corner → Δ.Corner :=
  Sum.map (Prod.map F.coupon id) (Prod.map F.strand id)

end CutGraph.Part

end FurtherTheorems.GraphHQFT

end
