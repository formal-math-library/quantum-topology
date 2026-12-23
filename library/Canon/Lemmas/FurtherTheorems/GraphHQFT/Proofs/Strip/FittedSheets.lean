/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FittedBody

/-!
# The sheets of a graph under a fitted isomorphism

A homeomorphism that carries the boxes of a ribbon graph to those of another carries the sheets to
the sheets.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.Fitting.move_sheetFace`
-/

open Set Function

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The half-sectors depend on the numbers of places only. -/
theorem Sectors.some_cast {n n' : Bool → ℕ} (h : n' = n) (l : Port n) (o : Bool) (x : ℝ × ℝ) :
    (Sectors.some (⟨l.1, l.2.cast (congrFun h l.1).symm⟩ : Port n')).map
      (⟨l.1, l.2.cast (congrFun h l.1).symm⟩, o) x = (Sectors.some l).map (l, o) x := by
  subst h
  rfl

end FurtherTheory.GraphHQFT

namespace FurtherTheorems.GraphHQFT.Thickening.Fitting

open FurtherTheory.GraphHQFT
open FurtherTheory.GraphHQFT.RibbonGraph (mapLeg tip_mapLeg armBlock seatBlock block sheet sheetFace
  arm_mem_box seat_mem block_arm block_seat block_free corner corner_mem)
open FieldTheoryResults.CutOpen (edge edge_mem)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {f : P.Iso Q} (F : Fitting f)

theorem move_armBlock (a : P.graph.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    F.move 1 (armBlock a p) = armBlock (Prod.map (Prod.map f.arc id) id a) p :=
  F.move_one (.inl a.1.1) _ (arm_mem_box a hp)

theorem move_seatBlock (l : P.graph.Leg) (o : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    F.move 1 (seatBlock l o p) = seatBlock (mapLeg f.legs_eq l) o p := by
  refine (F.move_one (.inr l.1) _ (seat_mem l.sectors (l.2, o != l.2.1) hp).2).trans ?_
  have h := Sectors.some_cast (funext fun top => RibbonGraph.length_of_eq_map (f.legs_eq l.1 top))
    l.2 (o != l.2.1) (1 - p.1, p.2.1)
  exact congrArg (fun q : ℝ × ℝ => Q.graph.coupon (f.coupon l.1) (q.1, q.2, p.2.2)) h.symm

/-- **Blocks go to blocks.** -/
theorem move_block (a : P.graph.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    F.move 1 (block a p) = block (Prod.map (Prod.map f.arc id) id a) p := by
  obtain ⟨h, o⟩ := a
  by_cases hl : ∃ l : P.graph.Leg, l.tip = h
  · obtain ⟨l, rfl⟩ := hl
    change _ = block (Prod.map f.arc id l.tip, o) p
    rw [← tip_mapLeg f.legs_eq l]
    rcases le_total p.1 (1 / 2) with hs | hs
    · have hm : (2 * p.1, p.2) ∈ box := ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
      rw [block_arm _ _ hs, block_arm _ _ hs, F.move_armBlock _ hm, tip_mapLeg]
      rfl
    · have hm : (2 * p.1 - 1, p.2) ∈ box := ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩
      rw [block_seat _ _ hp hs, block_seat _ _ hp hs, F.move_seatBlock _ _ hm]
  · rw [block_free (a := (h, o)) hl, F.move_armBlock _ hp, block_free]
    rintro ⟨⟨c, top, i⟩, hl'⟩
    obtain ⟨c, rfl⟩ := f.coupon.surjective c
    refine hl ⟨⟨c, top, i.cast (RibbonGraph.length_of_eq_map (f.legs_eq c top))⟩, ?_⟩
    exact f.arc.injective.prodMap injective_id
      ((tip_mapLeg f.legs_eq ⟨c, top, i.cast _⟩).symm.trans hl')

/-- **The triangles of the sheets go to those of the sheets.** -/
theorem move_sheetFace (a : P.graph.Flank) (rises near : Bool) (q : stdSimplex ℝ (Fin 3)) :
    F.move 1 (sheetFace a rises near q) =
      sheetFace (Prod.map (Prod.map f.arc id) id a) rises near q := by
  have hp : ∑ i, q i • corner rises near i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
      fun i _ => corner_mem rises near i
  exact F.move_block a (p := (_, edge _)) ⟨hp.1, edge_mem hp.2⟩

end FurtherTheorems.GraphHQFT.Thickening.Fitting

end
