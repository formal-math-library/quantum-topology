/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The sheets of a part of a ribbon graph

An embedding carries the sheets of a ribbon graph to those of another one that contains its image.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.sheet_mapFlank`
* `FurtherTheory.GraphHQFT.RibbonGraph.face_mapFlank`
-/

open Set Function RibbonGraphB
open FieldTheoryResults.CutOpen (edge_mem)
open FieldTheoryResults.SurgeryHQFT (box)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- The half-sectors of coupons with as many arcs are the same. -/
theorem _root_.FurtherTheory.GraphHQFT.Sectors.some_map_cast {n n' : Bool → ℕ}
    (h : ∀ top, n' top = n top) (l : Port n) (o : Bool) (p : ℝ × ℝ) :
    (Sectors.some (n := n') ⟨l.1, l.2.cast (h l.1).symm⟩).map (⟨l.1, l.2.cast (h l.1).symm⟩, o) p =
      (Sectors.some l).map (l, o) p := by
  obtain rfl : n' = n := funext h
  rfl

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph W} {u : V.W → W.W}
  {f : Fin Γ.arcs → Fin Γ'.arcs} {g : Fin Γ.coupons → Fin Γ'.coupons}

variable (f) in
/-- The image of a side of an arc. -/
def mapFlank : Γ.Flank → Γ'.Flank :=
  Prod.map (Prod.map f id) id

section

variable (hl : ∀ c top, Γ'.legs (g c) top = (Γ.legs c top).map (Prod.map f id))
  (ha : ∀ r, ∀ p ∈ box, Γ'.arc (f r) p = u (Γ.arc r p))
  (hc : ∀ c, ∀ p ∈ box, Γ'.coupon (g c) p = u (Γ.coupon c p))
  (hf : ∀ a : Fin Γ.arcs × Bool, (∃ l : Γ'.Leg, l.tip = Prod.map f id a) → ∃ l : Γ.Leg, l.tip = a)

include ha in
theorem armBlock_mapFlank (a : Γ.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    armBlock (mapFlank (Γ' := Γ') f a) p = u (armBlock a p) :=
  ha a.1.1 _ (arm_mem_box a hp)

include hc in
theorem seatBlock_mapLeg (l : Γ.Leg) (o : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    seatBlock (mapLeg hl l) o p = u (seatBlock l o p) := by
  have h := Sectors.some_map_cast (fun top => length_of_eq_map (hl l.1 top)) l.2 (o != l.2.1)
    (1 - p.1, p.2.1)
  refine (congrArg (fun q : ℝ × ℝ => Γ'.coupon (g l.1) (q.1, q.2, p.2.2)) h).trans ?_
  exact hc l.1 _ (seat_mem l.sectors (l.2, o != l.2.1) hp).2

include hl ha hc hf in
/-- The blocks of the image. -/
theorem block_mapFlank (a : Γ.Flank) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    block (mapFlank (Γ' := Γ') f a) p = u (block a p) := by
  by_cases h : ∃ l : Γ.Leg, l.tip = a.1
  · obtain ⟨l, hl'⟩ := h
    obtain ⟨a, o⟩ := a
    obtain rfl : l.tip = a := hl'
    have e : mapFlank (Γ' := Γ') f (l.tip, o) = ((mapLeg hl l).tip, o) :=
      Prod.ext (tip_mapLeg hl l).symm rfl
    rcases le_total p.1 (1 / 2) with h | h
    · have hb : ((2 * p.1, p.2) : ℝ × ℝ × ℝ) ∈ box :=
        ⟨⟨by linarith [hp.1.1], by linarith⟩, hp.2⟩
      rw [block_arm l o h, ← armBlock_mapFlank ha _ hb, e, block_arm _ o h]
    · have hb : ((2 * p.1 - 1, p.2) : ℝ × ℝ × ℝ) ∈ box :=
        ⟨⟨by linarith, by linarith [hp.1.2]⟩, hp.2⟩
      rw [block_seat l o hp h, e, block_seat _ o hp h, seatBlock_mapLeg hl hc l o hb]
  · rw [block_free h, block_free fun h' => h (hf a.1 h'), armBlock_mapFlank ha _ hp]

include hl ha hc hf in
/-- **The sheets of the image.** -/
theorem sheet_mapFlank (a : Γ.Flank) {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    sheet (mapFlank (Γ' := Γ') f a) p = u (sheet a p) :=
  block_mapFlank hl ha hc hf a ⟨hp.1, edge_mem hp.2⟩

include hl ha hc hf in
/-- **The triangles of the sheets of the image.** -/
theorem face_mapFlank {ρ : Γ.Flank → Bool} {ρ' : Γ'.Flank → Bool} (a : Γ.Flank)
    (h : ρ' (mapFlank f a) = ρ a) (near : Bool) (q : stdSimplex ℝ (Fin 3)) :
    (StripMap.refl Γ').face ρ' (mapFlank f a, near) q =
      u ((StripMap.refl Γ).face ρ (a, near) q) := by
  have hq : ∑ i, q i • corner (ρ a) near i ∈ stripBox :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
      fun i _ => corner_mem _ _ i
  refine Eq.trans ?_ (sheet_mapFlank hl ha hc hf a hq)
  exact congrArg (fun b => sheet (mapFlank (Γ' := Γ') f a) (∑ i, q i • corner b near i)) h

end

end FurtherTheory.GraphHQFT.RibbonGraph

end
