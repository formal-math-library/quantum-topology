/-
The moved loop keeps off the state.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveInjective
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape

/-!
# The moved loop keeps off the state

The state lies in the sheet of height zero: the coupons below `3 / 4` over the middle of their
vertices, the ribbons on the middle lines of the legs and the edges. The lanes of a moved loop
come to the height zero only at the end of the move or in the middle of a roll, and there they
stand beside the coupon and the middle lines.

## Main results

* `LatticeConjectures.Skein.ThickGraph.movedLoop_notMem_stateShape`: at every stage the loop
  avoids the points of the state.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u v w

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}
  [Fintype V] [Fintype E] {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {hΓ : Γ.IsTrivalent} {up : E → Bool} {col : E → C} {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v}

/-- A point of the state in a vertex chart is over a middle line of a leg or on the coupon. -/
theorem cases_of_vertexMap_mem_stateShape {v : V} {p : ℝ × ℝ × ℝ} (hp : p ∈ vertexDom)
    (h : G.vertexMap v p ∈ shapePoints (G.stateShape hΓ up col φ)) :
    p.2.2 = 0 ∧ ((∃ d, Γ.vert d = v ∧ p.1 = legPosition Γ G.base d) ∨
      (|p.1| ≤ 29 / 25 ∧ p.2.1 ≤ 3 / 4)) := by
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨r, s, -, hs⟩ := h
    obtain ⟨h0, h1⟩ := edgeParam_mem s
    set e := (Fintype.equivFin E).symm r with he
    rcases G.corePoint_cases e (edgeParam s) with ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;>
      replace hs := hc.symm.trans hs
    · obtain ⟨hv, rfl⟩ := G.vertexMap_inj (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) hp hs
      exact ⟨rfl, Or.inl ⟨_, hv, rfl⟩⟩
    · have hq := midLine_mem_bandDom ht
      rcases G.overlap e _ hq v p hp hs with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
      · rw [G.bandMap_start e _ hq hlt] at hs
        have hmem := G.legLine_mem_vertexDom (d := G.tail e) (y := 1 + 4 * edgeParam s)
          ⟨by linarith, by linarith [ht.1]⟩
        obtain ⟨-, rfl⟩ := G.vertexMap_inj (by simpa using hmem) hp hs
        exact ⟨rfl, Or.inl ⟨_, rfl, by simp⟩⟩
      · rw [G.bandMap_end e _ hq hlt] at hs
        have hmem := G.legLine_mem_vertexDom (d := Γ.flip (G.tail e))
          (y := 1 + 4 * (1 - edgeParam s)) ⟨by linarith, by linarith [ht.2]⟩
        obtain ⟨-, rfl⟩ := G.vertexMap_inj (by simpa using hmem) hp hs
        exact ⟨rfl, Or.inl ⟨_, rfl, by simp⟩⟩
    · obtain ⟨hv, rfl⟩ := G.vertexMap_inj (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) hp hs
      exact ⟨rfl, Or.inl ⟨_, hv, rfl⟩⟩
  · obtain ⟨c, q, hq, hs⟩ := h
    obtain ⟨-, rfl⟩ := G.vertexMap_inj (couponSquare_mem q) hp hs
    refine ⟨rfl, Or.inr ⟨?_, (couponSquare_height hq).1⟩⟩
    have hlo := strictMonoOn_bend.monotoneOn (a := -1) ⟨le_rfl, by norm_num⟩ (b := 2 * q.1 - 1)
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ (by linarith [hq.1.1])
    have hhi := strictMonoOn_bend.monotoneOn (a := 2 * q.1 - 1)
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ (b := 1) ⟨by norm_num, le_rfl⟩
      (by linarith [hq.1.2])
    norm_num [bend] at hlo hhi
    rw [abs_le]
    constructor <;> simp only [couponSquare, bend] at hlo hhi ⊢ <;> linarith

/-- A point of the state in an edge chart is on the middle line of the edge. -/
theorem eq_zero_of_bandMap_mem_stateShape {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom)
    (h : G.bandMap e q ∈ shapePoints (G.stateShape hΓ up col φ)) : q.2.1 = 0 ∧ q.2.2 = 0 := by
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨r, s, hs1, hs⟩ := h
    obtain ⟨h0, h1⟩ := edgeParam_mem s
    obtain ⟨ha, hb⟩ := edgeParam_zero_one
    have hlo := strictMonoOn_edgeParam.monotoneOn (left_mem_Icc.2 zero_le_one) hs1 hs1.1
    have hhi := strictMonoOn_edgeParam.monotoneOn hs1 (right_mem_Icc.2 zero_le_one) hs1.2
    rcases G.corePoint_cases ((Fintype.equivFin E).symm r) (edgeParam s) with
      ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ <;> replace hs := hc.symm.trans hs
    · exact absurd hs.symm (G.bandMap_ne_vertexMap e hq _
        (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) (by simp only; linarith))
    · obtain ⟨-, rfl⟩ := G.bandMap_inj (midLine_mem_bandDom ht) hq hs
      exact ⟨rfl, rfl⟩
    · exact absurd hs.symm (G.bandMap_ne_vertexMap e hq _
        (G.legLine_mem_vertexDom ⟨by linarith, by linarith⟩) (by simp only; linarith))
  · obtain ⟨c, p, hp, hs⟩ := h
    exact absurd hs.symm (G.bandMap_ne_vertexMap e hq _ (couponSquare_mem p)
      (by linarith [(couponSquare_height hp).1]))

/-- A chord at a stage avoids the state. -/
theorem chordMove_notMem_stateShape {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    G.vertexMap (Γ.vert x.1) (G.chordMove L s x w) ∉ shapePoints (G.stateShape hΓ up col φ) := by
  intro h
  obtain ⟨hz, hcases⟩ := cases_of_vertexMap_mem_stateShape (chordMove_mem hs x w) h
  obtain ⟨hZ, hlane⟩ := chordCoord_facts (G := G) x w
  obtain ⟨hYlow, hYhigh⟩ := chordMove_snd (G := G) x w hs
  have hX := (chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)).1
  set Y := (G.chordCoord L x (w, 1 / 2, 0)).2.1 with hY
  have hf := flattening_mem Y
  have h1 : s * flattening Y = 1 := by
    simp only [chordMove, hZ, ← hY] at hz
    rcases sheetSign_cases x with e | e <;> rw [e] at hz <;> linarith
  obtain ⟨rfl, hf1⟩ : s = 1 ∧ flattening Y = 1 :=
    ⟨by nlinarith [hs.1, hs.2, hf.1, hf.2], by nlinarith [hs.1, hs.2, hf.1, hf.2]⟩
  have hfst : (G.chordMove L 1 x w).1 = G.chordSlot L x w (G.chordCoord L x (w, 1 / 2, 0)).1 Y := by
    simp only [chordMove, ← hY]; ring
  by_cases hc : Y ≤ 27 / 32
  · rw [hfst, chordSlot, crossShare_of_le hc, zero_mul, add_zero] at hcases
    have hb : bodySlot x.2.2.1 (G.chordCoord L x (w, 1 / 2, 0)).1 < -(41 / 32) := by
      have := bodySlot_mem x.2.2.1 hX
      cases hx : x.2.2.1 <;> simp [hx] at this <;> linarith [this.2]
    rcases hcases with ⟨d, -, hd⟩ | ⟨hd, -⟩
    · linarith [(legPosition_mem (Γ := Γ) G.base d).1]
    · linarith [(abs_le.1 hd).1]
  · have hc' : 29 / 32 ≤ Y := by
      by_contra hm
      rw [flattening_of_mem ⟨(not_le.1 hc).le, (not_le.1 hm).le⟩] at hf1
      norm_num at hf1
    obtain ⟨q, -, hqv, -, hqX, hslot, -⟩ := hlane (by linarith)
    rw [hfst, hqX, hslot, crossShare_of_ge hc', one_mul, add_sub_cancel] at hcases
    rcases hcases with ⟨d, hv, hd⟩ | ⟨-, hd⟩
    · exact slotEnd_ne_legPosition q (hv.trans hqv.symm) hd
    · rcases le_or_gt Y (31 / 32) with h' | h'
      · linarith [hYlow h']
      · linarith [hYhigh h']

/-- A roll at a stage avoids the state. -/
theorem rollMove_notMem_stateShape {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) {w : ℝ} (hw : w ∈ window) :
    G.vertexMap (Γ.vert y.1) (G.rollMove L s y w) ∉ shapePoints (G.stateShape hΓ up col φ) := by
  intro h
  obtain ⟨-, hcases⟩ := cases_of_vertexMap_mem_stateShape (rollMove_mem hs y hy w) h
  have hZ : |(G.cornerCoord L y (w, 1 / 2, 0)).2.2| ≤ 1 / 2 := by
    have hb := abs_le.1 (abs_cos_le_one (turning (rollTime w)))
    have hρ := height_pos (r := 1 / 2) (by norm_num)
    have he := squash_height (r := 1 / 2) (by norm_num)
    have a := strictMono_squash.monotone (show (roll (height (1 / 2)) (rollTime w)).2 ≤
      height (1 / 2) by simp only [roll]; nlinarith)
    have b := strictMono_squash.monotone (show -height (1 / 2) ≤
      (roll (height (1 / 2)) (rollTime w)).2 by simp only [roll]; nlinarith)
    rw [squash_neg, he] at b
    rw [he] at a
    simp only [cornerCoord]
    rcases sheetSign_cases y with e | e <;> rw [e, abs_le] <;> constructor <;> linarith
  rcases hcases with ⟨d, hv, hd⟩ | ⟨-, hd⟩
  · have := quarter_lt_abs_cornerBlend (G := G) hy hs hZ (d := d) hv
    simp only [rollMove, show (G.cornerCoord L y (w, 1 / 2, 0)).1 = G.pointAcross y by
      simp [cornerCoord, placeAt]] at hd
    rw [hd, sub_self, abs_zero] at this
    linarith
  · linarith [(rollMove_snd (G := G) y hw hs).2]

/-- A piece along an edge at a stage avoids the state. -/
theorem bandMove_notMem_stateShape {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false) {w : ℝ} (hw : w ∈ window) :
    G.bandMap (Γ.edge y.1) (G.bandMove L s y w) ∉ shapePoints (G.stateShape hΓ up col φ) := by
  intro h
  obtain ⟨hu, hz⟩ := eq_zero_of_bandMap_mem_stateShape (bandMove_mem hs hy hw) h
  simp only [bandMove, edgeCoord] at hu hz
  obtain rfl : s = 1 := by
    rcases sheetSign_cases y with e | e <;> rw [e] at hz <;> linarith
  have hslot := (legSlot_mem (G := G) hy).1
  rw [one_mul, add_sub_cancel, mul_eq_zero] at hu
  rcases hu with hu | hu
  · simp only [bandFactor] at hu
    split_ifs at hu <;> norm_num at hu
  · rw [hu, abs_zero] at hslot
    linarith

/-- **At every stage the moved loop avoids the points of the state.** -/
theorem movedLoop_notMem_stateShape (p : P) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    G.movedLoop L p s θ ∉ shapePoints (G.stateShape hΓ up col φ) := by
  have hm := loopOffset_mem θ
  simp only [movedLoop]
  split_ifs with h₁ h₂
  · exact chordMove_notMem_stateShape hs _ _
  · exact rollMove_notMem_stateShape hs h₂ ⟨by linarith [not_lt.1 h₁], by linarith [hm.2]⟩
  · exact bandMove_notMem_stateShape hs (by simpa using h₂)
      ⟨by linarith [not_lt.1 h₁], by linarith [hm.2]⟩

end LatticeConjectures.Skein.ThickGraph
