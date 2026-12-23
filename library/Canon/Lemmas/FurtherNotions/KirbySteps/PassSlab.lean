/-
Framed tangles in which one strand passes the legs on a foot.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.CupSlab
import Canon.Lemmas.FurtherNotions.KirbySteps.PassImage
import Canon.Lemmas.Tangle.Ribbon.MoverClass

/-!
# A strand passes vertical lines

In a framed tangle of vertical lines one more strand runs from the left of some lines to their right
or the other way round, in front of them or behind them, at the distance from them at which it
passes under a foot.

## Main definitions

* `FurtherNotions.KirbySteps.passPlace`: the abscissa of the strand.

## Main results

* `FurtherNotions.KirbySteps.exists_strandSlab`: the strand runs from left to right.
* `FurtherNotions.KirbySteps.exists_blockSlab`: the strand runs from right to left.
-/

open Set Filter TangleB CategoryTheory Autonomous Autonomous.WordCat
open FurtherNotions.RelativeHandlebody
open TangleB.RibbonCat (ofWord strandPass isPath_strandPass blockPass isPath_blockPass)
open FarFloer.HaydenSundberg (contDiff_hump hump_nonneg hump_le_one)
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySteps

/-- The abscissa of a strand that runs from `p` to `e` between the heights `0` and `H`. -/
def passPlace (p e H z : ℝ) : ℝ :=
  p + (e - p) * Real.smoothTransition (3 * z / H - 1)

variable {W H p e x₀ σ : ℝ}

/-- The strand stays between its two end places. -/
theorem passPlace_mem (z : ℝ) : passPlace p e H z ∈ uIcc p e := by
  have h0 := Real.smoothTransition.nonneg (3 * z / H - 1)
  have h1 := Real.smoothTransition.le_one (3 * z / H - 1)
  obtain h | h := le_total p e
  · rw [uIcc_of_le h, passPlace]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h, passPlace]
    constructor <;> nlinarith

/-- In the lower third of the slab the strand is vertical, at its first place. -/
theorem passPlace_of_le (hH : 0 < H) {z : ℝ} (hz : z ≤ H / 3) : passPlace p e H z = p := by
  rw [passPlace, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
  rw [sub_nonpos, div_le_one hH]
  linarith

/-- In the upper third of the slab the strand is vertical, at its last place. -/
theorem passPlace_of_ge (hH : 0 < H) {z : ℝ} (hz : 2 * H / 3 ≤ z) : passPlace p e H z = e := by
  rw [passPlace, Real.smoothTransition.one_of_one_le, mul_one, add_sub_cancel]
  rw [le_sub_iff_add_le, le_div_iff₀ hH]
  linarith

/-- Vertical lines and a strand that passes them at the distance `1 / 2`. -/
theorem isMover_passPlace (hW : 0 < W) (hH : 0 < H) {c : List (ℝ × Bool)}
    (hc : c.Pairwise fun a b => a.1 < b.1) (hcm : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W) (hp : 0 < p ∧ p < W)
    (he : 0 < e ∧ e < W) (hp0 : 7 / 16 ≤ |p - x₀|) (he0 : 7 / 16 ≤ |e - x₀|)
    (hnear : ∀ a ∈ c, a.1 ∈ uIcc p e → |a.1 - x₀| ≤ 5 / 16) (hσ : |σ| = 1) :
    IsMover W H c fun z => (passPlace p e H z, σ * passDepth x₀ (passPlace p e H z)) := by
  have hx : ContDiff ℝ ∞ (passPlace p e H) := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const _).sub
      contDiff_const)))
  refine ⟨hW, hH, hc, hcm, hx.prodMk (contDiff_const.mul ((contDiff_hump.comp
    ((hx.sub contDiff_const).pow 2)).div_const _)), fun z _ => ?_, ?_, ?_, fun z _ a ha h => ?_⟩
  · have h := passPlace_mem (p := p) (e := e) (H := H) z
    have h1 : |σ * passDepth x₀ (passPlace p e H z)| < 1 := by
      have h0 := hump_nonneg (25 / 256) (49 / 256) ((passPlace p e H z - x₀) ^ 2)
      have h2 := hump_le_one (25 / 256) (49 / 256) ((passPlace p e H z - x₀) ^ 2)
      rw [abs_mul, hσ, one_mul, passDepth, abs_of_nonneg (by linarith)]
      linarith
    exact ⟨(lt_min hp.1 he.1).trans_le h.1, h.2.trans_lt (max_lt hp.2 he.2), abs_lt.1 h1⟩
  · simp only [passPlace_of_le hH (show (0 : ℝ) ≤ H / 3 by positivity), passDepth_of_ge x₀ hp0,
      mul_zero]
  · simp only [passPlace_of_ge hH (show 2 * H / 3 ≤ H by linarith), passDepth_of_ge x₀ he0,
      mul_zero]
  · have h1 := passPlace_mem (p := p) (e := e) (H := H) z
    simp only at h ⊢
    rw [h] at h1 ⊢
    rw [passDepth_of_le x₀ (hnear a ha h1)]
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    exact mul_ne_zero hσ0 (by norm_num)

/-- A framed tangle of vertical lines and one more strand, a graph over the height which is vertical
near its ends. -/
theorem exists_slab {c : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ} (h : IsMover W H c q)
    (hq0 : ∀ z ≤ H / 3, q z = q 0) (hq1 : ∀ z, 2 * H / 3 ≤ z → q z = q H)
    (h0 : ∀ a ∈ c, (q 0).1 ≠ a.1) (h1 : ∀ a ∈ c, (q H).1 ≠ a.1) (s : Bool) :
    ∃ X : FramedTangleB (c.length + 1) 0, X.IsBlackboard ∧ X.width = W ∧ X.height = H ∧
      X.toTangleB.HasVerticalEnds ∧
      X.botWord = (c.filter fun a => decide (a.1 < (q 0).1)).map Prod.snd ++
        s :: (c.filter fun a => decide ((q 0).1 < a.1)).map Prod.snd ∧
      X.topWord = (c.filter fun a => decide (a.1 < (q H).1)).map Prod.snd ++
        s :: (c.filter fun a => decide ((q H).1 < a.1)).map Prod.snd ∧
      (∀ P : ℝ × ℝ × ℝ, P ∈ X.carrier ↔ P.2.2 ∈ Icc (0 : ℝ) H ∧
        ((∃ a ∈ c, P.1 = a.1 ∧ P.2.1 = 0) ∨ (P.1 = (q P.2.2).1 ∧ P.2.1 = (q P.2.2).2))) ∧
      X.framing = lineFrames H c ∪
        {r | ∃ z ∈ Icc (0 : ℝ) H, r = (((q z).1, (q z).2, z), (0, -1, 0))} := by
  have hH := h.height_pos
  refine ⟨FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) (moverDirs c s),
    FramedTangleB.graphBraid_isBlackboard _ _, rfl, rfl,
    h.isGraphBraid.hasVerticalEnds_tangle _ (ε := H / 3) (by positivity) (fun i z hz => ?_)
      fun i z hz => ?_, h.botWord_tangle s h0, h.topWord_tangle s h1,
    fun P => h.mem_carrier_tangle _, ?_⟩
  · induction i using Fin.cases with
    | zero => exact hq0 z hz.le
    | succ j => rfl
  · induction i using Fin.cases with
    | zero => exact hq1 z (by linarith)
    | succ j => rfl
  · ext r
    rw [FramedTangleB.framing_graphBraid, mem_iUnion]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inr ⟨z, hz, by simp⟩
      | succ j => exact Or.inl ⟨_, List.get_mem c j, z, hz, by simp⟩
    · rintro (⟨a, ha, z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
        exact ⟨j.succ, z, hz, by simp⟩
      · exact ⟨0, z, hz, by simp⟩

/-- The side on which a strand passes the legs: `-1` in front of them and `1` behind them. -/
def passSide (front : Bool) : ℝ :=
  if front then -1 else 1

variable {L B R : List (ℝ × Bool)}

/-- **A strand passes vertical lines from left to right.** -/
theorem exists_strandSlab (hW : 0 < W) (hH : 0 < H)
    (hc : (L ++ B ++ R).Pairwise fun a b => a.1 < b.1) (hcm : ∀ a ∈ L ++ B ++ R, 0 < a.1 ∧ a.1 < W)
    (hp : 0 < p) (hpe : p < e) (he : e < W) (hp0 : 7 / 16 ≤ |p - x₀|) (he0 : 7 / 16 ≤ |e - x₀|)
    (hL : ∀ a ∈ L, a.1 < p) (hB : ∀ a ∈ B, (p < a.1 ∧ a.1 < e) ∧ |a.1 - x₀| ≤ 5 / 16)
    (hR : ∀ a ∈ R, e < a.1) (front s : Bool) {l b r : List Bool} (hl : L.map Prod.snd = l)
    (hb : B.map Prod.snd = b) (hr : R.map Prod.snd = r) :
    ∃ X : FramedTangleB ((L ++ B ++ R).length + 1) 0, X.width = W ∧ X.height = H ∧
      X.toTangleB.HasVerticalEnds ∧ X.HasBlackboardEnds ∧
      FT.IsMember (v := FT.of _) (w := FT.of _) (FT.classFunctor.map (ofWord
        (strandPass front s l b r) (isPath_strandPass front s l b r))) X ∧
      (∀ y, (y, 0, 0) ∈ X.carrier ↔ (∃ a ∈ L ++ B ++ R, a.1 = y) ∨ y = p) ∧
      (∀ y, (y, 0, H) ∈ X.carrier ↔ (∃ a ∈ L ++ B ++ R, a.1 = y) ∨ y = e) ∧
      X.framing = lineFrames H (L ++ B ++ R) ∪
        passFrames x₀ (passPlace p e H) 0 H (passSide front) := by
  subst hl hb hr
  have hnear : ∀ a ∈ L ++ B ++ R, a.1 ∈ uIcc p e → a ∈ B := by
    intro a ha h
    rw [uIcc_of_le hpe.le] at h
    simp only [List.mem_append] at ha
    obtain (ha | ha) | ha := ha
    exacts [absurd h.1 (hL a ha).not_ge, ha, absurd h.2 (hR a ha).not_ge]
  have hσ : |passSide front| = 1 := by cases front <;> simp [passSide]
  have h := isMover_passPlace hW hH hc hcm ⟨hp, hpe.trans he⟩ ⟨hp.trans hpe, he⟩ hp0 he0
    (fun a ha h => (hB a (hnear a ha h)).2) hσ
  have e0 : passPlace p e H 0 = p := passPlace_of_le hH (by positivity)
  have e1 : passPlace p e H H = e := passPlace_of_ge hH (by linarith)
  obtain ⟨X, hX, rfl, rfl, hXv, hXb, hXt, hXc, hXf⟩ := exists_slab h
    (fun z hz => by simp only [passPlace_of_le hH hz, e0])
    (fun z hz => by simp only [passPlace_of_ge hH hz, e1])
    (fun a ha h' => by
      simp only [e0] at h'
      exact absurd (hB a (hnear a ha (h' ▸ left_mem_uIcc))).1.1 (by rw [h']; exact lt_irrefl _))
    (fun a ha h' => by
      simp only [e1] at h'
      exact absurd (hB a (hnear a ha (h' ▸ right_mem_uIcc))).1.2 (by rw [h']; exact lt_irrefl _)) s
  have hp1 := h.bot
  have he1 := h.top
  simp only [e0] at hXb hp1
  simp only [e1] at hXt he1
  refine ⟨X, rfl, rfl, hXv, hX.hasBlackboardEnds, ?_, fun y => ?_, fun y => ?_, hXf⟩
  · have key := FramedHom.stacking.isClassOf_strandPass hX h front s hXc (fun z hz a ha h' => ?_)
      (by simpa only [e0] using hL) (by simpa only [e0, e1] using fun a ha => (hB a ha).1)
      (by simpa only [e1] using hR) (by simpa only [e0, e1] using hpe) ?_ ?_
    · rw [← FramedHom.stacking.real_ofWord] at key
      exact key
    · simp only at h' ⊢
      rw [h', passDepth_of_le x₀ (hB a (hnear a ha (h' ▸ passPlace_mem z))).2]
      cases front <;> simp [passSide]
    · have := filter_lt_append (M := B ++ R) hL fun a ha => (List.mem_append.1 ha).elim
        (fun ha => (hB a ha).1.1) fun ha => hpe.trans (hR a ha)
      rw [hXb, List.append_assoc, this.1, this.2, List.map_append]
    · have := filter_lt_append (L := L ++ B) (fun a ha => (List.mem_append.1 ha).elim
        (fun ha => (hL a ha).trans hpe) fun ha => (hB a ha).1.2) hR
      rw [hXt, this.1, this.2, List.map_append, List.append_assoc]
  · rw [hXc]
    simp only [e0, hp1, and_true, left_mem_Icc, hH.le, true_and, eq_comm]
  · rw [hXc]
    simp only [e1, he1, and_true, right_mem_Icc, hH.le, true_and, eq_comm]

/-- **A strand passes vertical lines from right to left.** -/
theorem exists_blockSlab (hW : 0 < W) (hH : 0 < H)
    (hc : (L ++ B ++ R).Pairwise fun a b => a.1 < b.1) (hcm : ∀ a ∈ L ++ B ++ R, 0 < a.1 ∧ a.1 < W)
    (he : 0 < e) (hpe : e < p) (hp : p < W) (hp0 : 7 / 16 ≤ |p - x₀|) (he0 : 7 / 16 ≤ |e - x₀|)
    (hL : ∀ a ∈ L, a.1 < e) (hB : ∀ a ∈ B, (e < a.1 ∧ a.1 < p) ∧ |a.1 - x₀| ≤ 5 / 16)
    (hR : ∀ a ∈ R, p < a.1) (front s : Bool) {l b r : List Bool} (hl : L.map Prod.snd = l)
    (hb : B.map Prod.snd = b) (hr : R.map Prod.snd = r) :
    ∃ X : FramedTangleB ((L ++ B ++ R).length + 1) 0, X.width = W ∧ X.height = H ∧
      X.toTangleB.HasVerticalEnds ∧ X.HasBlackboardEnds ∧
      FT.IsMember (v := FT.of _) (w := FT.of _) (FT.classFunctor.map (ofWord
        (blockPass (!front) s l b r) (isPath_blockPass (!front) s l b r))) X ∧
      (∀ y, (y, 0, 0) ∈ X.carrier ↔ (∃ a ∈ L ++ B ++ R, a.1 = y) ∨ y = p) ∧
      (∀ y, (y, 0, H) ∈ X.carrier ↔ (∃ a ∈ L ++ B ++ R, a.1 = y) ∨ y = e) ∧
      X.framing = lineFrames H (L ++ B ++ R) ∪
        passFrames x₀ (passPlace p e H) 0 H (passSide front) := by
  subst hl hb hr
  have hnear : ∀ a ∈ L ++ B ++ R, a.1 ∈ uIcc p e → a ∈ B := by
    intro a ha h
    rw [uIcc_of_ge hpe.le] at h
    simp only [List.mem_append] at ha
    obtain (ha | ha) | ha := ha
    exacts [absurd h.1 (hL a ha).not_ge, ha, absurd h.2 (hR a ha).not_ge]
  have hσ : |passSide front| = 1 := by cases front <;> simp [passSide]
  have h := isMover_passPlace hW hH hc hcm ⟨he.trans hpe, hp⟩ ⟨he, hpe.trans hp⟩ hp0 he0
    (fun a ha h => (hB a (hnear a ha h)).2) hσ
  have e0 : passPlace p e H 0 = p := passPlace_of_le hH (by positivity)
  have e1 : passPlace p e H H = e := passPlace_of_ge hH (by linarith)
  obtain ⟨X, hX, rfl, rfl, hXv, hXb, hXt, hXc, hXf⟩ := exists_slab h
    (fun z hz => by simp only [passPlace_of_le hH hz, e0])
    (fun z hz => by simp only [passPlace_of_ge hH hz, e1])
    (fun a ha h' => by
      simp only [e0] at h'
      exact absurd (hB a (hnear a ha (h' ▸ left_mem_uIcc))).1.2 (by rw [h']; exact lt_irrefl _))
    (fun a ha h' => by
      simp only [e1] at h'
      exact absurd (hB a (hnear a ha (h' ▸ right_mem_uIcc))).1.1 (by rw [h']; exact lt_irrefl _)) s
  have hp1 := h.bot
  have he1 := h.top
  simp only [e0] at hXb hp1
  simp only [e1] at hXt he1
  refine ⟨X, rfl, rfl, hXv, hX.hasBlackboardEnds, ?_, fun y => ?_, fun y => ?_, hXf⟩
  · have key := FramedHom.stacking.isClassOf_blockPass hX h front s hXc (fun z hz a ha h' => ?_)
      (by simpa only [e1] using hL) (by simpa only [e0, e1] using fun a ha => (hB a ha).1)
      (by simpa only [e0] using hR) (by simpa only [e0, e1] using hpe) ?_ ?_
    · rw [← FramedHom.stacking.real_ofWord] at key
      exact key
    · simp only at h' ⊢
      rw [h', passDepth_of_le x₀ (hB a (hnear a ha (h' ▸ passPlace_mem z))).2]
      cases front <;> simp [passSide]
    · have := filter_lt_append (L := L ++ B) (fun a ha => (List.mem_append.1 ha).elim
        (fun ha => (hL a ha).trans hpe) fun ha => (hB a ha).1.2) hR
      rw [hXb, this.1, this.2, List.map_append, List.append_assoc]
    · have := filter_lt_append (M := B ++ R) hL fun a ha => (List.mem_append.1 ha).elim
        (fun ha => (hB a ha).1.1) fun ha => hpe.trans (hR a ha)
      rw [hXt, List.append_assoc, this.1, this.2, List.map_append]
  · rw [hXc]
    simp only [e0, hp1, and_true, left_mem_Icc, hH.le, true_and, eq_comm]
  · rw [hXc]
    simp only [e1, he1, and_true, right_mem_Icc, hH.le, true_and, eq_comm]

end FurtherNotions.KirbySteps

end
