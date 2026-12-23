/-
The moved loop runs on lanes over the middle parts of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedEnd

/-!
# The moved loop over the edges

Over the middle part of an edge the loop at the end of its move runs along the lanes of the
points at which its curve leaves a hexagon on that edge, framed to the top sheet. Along a lane
the time of the edge is the edge blend of the offset, from the end of one chord to the start of
the next.

## Main definitions

* `LatticeConjectures.Skein.laneWindow`: the offsets at which a loop is over an edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.movedLoop_one_lane`: the moved loop on a lane.
-/

open CombinatorialMapB Set Function RibbonGraphB Real
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The offsets at which a loop is over an edge. -/
def laneWindow : Set ℝ :=
  Ioo (√2) (41 / 10 - √2)

/-- The root of two lies between `7 / 5` and `3 / 2`. -/
theorem sqrt_two_mem : √2 ∈ Ioo (7 / 5 : ℝ) (3 / 2) :=
  ⟨lt_sqrt_of_sq_lt (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The lane window lies between the middles of the chords. -/
theorem laneWindow_subset : laneWindow ⊆ Ioo 0 (41 / 10) := fun w hw =>
  ⟨(sqrt_nonneg 2).trans_lt hw.1, hw.2.trans_le (by linarith [sqrt_nonneg (2 : ℝ)])⟩

namespace ThickGraph

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

variable {G L}

/-- **The moved loop on a lane.** -/
theorem movedLoop_one_lane (p : P) {k : ℤ} (hy : (L.chord (loopPoint L p k)).2.1 = false) {w : ℝ}
    (hw : w ∈ laneWindow) :
    let y := L.chord (loopPoint L p k)
    let q : ℝ × ℝ × ℝ := ((G.edgeCoord L y (w, 1 / 2, 0)).1, G.laneU L y, 0)
    q ∈ bandDom ∧ G.movedLoop L p 1 (k * (41 / 10) + w) = G.bandMap (Γ.edge y.1) q ∧
      G.movedFraming L p 1 (k * (41 / 10) + w) =
        fderiv ℝ (G.bandMap (Γ.edge y.1)) q (0, 0, 1) := by
  intro y q
  obtain ⟨h₁, h₂⟩ := sqrt_two_mem
  obtain ⟨hw₁, hw₂⟩ := hw
  have hw₀ : 2 < w ^ 2 := lt_sq_of_sqrt_lt hw₁
  have hw₀' : 2 < (41 / 10 - w) ^ 2 := lt_sq_of_sqrt_lt (by linarith)
  have hY : ∀ {z : ℝ}, 2 < z ^ 2 → legHeight z ∈ Ioo (1 : ℝ) 2 := fun {z} hz => by
    have := strictMono_squash (show 0 < z ^ 2 - 2 by linarith)
    rw [squash_zero] at this
    exact ⟨by simp only [legHeight]; linarith, (legHeight_mem z).2⟩
  rcases lt_or_ge w 2 with hlt | hge
  · obtain ⟨ek, eo⟩ := loop_split (θ := k * (41 / 10) + w) (k := k)
      ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left] at eo
    obtain ⟨hd, hm, hf⟩ := vertexMap_legSlot (G := G) hy (hY hw₀)
    have eq' : q = (legTime (G.tail (Γ.edge y.1) = y.1) (legHeight w), G.laneU L y, 0) := by
      simp only [q, edgeCoord, legTime, legHeight, bandTime_of_le (show w ≤ 81 / 40 by linarith)]
      split_ifs <;> simp
    simp only [movedLoop, movedFraming, ek, eo, if_pos hlt, (turn_one _ w).1]
    rw [eq', chordMove_one_of_ge _ (by linarith),
      endLane_of_mid hy (by linarith [(hY hw₀).1]), ← L.chord_vert (loopPoint L p k)]
    exact ⟨hd, hm, hf⟩
  rcases lt_or_ge w (21 / 10) with hlt | hge'
  · obtain ⟨ek, eo⟩ := loop_split (θ := k * (41 / 10) + w) (k := k)
      ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left] at eo
    have hb : bandTime w ∈ Ioo (0 : ℝ) 1 := bandTime_mem_Ioo ⟨by linarith, by linarith⟩
    have hu := laneU_mem_Ioo (G := G) hy
    simp only [movedLoop, movedFraming]
    rw [ek, eo]
    simp only [if_neg (not_lt.2 hge), hy, Bool.false_eq_true, if_false, bandMove_one,
      (turn_one _ w).2.2]
    refine ⟨⟨?_, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [q]⟩, rfl, rfl⟩
    simp only [q, edgeCoord]
    split_ifs <;> constructor <;> linarith [hb.1, hb.2]
  · obtain ⟨ek, eo⟩ := loop_split (θ := k * (41 / 10) + w) (k := k + 1)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have eo' : loopOffset (k * (41 / 10) + w) = w - 41 / 10 := by rw [eo]; push_cast; ring
    have hz : 2 < (w - 41 / 10) ^ 2 := by linarith
    obtain ⟨hj₁, hj₂, -⟩ := joinPoint_mid hy
    have hY' := hY hz
    obtain ⟨hd, hm, hf⟩ := vertexMap_legSlot (G := G) hj₂ hY'
    rw [laneU_joinPoint hy] at hd hm hf
    have hje : Γ.edge (joinPoint y).1 = Γ.edge y.1 := by rw [hj₁]; exact Γ.edge_flip_apply y.1
    have eq' : q = (legTime (G.tail (Γ.edge (joinPoint y).1) = (joinPoint y).1)
        (legHeight (w - 41 / 10)), G.laneU L y, 0) := by
      simp only [q, edgeCoord, legTime, legHeight,
        bandTime_of_ge (show 83 / 40 ≤ w by linarith), show (41 / 10 - w) ^ 2 = (w - 41 / 10) ^ 2 by
          ring]
      rw [hje, hj₁]
      by_cases ht : G.tail (Γ.edge y.1) = y.1
      · rw [if_pos ht, if_neg fun h => Γ.flip_ne y.1 (h.symm.trans ht)]
        simp
      · rw [if_neg ht, if_pos (by
          have := flip_tail_of_ne G ht
          rw [← this, Γ.flip_flip, this])]
        simp
    simp only [movedLoop, movedFraming, ek, eo', if_pos (show w - 41 / 10 < 2 by linarith),
      (turn_one _ (w - 41 / 10)).1, ← joinPoint_chord_loopPoint (L := L) p k]
    rw [eq', chordMove_one_of_le _ (by linarith), endLane_of_mid hj₂ (by linarith [hY'.1])]
    rw [hje] at hd hm hf ⊢
    exact ⟨hd, hm, hf⟩

end ThickGraph

end LatticeConjectures.Skein
