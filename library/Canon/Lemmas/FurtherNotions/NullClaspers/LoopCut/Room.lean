/-
The room in a node for the motions which squeeze a leaf towards the core of its solid torus.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.SlotChart

/-!
# Room for the squeezing of a leaf

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.otherTubes`: the solid tori at the other slots of the node.
* `FurtherNotions.NullClaspers.LoopCut.room`: an open set around the ring of the solid torus at slot `0`
  and beyond, off the solid tori at the other slots.
* `FurtherNotions.NullClaspers.LoopCut.closedRing`: the points near the ring of the solid torus at slot
  `0`, at heights around those of its core.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.mem_room`
-/

open Set Clasper Clasper.TreeSurgery FurtherTheory.HomologyCylinders
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The solid tori at the slots `1` and `2` of the standard node. -/
def otherTubes : Set (ℝ × ℂ) := ⋃ k : {k : Fin 3 // k ≠ 0}, slotRot k '' tubeRegion

/-- The points within `η` of the heights of the core at slot `0`, over the ring of its solid
torus. -/
def closedRing (η : ℝ) : Set (ℝ × ℂ) :=
  {p | (192 / 100) ^ 2 ≤ Complex.normSq (p.2 - 1) ∧ Complex.normSq (p.2 - 1) ≤ (208 / 100) ^ 2 ∧
    |p.1 - heightPoly p.2| ≤ η}

/-- An open set around the ring at slot `0` and beyond, off the solid tori at the other slots. -/
def room : Set (ℝ × ℂ) :=
  {p | |p.1| < 3 / 5 ∧ |p.2.im| < 43 / 20 ∧ p.2.re < 379 / 50 ∧
    (31 / 20 < p.2.re ∨ (19 / 10) ^ 2 < Complex.normSq (p.2 - 1) ∧
      Complex.normSq (p.2 - 1) < (21 / 10) ^ 2)} \ otherTubes

/-- The solid tori at the other slots form a compact set. -/
theorem isCompact_otherTubes : IsCompact otherTubes :=
  isCompact_iUnion fun k => isCompact_tubeRegion.image (by unfold slotRot; fun_prop)

/-- The room is open. -/
theorem isOpen_room : IsOpen room := by
  have h2 : Continuous Complex.re := Complex.continuous_re
  have h3 : Continuous Complex.im := Complex.continuous_im
  have h4 : Continuous fun p : ℝ × ℂ => p.2.re := by fun_prop
  have h5 : Continuous fun p : ℝ × ℂ => |p.2.im| := by fun_prop
  have h6 : Continuous fun p : ℝ × ℂ => Complex.normSq (p.2 - 1) :=
    Complex.continuous_normSq.comp (by fun_prop)
  exact ((isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt h5 continuous_const).inter ((isOpen_lt h4 continuous_const).inter
      ((isOpen_lt continuous_const h4).union
        ((isOpen_lt continuous_const h6).inter (isOpen_lt h6 continuous_const)))))).sdiff
    isCompact_otherTubes.isClosed

/-- The other solid tori stay away from the band. -/
theorem re_le_of_mem_otherTubes {p : ℝ × ℂ} (hp : p ∈ otherTubes) : p.2.re ≤ 1553 / 1000 := by
  obtain ⟨⟨k, hk⟩, q, hq, rfl⟩ := mem_iUnion.1 hp
  have h0 : (slotDir k).re = -1 / 2 := by
    rw [slotDir_eq_cases]
    fin_cases k <;> simp at hk ⊢
  have h1 := (Complex.re_le_norm (slotDir k * (q.2 - 1))).trans_eq (by
    rw [norm_mul, norm_slotDir, one_mul])
  rw [mul_sub, mul_one, Complex.sub_re, h0] at h1
  have h2 := (tubeRegion_bounds hq).2.2
  show (slotDir k * q.2).re ≤ _
  linarith

/-- The other solid tori stay away from the heights of the core over the ring. -/
theorem notMem_otherTubes_of_mem_closedRing {p : ℝ × ℂ} (hp : p ∈ closedRing (33 / 100)) :
    p ∉ otherTubes := by
  intro h
  obtain ⟨⟨k, hk⟩, q, hq, rfl⟩ := mem_iUnion.1 h
  obtain ⟨h1, h2, h3⟩ := heightPoly_tube hq
  obtain ⟨h4, h5, h6⟩ := hp
  have h7 := abs_le.1 h1
  have h8 := abs_le.1 h6
  have h9 : (slotRot k q).1 = q.1 := rfl
  have h2' : (192 / 100) ^ 2 ≤ Complex.normSq (q.2 - 1) := by linarith
  have h3' : Complex.normSq (q.2 - 1) ≤ (208 / 100) ^ 2 := by linarith
  obtain rfl | rfl := (by decide : ∀ k : Fin 3, k ≠ 0 → k = 1 ∨ k = -1) k hk
  · have e : (starRingEnd ℂ) (slotDir 1) * (slotRot 1 q).2 = q.2 := conj_slotDir_mul_cancel 1 q.2
    have h := heightPoly_sub_nextHeight h4 h5 (e.symm ▸ h2') (e.symm ▸ h3')
    rw [nextHeight, e] at h
    linarith
  · have e : (starRingEnd ℂ) (slotDir 1) * q.2 = (slotRot (-1) q).2 := by
      conv_lhs => rw [← one_mul q.2, ← slotDir_zero, ← add_neg_cancel (1 : Fin 3), slotDir_add,
        mul_assoc, conj_slotDir_mul_cancel]
      rfl
    have h := heightPoly_sub_nextHeight h2' h3' (e.symm ▸ h4) (e.symm ▸ h5)
    rw [nextHeight, e] at h
    linarith

/-- Points over the ring at heights near those of the core, and all points beyond it, lie in the
room. -/
theorem mem_room {p : ℝ × ℂ} (h1 : |p.1| < 3 / 5) (h2 : |p.2.im| < 43 / 20) (h3 : p.2.re < 379 / 50)
    (h4 : p.2.re ≤ 1553 / 1000 → p ∈ closedRing (33 / 100)) : p ∈ room := by
  rcases le_or_gt p.2.re (1553 / 1000) with h | h
  · exact ⟨⟨h1, h2, h3, .inr ⟨by linarith [(h4 h).1], by linarith [(h4 h).2.1]⟩⟩,
      notMem_otherTubes_of_mem_closedRing (h4 h)⟩
  · exact ⟨⟨h1, h2, h3, .inl (by linarith)⟩, fun hp => h.not_ge (re_le_of_mem_otherTubes hp)⟩

end FurtherNotions.NullClaspers.LoopCut

end
