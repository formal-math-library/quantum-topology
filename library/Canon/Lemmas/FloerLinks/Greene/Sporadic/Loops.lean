/-
The two loops of each sporadic family which miss the braid and the line.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Models
import Canon.Lemmas.FloerLinks.Greene.Sporadic.SideOne

/-!
# Loops off the braid and the line

Each loop is two chains of steps between nodes, joined at the far point of the tunnel.  It starts
at a node next to the crossing of the line and the braid, and its two words are those of
`SporadicData` carried to the loops around the two points of the plane.

## Main results

* `FloerLinks.Greene.Sporadic.Model.HasOffLoop`: such a loop with its two words.
* `hasOffLoop_IX₁`, `hasOffLoop_IX₂`, `hasOffLoop_X₁`, `hasOffLoop_X₂`: the loops.
-/

open Manifold3 Manifold3.TunnelOne

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

namespace Model

variable (M : Model)

/-- Two chart paths off the curves which close up through one point of the tunnel into a loop at
`P`, with the words on the first side, before conjugation by that of `P`, and on the second. -/
def HasOffLoop (P : ↥chartDomain) (inner outer : FreeGroup (Fin 2)) : Prop :=
  ∃ (A B Q : ↥chartDomain) (u v : FreeGroup (Fin 2)), M.Joins P A u ∧ M.Joins B Q v ∧
    chartMap A = chartMap B ∧ chartMap P = chartMap Q ∧
    inner = angleWord A * (angleWord B)⁻¹ * angleWord Q * (angleWord P)⁻¹ ∧ outer = u * v

/-- Shifting a position by turns shifts the point of the chart. -/
theorem node_shift {p q : ℤ} (hp : M.IsNode p) (hq : M.IsNode q) {m : ℤ} (h : q = p + m * M.size)
    (i j : ℤ) :
    chartMap (M.node hp i) = chartMap (M.node hq j) ∧
      angleWord (M.node hq j) * (angleWord (M.node hp i))⁻¹ = FreeGroup.of 1 ^ m := by
  have ha : M.toScale.angle q = M.toScale.angle p + 2 * Real.pi * m := by
    rw [h, M.toScale.angle_add]
  refine ⟨?_, ?_⟩
  · have hc : Real.cos (M.toScale.angle p) = Real.cos (M.toScale.angle q) := by
      rw [ha, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
    refine surfacePoint_eq_iff.2 ⟨?_, hc, i - j, by simp [node]⟩
    show surfaceHeight (M.toScale.angle p) i = surfaceHeight (M.toScale.angle q) j
    have e : (i : ℝ) = j + ((i - j : ℤ) : ℝ) := by push_cast; ring
    have hs : Real.sin (M.toScale.angle p) = Real.sin (M.toScale.angle q) := by
      rw [ha, mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]
    rw [e, surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, hs, heightFactor_congr hc,
      holeFn_congr hc]
  · rw [mul_inv_eq_iff_eq_mul]
    exact angleWord_add_turn _ _ m (j - i) (Prod.ext ha (by simp [node]))

omit M in
/-- The points of the far end reached from below and from above are one point. -/
theorem chartMap_far (k l i : ℤ) : chartMap (farUpper k i) = chartMap (farLower l i) := by
  have hc : Real.cos (farAngle + 2 * Real.pi * k) = farCos ∧
      Real.cos (-farAngle + 2 * Real.pi * l) = farCos := by
    constructor <;>
      rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi] <;> simp [cos_farAngle]
  refine surfacePoint_eq_iff.2 ⟨?_, hc.1.trans hc.2.symm, 0, by simp [farUpper, farLower]⟩
  have h : ∀ a : ℝ, Real.cos a = farCos → surfaceHeight a (i : ℝ) = 0 := fun a ha => by
    rw [surfaceHeight, holeFn_farEnd ((meridRadius_eq_highEnd_iff a).2 ha),
      mul_comm Real.pi, Real.sin_int_mul_pi]
    simp
  exact (h _ hc.1).trans (h _ hc.2).symm

omit M in
/-- The words of the two sides of the far end. -/
theorem angleWord_far (k i : ℤ) :
    angleWord (farUpper k i) = FreeGroup.of 1 ^ k ∧
      angleWord (farLower k i) =
        FreeGroup.of 1 ^ k * ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0) := by
  obtain ⟨f1, f2⟩ := farAngle_bounds
  obtain ⟨-, s2⟩ := seamAngle_bounds
  constructor
  · rw [angleWord_add_turn (farUpper 0 i) (farUpper k i) k 0
        (Prod.ext (by simp [farUpper]) (by simp [farUpper])),
      angleWord_upper ⟨by simp [farUpper]; linarith, by simp [farUpper]; linarith⟩, mul_one]
  · have hr : meridRadius (farLower 0 i).1.1 = highEnd :=
      (meridRadius_eq_highEnd_iff _).2 (by simp [farLower, cos_farAngle])
    rw [angleWord_add_turn (farLower 0 i) (farLower k i) k 0
        (Prod.ext (by simp [farLower]) (by simp [farLower])),
      angleWord_lower ⟨by simp [farLower]; linarith, by simp [farLower]; linarith⟩ ?_ (Or.inr hr)]
    rw [holeFn_farEnd hr]
    simp [farLower, mul_comm Real.pi, Real.sin_int_mul_pi]

end Model

open FreeGroup (of)

/-- The first loop of type IX. -/
theorem hasOffLoop_IX₁ (hp : modelIX.IsNode 13200) :
    modelIX.HasOffLoop (modelIX.node hp 2) (of 1 ^ 2 * (of 0)⁻¹ * of 1)
      ((of 1)⁻¹ * of 0 * of 1 * of 0) := by
  have n2 : modelIX.IsNode 12250 := by decide
  have n0 : modelIX.IsNode 10350 := by decide
  have n4 : modelIX.IsNode 9400 := by decide
  have n1 : modelIX.IsNode 16300 := by decide
  have n3 : modelIX.IsNode 23200 := by decide
  have hl : modelIX.LineInBand := by decide
  have h1 := (modelIX.joins_above n2 hp (by norm_num) (by decide) 2).symm.trans
    (modelIX.joins_farUpper hl 2 n2 2 (by decide) (by decide))
  have h2 := (((modelIX.joins_farLower hl 2 n0 2 (by decide) (by decide)).trans
    (modelIX.joins_below n4 n0 (by norm_num) (by decide) 2).symm).trans
    (modelIX.joins_strip n4 n1 (by decide) 2)).trans (modelIX.joins_strip n1 n3 (by decide) (2 + 1))
  obtain ⟨hs, hw⟩ := modelIX.node_shift hp n3 (m := 2) (by rfl) 2 (2 + 1 + 1)
  refine ⟨_, _, _, _, _, h1, h2, Model.chartMap_far 2 2 2, hs, ?_, ?_⟩
  · rw [mul_assoc _ (angleWord _) _, hw, (Model.angleWord_far 2 2).1, (Model.angleWord_far 2 2).2]
    group
  · simp only [Model.nodePass, Model.nodeSide, show ¬ modelIX.InRim 9400 by decide,
      show modelIX.InRim 10350 by decide, show modelIX.InRim 16300 by decide,
      show ¬ modelIX.InRim 23200 by decide, if_true, if_false]
    group

/-- The second loop of type IX. -/
theorem hasOffLoop_IX₂ (hp : modelIX.IsNode 13200) :
    modelIX.HasOffLoop (modelIX.node hp 2) (of 0 * (of 1 ^ 2)⁻¹) (of 1)⁻¹ := by
  have n2 : modelIX.IsNode 12250 := by decide
  have n0 : modelIX.IsNode 5350 := by decide
  have n2' : modelIX.IsNode 7450 := by decide
  have n3 : modelIX.IsNode 8200 := by decide
  have hl : modelIX.LineInBand := by decide
  have h1 := ((modelIX.joins_above n2 hp (by norm_num) (by decide) (1 + 1)).symm.trans
    (modelIX.joins_strip n0 n2 (by decide) 1).symm).trans
    (modelIX.joins_farLower hl 1 n0 1 (by decide) (by decide)).symm
  have h2 := (modelIX.joins_farUpper hl 1 n2' 1 (by decide) (by decide)).symm.trans
    (modelIX.joins_above n2' n3 (by norm_num) (by decide) 1)
  obtain ⟨hs, hw⟩ := modelIX.node_shift hp n3 (m := -1) (by rfl) (1 + 1) 1
  refine ⟨_, _, _, _, _, h1, h2, (Model.chartMap_far 1 1 1).symm, hs, ?_, ?_⟩
  · rw [mul_assoc _ (angleWord _) _]
    show _ = _ * (angleWord _ * (angleWord (modelIX.node hp (1 + 1)))⁻¹)
    rw [hw, (Model.angleWord_far 1 1).1, (Model.angleWord_far 1 1).2]
    group
  · simp only [Model.nodePass, show modelIX.InRim 12250 by decide, if_true]
    group

/-- The first loop of type X. -/
theorem hasOffLoop_X₁ (hp : modelX.IsNode 1290) :
    modelX.HasOffLoop (modelX.node hp 2) (of 1 * (of 0)⁻¹ * of 1)
      (of 0 * (of 1)⁻¹ * of 0 * of 1 * of 1) := by
  have n5 : modelX.IsNode 1930 := by decide
  have n4 : modelX.IsNode 1855 := by decide
  have n0 : modelX.IsNode 1160 := by decide
  have n7 : modelX.IsNode 1035 := by decide
  have n3 : modelX.IsNode 1720 := by decide
  have n1 : modelX.IsNode 2410 := by decide
  have hl : modelX.LineInBand := by decide
  have h1 := ((modelX.joins_strip hp n5 (by decide) 2).trans
    (modelX.joins_above n4 n5 (by norm_num) (by decide) (2 + 1)).symm).trans
    (modelX.joins_farUpper hl 1 n4 (2 + 1) (by decide) (by decide))
  have h2 := (((modelX.joins_farLower hl 1 n0 (2 + 1) (by decide) (by decide)).trans
    (modelX.joins_below n7 n0 (by norm_num) (by decide) (2 + 1)).symm).trans
    (modelX.joins_strip n7 n3 (by decide) (2 + 1))).trans
    (modelX.joins_strip n3 n1 (by decide) (2 + 1 + 1))
  obtain ⟨hs, hw⟩ := modelX.node_shift hp n1 (m := 1) (by rfl) 2 (2 + 1 + 1 + 1)
  refine ⟨_, _, _, _, _, h1, h2, Model.chartMap_far 1 1 (2 + 1), hs, ?_, ?_⟩
  · rw [mul_assoc _ (angleWord _) _, hw, (Model.angleWord_far 1 _).1, (Model.angleWord_far 1 _).2]
    group
  · simp only [Model.nodePass, Model.nodeSide, show ¬ modelX.InRim 1930 by decide,
      show modelX.InRim 1160 by decide, show ¬ modelX.InRim 1035 by decide,
      show modelX.InRim 1720 by decide, show modelX.InRim 2410 by decide, if_true, if_false]
    group

/-- The second loop of type X. -/
theorem hasOffLoop_X₂ (hp : modelX.IsNode 1290) :
    modelX.HasOffLoop (modelX.node hp 2) (of 0 * (of 1)⁻¹)
      (of 0 * (of 1)⁻¹ * (of 0)⁻¹) := by
  have n5 : modelX.IsNode 1930 := by decide
  have n4 : modelX.IsNode 1855 := by decide
  have n0 : modelX.IsNode 1160 := by decide
  have hl : modelX.LineInBand := by decide
  have h1 := (((modelX.joins_strip hp n5 (by decide) 2).trans
    (modelX.joins_above n4 n5 (by norm_num) (by decide) (2 + 1)).symm).trans
    (modelX.joins_strip n0 n4 (by decide) 2).symm).trans
    (modelX.joins_farLower hl 1 n0 2 (by decide) (by decide)).symm
  have h2 := ((modelX.joins_farUpper hl 1 n4 (1 + 1) (by decide) (by decide)).symm.trans
    (modelX.joins_above n4 n5 (by norm_num) (by decide) (1 + 1))).trans
    (modelX.joins_strip hp n5 (by decide) 1).symm
  obtain ⟨hs, hw⟩ := modelX.node_shift hp hp (m := 0) (by rfl) 2 1
  refine ⟨_, _, _, _, _, h1, h2, (Model.chartMap_far 1 1 2).symm, hs, ?_, ?_⟩
  · rw [mul_assoc _ (angleWord _) _, hw]
    show _ = angleWord (Model.farLower 1 2) * (angleWord (Model.farUpper 1 2))⁻¹ * _
    rw [(Model.angleWord_far 1 2).1, (Model.angleWord_far 1 2).2]
    group
  · simp only [Model.nodePass, show ¬ modelX.InRim 1930 by decide,
      show modelX.InRim 1855 by decide, if_true, if_false]
    group

end FloerLinks.Greene.Sporadic

end
