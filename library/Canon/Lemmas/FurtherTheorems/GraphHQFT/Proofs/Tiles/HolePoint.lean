/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSegment
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.DiscExtension
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pieces

/-!
# Coordinates about the hole of a triangle

The complex plane is embedded in a triangle, in one of two senses, with the unit disc going onto
the closed hole.

## Main definitions

* `FurtherTheorems.GraphHQFT.holePoint`: the embedding.

## Main results

* `FurtherTheorems.GraphHQFT.image_holePoint`: the unit disc goes onto the hole.
* `FurtherTheorems.GraphHQFT.piecePlace_slit`: the sides of the slit in these coordinates.
-/

open Set Function Metric
open DefectTQFT.SurgeryHQFT.OpenBook.Model (chord norm_slitDir slitDir slitDir_ne_zero)
open FieldTheoryResults.CutExterior (slitOffset norm_slitOffset)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The weights of a point about the middle of the slit. -/
def holeWeight (η : Bool) (z : ℂ) : Fin 3 → ℝ :=
  ![7 / 18 + (z.re + bif η then z.im else -z.im) / 18,
    7 / 18 + (z.re - bif η then z.im else -z.im) / 18, 2 / 9 - z.re / 9]

theorem holeWeight_pos {η : Bool} {z : ℂ} (hz : ‖z‖ < 2) (i : Fin 3) : 0 < holeWeight η z i := by
  have h₁ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have h₂ := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  fin_cases i <;> cases η <;> simp [holeWeight] <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem continuous_holeWeight (η : Bool) : Continuous (holeWeight η) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> cases η <;> simp only [holeWeight] <;> simp <;> fun_prop

theorem sum_holeWeight (η : Bool) (z : ℂ) : ∑ i, holeWeight η z i = 1 := by
  rw [Fin.sum_univ_three]
  simp [holeWeight]
  ring

theorem holeWeight_injective (η : Bool) : Injective (holeWeight η) := fun z z' h => by
  have h₀ := congrFun h 0
  have h₂ := congrFun h 2
  cases η <;> simp [holeWeight] at h₀ h₂ <;> exact Complex.ext (by linarith) (by linarith)

/-- **The plane in a triangle**, about the middle of the slit, with the hole as its unit disc. -/
def holePoint (η : Bool) (z : ℂ) : stdSimplex ℝ (Fin 3) :=
  ⟨holeWeight η (contraction 2 z), fun i =>
    (holeWeight_pos (norm_contraction_lt one_lt_two z) i).le, sum_holeWeight η _⟩

theorem holePoint_pos (η : Bool) (z : ℂ) (i : Fin 3) : 0 < holePoint η z i :=
  holeWeight_pos (norm_contraction_lt one_lt_two z) i

theorem holePoint_apply (η : Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) (i : Fin 3) :
    holePoint η z i = holeWeight η z i := by
  show holeWeight η (contraction 2 z) i = _
  rw [contraction_of_le hz]

theorem continuous_holePoint (η : Bool) : Continuous (holePoint η) :=
  ((continuous_holeWeight η).comp (continuous_contraction one_lt_two)).subtype_mk _

theorem holePoint_injective (η : Bool) : Injective (holePoint η) := fun _ _ h =>
  contraction_injective one_lt_two (holeWeight_injective η (congrArg Subtype.val h))

theorem norm_lt_one_iff (z : ℂ) : ‖z‖ < 1 ↔ |z.im| < 20 * chord (z.re / 20) := by
  rw [← div_lt_iff₀' (by norm_num), chord, Real.lt_sqrt (by positivity), Complex.norm_def,
    Real.sqrt_lt' one_pos, Complex.normSq_apply, div_pow, sq_abs]
  constructor <;> intro h <;> nlinarith

/-- **The unit disc goes onto the hole.** -/
theorem image_holePoint (η : Bool) : holePoint η '' ball 0 1 = hole := by
  have key : ∀ {z : ℂ} {w : stdSimplex ℝ (Fin 3)}, w.1 = holeWeight η z → (‖z‖ < 1 ↔ w ∈ hole) :=
    fun {z w} h => by
    have h₂ : w 2 = 2 / 9 - z.re / 9 := congrFun h 2
    have hd : |w 0 - w 1| = |z.im| / 9 := by
      have h₀ := congrFun h 0
      have h₁ := congrFun h 1
      rw [show w 0 - w 1 = w.1 0 - w.1 1 from rfl, h₀, h₁]
      cases η
      · rw [show holeWeight false z 0 - holeWeight false z 1 = -(z.im / 9) by
          simp [holeWeight]; ring, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      · rw [show holeWeight true z 0 - holeWeight true z 1 = z.im / 9 by
          simp [holeWeight]; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    rw [norm_lt_one_iff]
    show _ ↔ |w 0 - w 1| < holeWidth (w 2)
    rw [hd, h₂, holeWidth, show (2 / 9 - (2 / 9 - z.re / 9)) * (9 / 20) = z.re / 20 by ring]
    constructor <;> intro h <;> linarith
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    exact (key (funext (holePoint_apply η hz.le))).1 hz
  · intro hw
    have hs := sum_three w
    let z : ℂ := ⟨2 - 9 * w 2, bif η then 9 * (w 0 - w 1) else 9 * (w 1 - w 0)⟩
    have hz : w.1 = holeWeight η z := funext fun i => by
      fin_cases i <;> cases η <;> simp [holeWeight, z] <;>
        [show w 0 = _; show w 0 = _; show w 1 = _; show w 1 = _; show w 2 = _; show w 2 = _] <;>
        linarith
    have h1 := (key hz).2 hw
    exact ⟨z, mem_ball_zero_iff.2 h1,
      stdSimplex.ext (funext fun i => (holePoint_apply η h1.le i).trans (congrFun hz i).symm)⟩

/-- **The sides of the slit** in these coordinates. -/
theorem piecePlace_slit (η κ : Bool) (u : stdSimplex ℝ (Fin 2)) :
    piecePlace true (some (κ == η, true)) (stdSimplex.map (Fin.succAbove 0) u) =
      holePoint η (20 * (slitOffset κ u / slitDir)) := by
  have hu : u 0 + u 1 = 1 := (Fin.sum_univ_two _).symm.trans u.2.2
  set y : stdSimplex ℝ (Fin 3) := stdSimplex.map (Fin.succAbove 0) u
  have hy : pieceFar true y = u 0 / 3 + 4 * u 1 / 9 ∧ pieceHeight true y = u 0 / 3 + u 1 / 9 := by
    have h₁ : y 1 = u 0 := stdSimplex.map_succAbove_apply 0 u 0
    have h₂ : y 2 = u 1 := stdSimplex.map_succAbove_apply 0 u 1
    simp [pieceFar, pieceHeight, h₁, h₂]
  have hz : ‖20 * (slitOffset κ u / slitDir)‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_slitOffset, norm_slitDir]
    norm_num
  have hz' : 20 * (slitOffset κ u / slitDir) = ⟨u 1 - u 0,
      20 * bif κ then chord ((u 1 - u 0) / 20) else -chord ((u 1 - u 0) / 20)⟩ := by
    rw [slitOffset, mul_div_cancel_left₀ _ slitDir_ne_zero]
    apply Complex.ext <;> simp
    ring
  have hs := squeeze_mul (t := pieceHeight true y)
  rw [hy.2, holeWidth, show (2 / 9 - (u 0 / 3 + u 1 / 9)) * (9 / 20) = (u 1 - u 0) / 20 by
    linarith] at hs
  refine ext_farCorner (κ == η) ?_ ?_
  · rw [piecePlace_far, holePoint_apply η hz, hz', hy.1, hy.2]
    generalize squeeze true (u 0 / 3 + u 1 / 9) = k at hs
    generalize chord ((u 1 - u 0) / 20) = c at hs
    rw [show u 0 = 1 - u 1 by linarith] at hs ⊢
    cases κ <;> cases η <;> simp [holeWeight, farCorner] <;> linarith
  · rw [piecePlace_two, holePoint_apply η hz, hz', hy.2]
    simp only [holeWeight]
    simp
    linarith

end FurtherTheorems.GraphHQFT

end
