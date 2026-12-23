/-
The pictures of a skein triple of stated tangles and their core lines.
-/
import Canon.Bridge.Proofs.Skein.Marked.ColumnPictures
import Canon.Bridge.Proofs.Skein.Marked.CrossingColumn
import Canon.Lemmas.Skein.BigonRules.Standing
import Canon.Lemmas.Skein.BigonStrip.Sign

/-!
# The core lines of the standing pictures

A crossing of stated tangles and its two smoothings are drawn with vertical ribbons in the standard
ball (`Skein.Bigon.stdRibbon`).  This file lists the core lines of these ribbons, and the pictures
in the closed cube of a column which the core lines become there.

## Main definitions and results

* `Published2.Links.StatedTangle.tripleCores`, `tripleModel`: the core lines, in the ball and in the
  cube.
* `Published2.Links.StatedTangle.mem_tripleCores`: a vertical segment of full length in a picture is
  centred on a core line.
* `Published2.Links.StatedTangle.cubeMap_image_tripleCores`: the core lines in the cube.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open Skein.Bigon (stdRibbon)
open Skein.OtherBridge (smoothingCores acrossCoord alongCoord)

namespace Published2.Links.StatedTangle

/-- The core lines of the ribbons in the standard ball. -/
def tripleCores : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![{q | ∃ k, ∃ X ∈ Icc (-3 : ℝ) 3, crossStrip k (X, 0) = q}, smoothingCores 1 ∩ standardBall,
    smoothingCores (-1) ∩ standardBall]

/-- The models of the three pictures in the cube. -/
def tripleModel : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![crossingModel, profileModel 1 (cubeExcess (1 / 3)) (cubePlane (1 / 3)),
    profileModel (-1) (cubeExcess (1 / 3)) (cubePlane (1 / 3))]

/-- The pictures are near the plane. -/
theorem abs_le_of_mem_stdRibbon {k : Fin 3} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ stdRibbon k) : |q 2| ≤ 5 / 4 := by
  have hs : ∀ u : ℝ, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  fin_cases k
  · rcases hq with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [abs_le] at h ⊢ <;> constructor <;>
      linarith [h.1, h.2, (hs (1 - q 0 * q 0)).1, (hs (1 - q 0 * q 0)).2, (hs (1 - q 1 * q 1)).1,
        (hs (1 - q 1 * q 1)).2]
  · exact hq.1.trans (by norm_num)
  · exact hq.1.trans (by norm_num)

/-- The core lines are in the pictures, near the plane. -/
theorem tripleCores_subset {k : Fin 3} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ tripleCores k) :
    q ∈ stdRibbon k ∩ standardBall ∧ |q 2| ≤ 1 := by
  have hh : ∀ X, |hill X| ≤ 1 := fun X => by
    rw [abs_of_nonneg (hill_nonneg X)]
    exact hill_le_one X
  fin_cases k
  · obtain ⟨k, X, hX, rfl⟩ := hq
    refine ⟨⟨?_, fun i => ?_⟩, abs_crossStrip_two_le k X⟩
    · fin_cases k
      · exact .inl ⟨by simp [crossStrip, overStrip], by simp [crossStrip, overStrip, hill]⟩
      · exact .inr ⟨by simp [crossStrip, underStrip], by simp [crossStrip, underStrip, hill]⟩
    · have h3 := abs_le.2 hX
      have h1 := (hh X).trans (by norm_num : (1 : ℝ) ≤ 3)
      fin_cases k <;> fin_cases i <;> simp [crossStrip, overStrip, underStrip, h3, h1]
  · obtain ⟨⟨h, h'⟩, hb⟩ := hq
    refine ⟨⟨⟨by simp [h], ?_⟩, hb⟩, by simp [h]⟩
    simpa [acrossCoord, alongCoord, add_comm] using h'
  · obtain ⟨⟨h, h'⟩, hb⟩ := hq
    refine ⟨⟨⟨by simp [h], ?_⟩, hb⟩, by simp [h]⟩
    simpa [acrossCoord, alongCoord, add_comm, sub_eq_add_neg] using h'

/-- **A vertical segment of full length in a picture is centred on a core line**; for the smoothings
its centre is in the plane. -/
theorem mem_tripleCores {k : Fin 3} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (h0 : k ≠ 0 → q 2 = 0) (h : ∀ t ∈ Icc (-1 : ℝ) 1,
      (!₂[q 0, q 1, q 2 + t / 4] : EuclideanSpace ℝ (Fin 3)) ∈ stdRibbon k) :
    q ∈ tripleCores k := by
  have hmid := h 0 ⟨by norm_num, zero_le_one⟩
  rw [zero_div, add_zero] at hmid
  fin_cases k
  · have hp := h 1 ⟨by norm_num, le_rfl⟩
    have hm := h (-1) ⟨le_rfl, by norm_num⟩
    rw [neg_div, ← sub_eq_add_neg] at hm
    rcases Bigon.mem_crossingCore_of_ends hp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨0, q 0, abs_le.1 (hq 0), ?_⟩
      ext i
      fin_cases i <;> simp_all [crossStrip, overStrip]
    · refine ⟨1, q 1, abs_le.1 (hq 1), ?_⟩
      ext i
      fin_cases i <;> simp_all [crossStrip, underStrip]
  · refine ⟨⟨h0 (by simp), ?_⟩, hq⟩
    have := hmid.2
    simpa [acrossCoord, alongCoord, add_comm] using this
  · refine ⟨⟨h0 (by simp), ?_⟩, hq⟩
    have := hmid.2
    simpa [acrossCoord, alongCoord, add_comm, sub_eq_add_neg] using this

/-- Points of the core lines over one point of the plane are equal or far from each other. -/
theorem eq_of_mem_tripleCores {k : Fin 3} {q q' : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ tripleCores k) (hq' : q' ∈ tripleCores k) (h0 : q 0 = q' 0) (h1 : q 1 = q' 1)
    (h2 : |q 2 - q' 2| ≤ 1) : q = q' := by
  have hext : q 2 = q' 2 → q = q' := fun h => by
    ext i
    fin_cases i
    exacts [h0, h1, h]
  have e0 : ∀ X, crossStrip 0 (X, 0) = !₂[X, 0, hill X] := fun X => by
    ext i
    fin_cases i <;> simp [crossStrip, overStrip]
  have e1 : ∀ X, crossStrip 1 (X, 0) = !₂[0, X, -hill X] := fun X => by
    ext i
    fin_cases i <;> simp [crossStrip, underStrip]
  have hfar : ¬ |hill 0 - -hill 0| ≤ 1 := by
    rw [hill_zero]
    norm_num
  fin_cases k
  · obtain ⟨k, X, -, rfl⟩ := hq
    obtain ⟨k', X', -, rfl⟩ := hq'
    fin_cases k <;> fin_cases k' <;> simp only [Fin.zero_eta, Fin.mk_one, e0, e1] at h0 h1 h2 ⊢ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    · rw [h0]
    · subst h0 h1
      exact (hfar h2).elim
    · subst h0 h1
      rw [abs_sub_comm] at h2
      exact (hfar h2).elim
    · rw [h1]
  · exact hext (hq.1.1.trans hq'.1.1.symm)
  · exact hext (hq.1.1.trans hq'.1.1.symm)

/-- **The core lines in the cube** are the models. -/
theorem cubeMap_image_tripleCores (k : Fin 3) :
    cubeMap (1 / 3) '' tripleCores k = tripleModel k ∩ closedBox := by
  have hb : cubeMap (1 / 3) '' standardBall = closedBox := by
    rw [cubeMap_image_standardBall (by norm_num)]
    norm_num [closedBox]
  have key : ∀ κ, cubeMap (1 / 3) '' (smoothingCores κ ∩ standardBall) =
      profileModel κ (cubeExcess (1 / 3)) (cubePlane (1 / 3)) ∩ closedBox := fun κ => by
    rw [image_inter (bijective_cubeMap (by norm_num)).1, hb,
      cubeMap_image_smoothingCores (by norm_num)]
  fin_cases k
  · ext q
    constructor
    · rintro ⟨_, ⟨k, X, hX, rfl⟩, rfl⟩
      exact cubeMap_crossStrip_mem k (abs_le.2 hX)
    · intro hq
      obtain ⟨k, X, hX, rfl⟩ := exists_cubeMap_crossStrip_eq hq
      exact ⟨_, ⟨k, X, hX, rfl⟩, rfl⟩
  · exact key 1
  · exact key (-1)

/-- The models are made of the two axes outside the middle of the cube. -/
theorem isAxialOutside_tripleModel (k : Fin 3) : IsAxialOutside (tripleModel k) := by
  fin_cases k
  · exact isAxialOutside_crossingModel
  · exact isAxialOutside_profileModel (.inl rfl) (by norm_num) le_rfl
  · exact isAxialOutside_profileModel (.inr rfl) (by norm_num) le_rfl

end Published2.Links.StatedTangle
