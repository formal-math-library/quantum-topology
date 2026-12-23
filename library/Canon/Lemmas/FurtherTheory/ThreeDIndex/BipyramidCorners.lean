/-
The slide of the bipyramid at the truncation triangles.
-/
import Canon.Lemmas.ThreeDIndex.BipyramidHomeo

/-!
# The slide at the truncation triangles

The slide between the two and the three tetrahedra of a truncated bipyramid carries the truncation
triangle at each of the five vertices into the one at the same vertex, in both directions.

## Main results

* `FurtherTheory.bend_eq_two_thirds`, `FurtherTheory.unbend_eq_two_thirds`.
* `FurtherTheory.unbend_lt_two_thirds`: inner points stay off the truncation triangles.
-/

noncomputable section

open TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid

namespace FurtherTheory

/-- A point of the two tetrahedra with a weight `2 / 3` has gauge one. -/
theorem oldGauge_eq_one {u : Fin 5 → ℝ} (h : IsOldPoint u) {i : Fin 5} (hi : u i = 2 / 3) :
    oldGauge u = 1 := by
  refine le_antisymm (oldGauge_mem h).2 ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;>
    simp [oldGauge, hi] <;> norm_num

/-- A point of the three tetrahedra with a weight `2 / 3` has gauge one. -/
theorem newGauge_eq_one {v : Fin 5 → ℝ} (h : IsNewPoint v) {i : Fin 5} (hi : v i = 2 / 3) :
    newGauge v = 1 := by
  refine le_antisymm (newGauge_mem h).2 ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;>
    simp [newGauge, hi] <;> norm_num

/-- At a weight `2 / 3` the gauge after the change of weights is the excess of that weight, as
large as the slide needs to bring it back to `2 / 3`. -/
theorem newGauge_toNew {u : Fin 5 → ℝ} (h : IsOldPoint u) {i : Fin 5} (hi : u i = 2 / 3) :
    0 < newGauge (toNew u) ∧
      toNew u i - newCentre i = (2 / 3 - newCentre i) * newGauge (toNew u) := by
  obtain ⟨hs, hu, h0⟩ := id h
  simp only [Fin.sum_univ_five] at hs
  obtain ⟨m1, m2, m3⟩ := middle_le u
  have hm : 0 ≤ middle u := le_min (hu 1).1 (le_min (hu 2).1 (hu 3).1)
  have := (hu 0).1
  have := (hu 1).1
  have := (hu 2).1
  have := (hu 3).1
  have := (hu 4).1
  set v := toNew u with hv
  have v0 : v 0 = u 0 + 3 / 2 * middle u := rfl
  have v1 : v 1 = u 1 - middle u := rfl
  have v2 : v 2 = u 2 - middle u := rfl
  have v3 : v 3 = u 3 - middle u := rfl
  have v4 : v 4 = u 4 + 3 / 2 * middle u := rfl
  have c : ∀ j, newCentre j = if j = 0 ∨ j = 4 then 1 / 2 else 0 := newCentre_apply
  set e : ℝ := if i = 0 ∨ i = 4 then 6 * v i - 3 else 3 / 2 * v i with he
  have hH : newGauge v = e := by
    refine le_antisymm ?_ ?_
    · rw [he]
      simp only [newGauge, max_le_iff]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
        simp +decide only [if_true, if_false] <;>
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> rcases h0 with h0 | h0 <;> linarith
    · fin_cases i <;> simp [he, newGauge]
  refine ⟨?_, ?_⟩
  · rw [hH, he]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
      simp +decide only [if_true, if_false] <;> linarith
  · rw [hH, he, c]
    fin_cases i <;> simp +decide <;> ring

/-- The slide to the three tetrahedra keeps the truncation triangle of each vertex. -/
theorem bend_eq_two_thirds {u : Fin 5 → ℝ} (h : IsOldPoint u) {i : Fin 5} (hi : u i = 2 / 3) :
    bend u i = 2 / 3 := by
  obtain ⟨hpos, hd⟩ := newGauge_toNew h hi
  rw [bend, oldGauge_eq_one h hi, slide, hd]
  field_simp
  ring

/-- At a weight `2 / 3` the gauge after the change of weights back is the excess of that
weight. -/
theorem oldGauge_toOld {v : Fin 5 → ℝ} (h : IsNewPoint v) {i : Fin 5} (hi : v i = 2 / 3) :
    0 < oldGauge (toOld v) ∧
      toOld v i - oldCentre i = (2 / 3 - oldCentre i) * oldGauge (toOld v) := by
  obtain ⟨hs, hw, h0⟩ := id h
  simp only [Fin.sum_univ_five] at hs
  have hm : 0 ≤ min (v 0) (v 4) := le_min (hw 0).1 (hw 4).1
  have := min_le_left (v 0) (v 4)
  have := min_le_right (v 0) (v 4)
  have := (hw 0).1
  have := (hw 1).1
  have := (hw 2).1
  have := (hw 3).1
  have := (hw 4).1
  set u := toOld v with hu
  have u0 : u 0 = v 0 - min (v 0) (v 4) := rfl
  have u1 : u 1 = v 1 + 2 / 3 * min (v 0) (v 4) := rfl
  have u2 : u 2 = v 2 + 2 / 3 * min (v 0) (v 4) := rfl
  have u3 : u 3 = v 3 + 2 / 3 * min (v 0) (v 4) := rfl
  have u4 : u 4 = v 4 - min (v 0) (v 4) := rfl
  set e : ℝ := if i = 0 ∨ i = 4 then 3 / 2 * u i else 3 * (u i - 1 / 3) with he
  have hG : oldGauge u = e := by
    refine le_antisymm ?_ ?_
    · rw [he]
      simp only [oldGauge, max_le_iff]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
        simp +decide only [if_true, if_false] <;>
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
        first
        | linarith
        | (rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 3), abs_le]; constructor <;> linarith)
    · have : ∀ r : ℝ, 3 * (r - 1 / 3) ≤ 3 * |r - 1 / 3| := fun r =>
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
        simp +decide only [he, if_true, if_false, oldGauge, le_max_iff]
      exacts [.inr (.inl le_rfl), .inl (.inl (this _)), .inl (.inr (.inl (this _))),
        .inl (.inr (.inr (this _))), .inr (.inr le_rfl)]
  refine ⟨?_, ?_⟩
  · rw [hG, he]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
      simp +decide only [if_true, if_false] <;> linarith
  · rw [hG, he, oldCentre_apply]
    fin_cases i <;> simp +decide <;> ring

/-- The slide to the two tetrahedra keeps the truncation triangle of each vertex. -/
theorem unbend_eq_two_thirds {v : Fin 5 → ℝ} (h : IsNewPoint v) {i : Fin 5} (hi : v i = 2 / 3) :
    unbend v i = 2 / 3 := by
  obtain ⟨hpos, hd⟩ := oldGauge_toOld h hi
  rw [unbend, newGauge_eq_one h hi, slide, hd]
  field_simp
  ring

/-- A point off the truncation triangles is slid to such a point. -/
theorem unbend_lt_two_thirds {v : Fin 5 → ℝ} (h : IsNewPoint v) (hlt : ∀ i, v i < 2 / 3)
    (i : Fin 5) : unbend v i < 2 / 3 := by
  refine ((isOldPoint_unbend h).2.1 i).2.lt_of_ne fun e => (hlt i).ne ?_
  rw [← bend_eq_two_thirds (isOldPoint_unbend h) e, bend_unbend h]

end FurtherTheory

end
