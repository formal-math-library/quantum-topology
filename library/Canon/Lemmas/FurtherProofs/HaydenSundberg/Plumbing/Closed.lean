/-
The pieces of the model of the knot of Hayden and Sundberg are closed.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Model

/-!
# The pieces of the plumbing model are closed

## Main results

* `isClosed_knot`, `isClosed_sheet`, `isClosed_firstDisc`, `isClosed_secondDisc`.
* `mem_bands_of_mem_sheet`, `mem_knot_of_mem_sheet`: what the sheet lies over.
-/

open Set

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- Where the first rectangle has its boundary. -/
theorem firstDepth_eq_zero {p : ℂ × ℝ} (h : firstDepth p = 0) :
    p.2 = 0 ∨ p.2 = 3 ∨ |(firstCoord p).re| = 2 := by
  rcases min_choice (min (p.2 * (3 - p.2)) (3 / 4)) (2 - |(firstCoord p).re|) with h1 | h1
  · rcases min_choice (p.2 * (3 - p.2)) (3 / 4) with h2 | h2
    · rw [firstDepth, h1, h2, mul_eq_zero, sub_eq_zero] at h
      exact h.imp id fun h => Or.inl h.symm
    · rw [firstDepth, h1, h2] at h
      norm_num at h
  · rw [firstDepth, h1] at h
    exact .inr (.inr (by linarith))

/-- Where the second rectangle has its boundary. -/
theorem secondDepth_eq_zero {p : ℂ × ℝ} (h : secondDepth p = 0) :
    p.2 = 0 ∨ p.2 = 2 ∨ |p.1.im| = 4 := by
  rcases min_choice (p.2 * (2 - p.2)) (4 - |p.1.im|) with h1 | h1
  · rw [secondDepth, h1, mul_eq_zero, sub_eq_zero] at h
    exact h.imp id fun h => Or.inl h.symm
  · rw [secondDepth, h1] at h
    exact .inr (.inr (by linarith))

/-- The knot is closed. -/
theorem isClosed_knot : IsClosed knot := by
  have e : knot = ({p | firstDepth p = 0} ∩ {p | |(firstCoord p).im| = 1} ∩
      ({p | p.2 = 0} ∩ {p | 1 ≤ |p.1.re|} ∪ {p | p.2 = 3} ∪ {p | |(firstCoord p).re| = 2})) ∪
      ({p | secondDepth p = 0} ∩ {p | |p.1.re| = 1} ∩
        ({p | p.2 = 0} ∩ {p | 1 ≤ |p.1.im|} ∪ {p | p.2 = 2} ∪ {p | |p.1.im| = 4})) := by
    ext p
    refine or_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun h0 => ?_⟩⟩
      ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ?_⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun h0 => ?_⟩⟩
    · rcases firstDepth_eq_zero h1 with h | h | h
      exacts [.inl (.inl ⟨h, h3 h⟩), .inl (.inr h), .inr h]
    · rcases h3 with (h | h) | h
      · exact h.2
      · rw [mem_ofPred_eq, h0] at h
        norm_num at h
      · rw [mem_ofPred_eq, firstCoord_of_le (by rw [h0]; norm_num)] at h
        rw [h]
        norm_num
    · rcases secondDepth_eq_zero h1 with h | h | h
      exacts [.inl (.inl ⟨h, h3 h⟩), .inl (.inr h), .inr h]
    · rcases h3 with (h | h) | h
      · exact h.2
      · rw [mem_ofPred_eq, h0] at h
        norm_num at h
      · rw [h]
        norm_num
  have h1 : Continuous fun p : ℂ × ℝ => |(firstCoord p).im| := by fun_prop
  have h2 : Continuous fun p : ℂ × ℝ => |(firstCoord p).re| := by fun_prop
  have h3 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
  have h4 : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
  rw [e]
  refine (((isClosed_eq continuous_firstDepth continuous_const).inter
    (isClosed_eq h1 continuous_const)).inter ((((isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const h4)).union (isClosed_eq continuous_snd continuous_const)).union
        (isClosed_eq h2 continuous_const))).union
    (((isClosed_eq continuous_secondDepth continuous_const).inter
      (isClosed_eq h4 continuous_const)).inter ((((isClosed_eq continuous_snd
        continuous_const).inter (isClosed_le continuous_const h3)).union
          (isClosed_eq continuous_snd continuous_const)).union (isClosed_eq h3 continuous_const)))

/-- The first band is closed. -/
theorem isClosed_firstBand : IsClosed firstBand :=
  (isClosed_eq continuous_firstDepth continuous_const).inter (isClosed_le
    (f := fun p : ℂ × ℝ => |(firstCoord p).im|) (by fun_prop) continuous_const)

/-- The second band is closed. -/
theorem isClosed_secondBand : IsClosed secondBand :=
  (isClosed_eq continuous_secondDepth continuous_const).inter (isClosed_le
    (f := fun p : ℂ × ℝ => |p.1.re|) (by fun_prop) continuous_const)

/-- The knot lies in the two bands. -/
theorem knot_subset : knot ⊆ firstBand ∪ secondBand :=
  union_subset_union (fun _ h => ⟨h.1, h.2.1.le⟩) fun _ h => ⟨h.1, h.2.1.le⟩

/-- The sheet lies over the two bands. -/
theorem mem_bands_of_mem_sheet {p : ℂ × ℝ × ℝ} (h : p ∈ sheet) :
    (p.1, p.2.1) ∈ firstBand ∪ secondBand :=
  h.elim (fun h => knot_subset h.1) fun h => h.1

/-- The sheet ends at the time `1`. -/
theorem time_le_one_of_mem_sheet {p : ℂ × ℝ × ℝ} (h : p ∈ sheet) : p.2.2 ≤ 1 :=
  h.elim (fun h => h.2.2) fun h => h.2.le

/-- Before the time `1` the sheet lies over the knot. -/
theorem mem_knot_of_mem_sheet {p : ℂ × ℝ × ℝ} (h : p ∈ sheet) (ht : p.2.2 < 1) :
    (p.1, p.2.1) ∈ knot :=
  h.elim (fun h => h.1) fun h => absurd h.2 ht.ne

/-- The sheet is closed. -/
theorem isClosed_sheet : IsClosed sheet := by
  have h1 : Continuous fun p : ℂ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have h2 : Continuous fun p : ℂ × ℝ × ℝ => p.2.2 := by fun_prop
  exact ((isClosed_knot.preimage h1).inter ((isClosed_le continuous_const h2).inter
    (isClosed_le h2 continuous_const))).union (((isClosed_firstBand.union
      isClosed_secondBand).preimage h1).inter (isClosed_eq h2 continuous_const))

/-- The first disc is closed. -/
theorem isClosed_firstDisc : IsClosed firstDisc := by
  have h1 : Continuous fun p : ℂ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have h2 := continuous_firstDepth.comp h1
  exact (isClosed_eq (f := fun p : ℂ × ℝ × ℝ => (firstCoord (p.1, p.2.1)).im) (by fun_prop)
    continuous_const).inter ((isClosed_le continuous_const h2).inter
      (isClosed_eq (by fun_prop) (continuous_const.add h2)))

/-- The second disc is closed. -/
theorem isClosed_secondDisc : IsClosed secondDisc := by
  have h1 : Continuous fun p : ℂ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have h2 := continuous_secondDepth.comp h1
  exact (isClosed_eq (f := fun p : ℂ × ℝ × ℝ => p.1.re) (by fun_prop)
    continuous_const).inter ((isClosed_le continuous_const h2).inter
      (isClosed_eq (by fun_prop) (continuous_const.add h2)))

end FurtherProofs.HaydenSundberg.Plumbing
