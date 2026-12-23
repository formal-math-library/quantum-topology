/-
Lines in the strips of an open book and in its contact strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram

/-!
# Lines in contact strips

The contact strip of a strip reaches a little beyond its middle half.  So the lines at small heights
are lines of the contact strip, too.

## Main results

* `FurtherProofs.ContactClass.exists_climb_crossShift_eq`: small heights are heights in the
  contact strips.
* `FurtherProofs.ContactClass.image_contactStrip_eq_levelArc`: level arcs are lines in the contact
  strips.
-/

open Set Function
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- Some graphs at a constant height of the line are in the upper quarter of the strip. -/
theorem one_quarter_lt_stripHeight {v : ℝ} (hv : 9 / 20 ≤ v) : 1 / 4 < stripHeight v := by
  refine lt_of_lt_of_le ?_ (strictMono_stripHeight.monotone hv)
  have h1 := Real.two_mul_arctan (x := 9 / 20) (by norm_num) (by norm_num)
  have h2 : Real.arctan 1 < Real.arctan (2 * (9 / 20) / (1 - (9 / 20) ^ 2)) :=
    Real.arctan_strictMono (by norm_num)
  rw [← h1, Real.arctan_one] at h2
  rw [stripHeight]
  have hp := Real.pi_pos
  rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
  linarith

/-- The strip height is odd. -/
theorem stripHeight_neg (v : ℝ) : stripHeight (-v) = -stripHeight v := by
  rw [stripHeight, stripHeight, Real.arctan_neg, mul_neg]

/-- Small heights of the line are heights in the contact strips. -/
theorem exists_climb_crossShift_eq (c : ℝ) {v : ℝ} (hv : |v| < 1 / 2) :
    ∃ u ∈ Ioo (-1 : ℝ) 1, climb (crossShift c ((1 + u) / 2)) = stripHeight v := by
  have hcont : Continuous fun u : ℝ => climb (crossShift c ((1 + u) / 2)) := by
    refine continuous_climb.comp ?_
    unfold crossShift
    fun_prop
  have h0 : climb (crossShift c ((1 + -1) / 2)) = stripHeight (-(1 / 2)) := by
    norm_num [crossShift, climb]
  have h1 : climb (crossShift c ((1 + 1) / 2)) = stripHeight (1 / 2) := by
    norm_num [crossShift, climb]
  obtain ⟨h2, h3⟩ := abs_lt.1 hv
  refine intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hcont.continuousOn ⟨?_, ?_⟩
  · rw [h0]
    exact strictMono_stripHeight h2
  · rw [h1]
    exact strictMono_stripHeight h3

/-- The heights in the contact strips increase. -/
theorem strictMonoOn_climb_crossShift {c : ℝ} (hc : |c| < 1 / 4) :
    StrictMonoOn (fun u => climb (crossShift c ((1 + u) / 2))) (Icc (-1) 1) := by
  obtain ⟨hmono, himage, -⟩ := crossShift_spec hc
  have hhalf : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → (1 + u) / 2 ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact fun u hu v hv huv => strictMonoOn_climb (himage.le (mem_image_of_mem _ (hhalf hu)))
    (himage.le (mem_image_of_mem _ (hhalf hv))) (hmono (hhalf hu) (hhalf hv) (by linarith))

/-- Level arcs are lines in the contact strips. -/
theorem image_contactStrip_eq_levelArc {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {c u v : ℝ} (hc : |c| < 1 / 4)
    (h : climb (crossShift c ((1 + u) / 2)) = stripHeight v) (f : ℝ × ℝ → M) :
    (fun s => contactStrip c f (s, u)) '' Icc 0 1 = levelArc f v := by
  rw [levelArc, ← image_crossShift hc fun s => f (s, stripHeight v)]
  simp only [contactStrip, h]

end FurtherProofs.ContactClass
