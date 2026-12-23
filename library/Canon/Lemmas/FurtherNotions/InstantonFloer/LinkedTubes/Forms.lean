/-
One-forms on the three-torus with values in the line which one half turn keeps.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Index
import Canon.Lemmas.FurtherNotions.InstantonFloer.LinkedTubes.Datum

/-!
# Axial forms

The half turn along the first period of the twisted torus keeps a line in `so(3)`.  The one-forms
with values in this line are triples of functions on the space which change their sign along the
second period.

## Main definition

* `FurtherNotions.InstantonFloer.LinkedTubes.axialForm`: the one-form with given components.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.isOneForm_axialForm`: it is a one-form.
* `FurtherNotions.InstantonFloer.LinkedTubes.axial_axialForm`: its components.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis
open GaugeAnalysis.TwistedTorus (IsSignPeriodic componentSign coordinate signs parity twist bundle
  int_sub)
open InstantonFloer.Admissible.TorusModel (atlas so3 star_so3 entry_so3 so3_eq_sum self_mem_domain)

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

/-- Translations by integral vectors. -/
theorem apply_add_of_isSignPeriodic {f : Coord 3 → ℝ} (hf : IsSignPeriodic (componentSign 0) f)
    {v : Coord 3} (hv : ∀ k, ∃ n : ℤ, v k = n) (x : Coord 3) : f (x + v) = signs v 0 * f x := by
  have h1 (j : Fin 3) (n : ℤ) (x : Coord 3) :
      f (x + EuclideanSpace.single j (n : ℝ)) = componentSign 0 j ^ n * f x := by
    have h2 : componentSign 0 j ≠ 0 := by fin_cases j <;> simp [componentSign]
    have h3 (n : ℤ) : f (x + EuclideanSpace.single j ((n + 1 : ℤ) : ℝ)) =
        componentSign 0 j * f (x + EuclideanSpace.single j (n : ℝ)) := by
      rw [← hf, add_assoc]
      congr 2
      ext k
      by_cases h : k = j <;> simp [h]
    induction n with
    | zero =>
      rw [show x + EuclideanSpace.single j ((0 : ℤ) : ℝ) = x by
        ext k; by_cases h : k = j <;> simp [h]]
      simp
    | succ n ih => rw [h3, ih, zpow_add_one₀ h2, ← mul_assoc, mul_comm (componentSign 0 j)]
    | pred n ih =>
      have h4 := h3 (-n - 1)
      rw [sub_add_cancel, ih] at h4
      rw [zpow_sub_one₀ h2, mul_assoc, mul_comm _ (f x), ← mul_assoc, h4, mul_comm,
        inv_mul_cancel_left₀ h2]
  choose n hn using hv
  have h2 : x + v = x + EuclideanSpace.single 0 (n 0 : ℝ) + EuclideanSpace.single 1 (n 1 : ℝ) +
      EuclideanSpace.single 2 (n 2 : ℝ) := by
    ext k
    fin_cases k <;> simp [hn]
  rw [h2, h1, h1, h1]
  simp [componentSign, signs, hn, GaugeAnalysis.TwistedTorus.parity_intCast]

open Classical in
/-- The one-form with the components `c` in the line which the first half turn keeps. -/
def axialForm (c : Fin 3 → Coord 3 → ℝ) : FrameOneForm atlas := fun i x μ =>
  if x ∈ atlas.domain i then so3 (c μ x) 0 0 else 0

variable {c : Fin 3 → Coord 3 → ℝ}

/-- **It is a one-form** of the twisted bundle. -/
theorem isOneForm_axialForm (hc : ∀ μ, ContDiff ℝ ∞ (c μ))
    (pc : ∀ μ, IsSignPeriodic (componentSign 0) (c μ)) : bundle.IsOneForm (axialForm c) := by
  refine WebIndexValue.isOneForm_iff.2 fun μ => ⟨fun i => ?_, fun i x hx => if_neg hx,
    fun i x => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · refine (ContDiff.contDiffOn ?_).congr fun x hx => if_pos hx
    have h (x : Coord 3) : so3 (c μ x) 0 0 = c μ x • so3 1 0 0 :=
      (so3_eq_sum _ _ _).trans (by rw [zero_smul_end, zero_smul_end, add_zero, add_zero])
    exact (funext h : (fun x => so3 (c μ x) 0 0) = _) ▸ (hc μ).smul contDiff_const
  · dsimp [axialForm]
    split_ifs
    · rw [star_so3]
    · rw [star_zero_end, neg_zero]
  · have hv := int_sub (i := i) (j := j) (hl.2.2.2.2 r hr).symm
    have h1 := apply_add_of_isSignPeriodic (pc μ) hv r
    rw [add_sub_cancel] at h1
    have h2 := WebIndexValue.so3_mul_twist (ψ r - r) (c μ r) 0 0
    rw [mul_zero, mul_zero, ← h1] at h2
    simp only [axialForm, if_pos (hl.2.1 hr), if_pos (hl.2.2.1 hr), bundle]
    exact h2

/-- The components of this one-form. -/
theorem axial_axialForm (c : Fin 3 → Coord 3 → ℝ) : axial (axialForm c) = c := by
  funext μ x
  obtain ⟨h0, -⟩ := entry_so3 (c μ x) 0 0
  simp [axial, axialForm, if_pos (self_mem_domain x), coordinate, h0]

end FurtherNotions.InstantonFloer.LinkedTubes
