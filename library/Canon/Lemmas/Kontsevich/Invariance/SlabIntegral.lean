/-
The integral, over the box of the slabs of a frame, of the alternating sum over the corners of
the integrands of a word of pairs of edges.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabJump
import Canon.Lemmas.Kontsevich.Invariance.SlabSum
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The integral of the alternating sum over the box of the slabs

For an admissible frame of `k` slabs and a word `w` of `k` pairs of edges, the alternating sum
over the corners `ε` of the integrands of `w` in the pictures `F.pic ε` is, at strictly
decreasing heights `τ`, the product over `j` of the jump of the letter `w j` at the height
`τ j`, cut off outside the slab of rank `j` from the top.  A product of functions of the single
coordinates is integrable for the product measure as soon as its factors are, and its integral
is the product of the integrals of the factors.  Hence the alternating sum is integrable over
every measurable set of strictly decreasing sequences, and over such a set that contains the box
of the slabs its integral is the product of the integrals of the jumps over the slabs: it is
`(2πi) ^ k` times the sign of the word if `w` is the word of the crossings of the slabs, and
zero otherwise.

## Main results

* `Kontsevich.Invariance.SlabFrame.IsAdmissible.integrableOn_sum_wordIntegrand`: integrability
  of the alternating sum.
* `Kontsevich.Invariance.SlabFrame.IsAdmissible.integral_sum_wordIntegrand`: the value of its
  integral.
-/

open scoped ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The sign of a word, as a complex number: the product of the signs of the feet of its
letters. -/
theorem intCast_wordSign {c m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) :
    ((wordSign up w : ℤ) : ℂ) =
      ∏ j, ((if up (w j).1 then 1 else -1) * (if up (w j).2 then 1 else -1) : ℂ) := by
  unfold wordSign
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases up (w j).1 <;> cases up (w j).2 <;> simp

namespace SlabFrame

variable {k : ℕ} {F : SlabFrame k}

/-- The jump of a pair of edges, cut off outside the slab of rank `j` from the top, is
integrable over the line. -/
theorem IsAdmissible.integrable_indicator_jump (hF : F.IsAdmissible) (j : Fin k)
    (q : Fin F.c × Fin F.c) :
    Integrable ((Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump q)) volume := by
  have hle : F.bot (F.ord j) ≤ F.top (F.ord j) :=
    ((hF.level_mem (F.ord j)).1.trans (hF.level_mem (F.ord j)).2).le
  rw [integrable_indicator_iff measurableSet_Icc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
    (hF.intervalIntegrable_jump (F.ord j) q)

/-- The integral over the line of the jump of a pair of edges, cut off outside the slab of rank
`j` from the top, is the integral of the jump over the slab. -/
theorem IsAdmissible.integral_indicator_jump (hF : F.IsAdmissible) (j : Fin k)
    (q : Fin F.c × Fin F.c) :
    ∫ t, (Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump q) t =
      ∫ t in F.bot (F.ord j)..F.top (F.ord j), F.jump q t := by
  have hle : F.bot (F.ord j) ≤ F.top (F.ord j) :=
    ((hF.level_mem (F.ord j)).1.trans (hF.level_mem (F.ord j)).2).le
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle]

/-- The product over the letters of a word of their jumps, each cut off outside the slab of its
rank from the top, vanishes at the heights outside the box of the slabs. -/
theorem prod_indicator_jump_eq_zero (w : Fin k → Fin F.c × Fin F.c) {τ : Fin k → ℝ}
    (hτ : ¬ ∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))) :
    ∏ j, (Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump (w j)) (τ j) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 hτ
  exact Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)

/-- At strictly decreasing heights the alternating sum over the corners of the integrands of a
word is the product over its letters of their jumps, each cut off outside the slab of its rank
from the top. -/
theorem IsAdmissible.sum_wordIntegrand_eq_prod_indicator (hF : F.IsAdmissible)
    (w : Fin k → Fin F.c × Fin F.c) {τ : Fin k → ℝ} (hτ : StrictAnti τ) :
    ∑ ε : Fin k → Bool, (-1 : ℂ) ^ Cube.numFalse ε * (F.pic ε).wordIntegrand w τ =
      ∏ j, (Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump (w j)) (τ j) := by
  rw [hF.sum_wordIntegrand w hτ]
  split_ifs with h
  · exact (Finset.prod_congr rfl fun j _ => indicator_of_mem (h j) _).symm
  · exact (prod_indicator_jump_eq_zero w h).symm

/-- The product over the letters of a word of their jumps, each cut off outside the slab of its
rank from the top, is integrable over the space of all sequences of heights. -/
theorem IsAdmissible.integrable_prod_indicator_jump (hF : F.IsAdmissible)
    (w : Fin k → Fin F.c × Fin F.c) :
    Integrable (fun τ : Fin k → ℝ =>
      ∏ j, (Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump (w j)) (τ j)) volume :=
  Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure ℝ))
    fun j => hF.integrable_indicator_jump j (w j)

/-- The integral over the space of all sequences of heights of the product over the letters of
a word of their jumps, each cut off outside the slab of its rank from the top: the product of
the integrals of the jumps over the slabs. -/
theorem IsAdmissible.integral_prod_indicator_jump (hF : F.IsAdmissible)
    (w : Fin k → Fin F.c × Fin F.c) :
    ∫ τ : Fin k → ℝ,
        ∏ j, (Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump (w j)) (τ j) =
      ∏ j, ∫ t in F.bot (F.ord j)..F.top (F.ord j), F.jump (w j) t := by
  rw [integral_fintype_prod_volume_eq_prod
    fun j => (Icc (F.bot (F.ord j)) (F.top (F.ord j))).indicator (F.jump (w j))]
  exact Finset.prod_congr rfl fun j _ => hF.integral_indicator_jump j (w j)

/-- The alternating sum over the corners of the integrands of a word is integrable
over every measurable set of strictly decreasing sequences of heights. -/
theorem IsAdmissible.integrableOn_sum_wordIntegrand (hF : F.IsAdmissible)
    (w : Fin k → Fin F.c × Fin F.c) {Λ : Set (Fin k → ℝ)} (hΛm : MeasurableSet Λ)
    (hΛ : Λ ⊆ {τ | StrictAnti τ}) :
    IntegrableOn (fun τ => ∑ ε : Fin k → Bool,
      (-1 : ℂ) ^ Cube.numFalse ε * (F.pic ε).wordIntegrand w τ) Λ volume :=
  (hF.integrable_prod_indicator_jump w).integrableOn.congr_fun
    (fun _ hτ => (hF.sum_wordIntegrand_eq_prod_indicator w (hΛ hτ)).symm) hΛm

/-- The integral of the alternating sum over the corners of the integrands of a
word of pairs `e < f` of edges, over a measurable set of strictly decreasing sequences of
heights that contains the box of the slabs: `(2πi) ^ k` times the sign of the word for the word
of the crossings of the slabs, zero for every other word. -/
theorem IsAdmissible.integral_sum_wordIntegrand (hF : F.IsAdmissible)
    {w : Fin k → Fin F.c × Fin F.c} (hw : ∀ j, (w j).1 < (w j).2) {Λ : Set (Fin k → ℝ)}
    (hΛm : MeasurableSet Λ) (hΛ : Λ ⊆ {τ | StrictAnti τ})
    (hbox : {τ : Fin k → ℝ | ∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))} ⊆ Λ) :
    ∫ τ in Λ, ∑ ε : Fin k → Bool,
        (-1 : ℂ) ^ Cube.numFalse ε * (F.pic ε).wordIntegrand w τ =
      if w = F.word then (2 * Real.pi * Complex.I) ^ k * wordSign F.up w else 0 := by
  rw [setIntegral_congr_fun hΛm
      fun τ hτ => hF.sum_wordIntegrand_eq_prod_indicator w (hΛ hτ),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      fun τ hτ => prod_indicator_jump_eq_zero w fun h => hτ (hbox h),
    hF.integral_prod_indicator_jump w]
  split_ifs with h
  · rw [intCast_wordSign, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hF.integral_jump (F.ord j) (hw j), if_pos (by rw [h]; rfl)]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hF.integral_jump (F.ord j) (hw j)]
    exact if_neg hj

end SlabFrame

end Invariance

end Kontsevich

end
