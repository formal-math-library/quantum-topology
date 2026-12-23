/-
The integrand of a word of pairs of edges as a product of functions of one height each.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The integrand of a word on the whole space of heights

The integrand of a word of pairs of edges of a string picture
(`Kontsevich.Invariance.Picture.wordIntegrand`) is a product of functions of one height each: the
factor of a letter is the form of its pair of edges, cut off outside the common heights of the
two edges.  If these cut-off forms are integrable on the line, as they are for a picture that is
cut off near the ends of its edges, then the integrand of every word is integrable on the whole
space of heights, and not only on the decreasing sequences.

## Main results

* `Kontsevich.Milnor.StringPicture.integrable_wordIntegrand`: integrability of the integrand of a
  word on the space of all heights.
* `Kontsevich.Milnor.ae_forall_notMem_finset`: almost every family of heights avoids a given
  finite set of heights.
-/

open MeasureTheory

noncomputable section

namespace Kontsevich

namespace Milnor

/-- Almost every family of `d` heights avoids a given finite set of heights. -/
theorem ae_forall_notMem_finset (d : ℕ) (c : Finset ℝ) : ∀ᵐ τ : Fin d → ℝ, ∀ j, τ j ∉ c := by
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ s : ℝ, s ∉ (c : Set ℝ) := c.finite_toSet.countable.ae_notMem volume
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => (volume : Measure ℝ))
    (i := j)).eventually h

namespace StringPicture

variable {m : ℕ} (N : StringPicture m)

open Classical in
/-- If the forms of the pairs of different edges, cut off outside the common heights of the two
edges, are integrable on the line, then the integrand of every word of pairs of different edges
is integrable on the space of all heights. -/
theorem integrable_wordIntegrand
    (hint : ∀ e f, e ≠ f →
      Integrable fun s : ℝ => if N.Alive e s ∧ N.Alive f s then N.form (e, f) s else 0)
    {d : ℕ} {w : Fin d → Fin N.c × Fin N.c} (hw : ∀ j, (w j).1 ≠ (w j).2) :
    Integrable (N.wordIntegrand w) :=
  Integrable.fintype_prod (μ := fun _ : Fin d => volume)
    (f := fun j s => if N.Alive (w j).1 s ∧ N.Alive (w j).2 s then N.form (w j) s else 0)
    fun j => hint (w j).1 (w j).2 (hw j)

end StringPicture

end Milnor

end Kontsevich

end
