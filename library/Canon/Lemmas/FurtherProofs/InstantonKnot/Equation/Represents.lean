/-
One-forms with imaginary values as elements of `L²`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Fields of one-forms in `L²`

The equations of gauge theory have values in one-forms, which are quadruples of quaternions. They
are imaginary and square integrable, and so are elements of a space `L²`.

## Main definition

* `FurtherProofs.InstantonKnot.Represents μ f g`: the element `f` of `L²` is the field `g`.
-/

open MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {f f' : Lp (ImaginaryForm 4) 2 μ}
  {g g' : M → FormSpace}

/-- The element `f` of `L²` is the field `g`. -/
def Represents {μ : Measure M} (f : Lp (ImaginaryForm 4) 2 μ) (g : M → FormSpace) : Prop :=
  ∀ᵐ x ∂μ, toForm (f x) = g x

namespace Represents

theorem eq (h : Represents f g) (h' : Represents f' g) : f = f' := by
  refine Lp.ext ?_
  filter_upwards [h, h'] with x h1 h2
  exact toForm.injective (h1.trans h2.symm)

theorem add (h : Represents f g) (h' : Represents f' g') : Represents (f + f') (g + g') := by
  filter_upwards [h, h', Lp.coeFn_add f f'] with x h1 h2 h3
  rw [h3, Pi.add_apply, map_add, h1, h2, Pi.add_apply]

theorem sub (h : Represents f g) (h' : Represents f' g') : Represents (f - f') (g - g') := by
  filter_upwards [h, h', Lp.coeFn_sub f f'] with x h1 h2 h3
  rw [h3, Pi.sub_apply, map_sub, h1, h2, Pi.sub_apply]

theorem smul (h : Represents f g) (r : ℝ) : Represents (r • f) (r • g) := by
  filter_upwards [h, Lp.coeFn_smul r f] with x h1 h2
  rw [h2, Pi.smul_apply, map_smul, h1, Pi.smul_apply]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Lp (ImaginaryForm 4) 2 μ} {g : ι → M → FormSpace}
    (h : ∀ i, Represents (f i) (g i)) : Represents (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, map_zero, Finset.sum_empty, Pi.zero_apply]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h i).add ih

end Represents

end FurtherProofs.InstantonKnot
