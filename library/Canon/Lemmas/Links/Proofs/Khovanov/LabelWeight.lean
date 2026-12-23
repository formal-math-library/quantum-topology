import Canon.Lemmas.Khovanov.FrontBound.SmallCircle
import Canon.Topology.Knot.Khovanov.Basic

/-!
# The weight of a label and the degree of a generator

A circle of a smoothing is labelled by a generator of Khovanov's algebra `A = R[ε]`. The label
`false` stands for the unit and `true` for `ε`. The integer `KhovanovB.FrontBound.labelWeight` of a
label is the degree of its generator in the grading `Khovanov.grading` of `A`.

## Main definitions

* `Published.Links.LabelWeight.generator`: the generator of a label.

## Main results

* `Published.Links.LabelWeight.labelWeight_eq_iff`: the weight of a label is the degree of its
  generator.
* `Published.Links.LabelWeight.grading_eq_span`: the weights determine the grading.
-/

namespace Published.Links.LabelWeight

open KhovanovB.FrontBound

variable (R : Type*) [CommRing R]

/-- The generator of Khovanov's algebra that a label stands for. -/
def generator (b : Bool) : DualNumber R := if b then DualNumber.eps else 1

/-- The piece of degree `p` of `Khovanov.grading` is spanned by the generators of the labels whose
weight `KhovanovB.FrontBound.labelWeight` is `p`. -/
theorem grading_eq_span (p : ℤ) :
    Khovanov.grading R p = Submodule.span R (generator R '' {b | labelWeight b = p}) := by
  rw [Khovanov.grading]
  split_ifs with h₁ h₂
  · have h : {b | labelWeight b = p} = {false} := by
      ext b
      cases b <;> simp [labelWeight, h₁]
    simp [h, generator]
  · have h : {b | labelWeight b = p} = {true} := by
      ext b
      cases b <;> simp [labelWeight, h₂]
    simp [h, generator]
  · have h : {b | labelWeight b = p} = ∅ := by
      ext b
      cases b <;> simp [labelWeight, Ne.symm h₁, Ne.symm h₂]
    simp [h]

/-- **The weight of a label is the degree of its generator.** The integer
`KhovanovB.FrontBound.labelWeight` of a label is the only `p` for which the generator of the label
lies in the piece of degree `p` of `Khovanov.grading`. -/
theorem labelWeight_eq_iff [Nontrivial R] (b : Bool) (p : ℤ) :
    labelWeight b = p ↔ generator R b ∈ Khovanov.grading R p := by
  constructor
  · rintro rfl
    exact grading_eq_span R _ ▸ Submodule.subset_span ⟨b, rfl, rfl⟩
  · rw [Khovanov.grading]
    cases b <;> split_ifs with h₁ h₂ <;>
      simp [labelWeight, generator, Submodule.mem_span_singleton, TrivSqZeroExt.ext_iff, *]

end Published.Links.LabelWeight
