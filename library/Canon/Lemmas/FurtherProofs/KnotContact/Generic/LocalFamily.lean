/-
Variations of an almost complex structure in an open set, for cobordisms.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Universal

/-!
# Variations between the ends of a cobordism

The structure of a cobordism may be changed freely between its ends.  In a generic family the changes
are antilinear maps in an open set of covectors, without any symmetry, and their sums contain all
values at each of its points.

## Main definitions

* `KnotContact.IsLocalFamily J W O μ`: families of structures that vary freely in `O`.
* `KnotContact.Cobordism.Disc.IsCountedShape`: the shapes of the discs that are counted.
-/

open Topology

noncomputable section

namespace KnotContact

/-- A family of structures that are varied in the set `O` alone.  At a point of `O` the sums of the
fields `μ i` contain a field that takes a given value at a given vector, cut off to any neighbourhood
of the point. -/
structure IsLocalFamily (J W : Phase → Phase →L[ℝ] Phase) (O : Set Phase)
    (μ : ℕ → Phase → Phase →L[ℝ] Phase) : Prop extends IsVariedFamily J W μ where
  eventually_eq_zero : ∀ i, ∀ x ∉ O, x.2 ≠ 0 → ∀ᶠ y in 𝓝 x, μ i y = 0
  rich : ∀ x ∈ O, ∀ e ≠ 0, ∀ v : Phase, ∃ ν : Phase → Phase →L[ℝ] Phase, ContinuousAt ν x ∧
    ν x e = v ∧ ∀ V ∈ 𝓝 x, ∃ (β : Phase → ℝ) (t : Parameters), ContinuousOn β {y | y.2 ≠ 0} ∧
      (∀ y, 0 ≤ β y) ∧ 0 < β x ∧ (∀ y, β y ≠ 0 → y ∈ V) ∧
        ∀ y : Phase, y.2 ≠ 0 → combine μ t y = β y • ν y

/-- The shapes of the discs of a cobordism that are counted.  All finite punctures are negative; or the
chord at infinity goes to the knot, the last finite puncture is positive, at a chord from the knot, and
the others are negative. -/
def Cobordism.Disc.IsCountedShape {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc) : Prop :=
  (∀ i, (D.chord i).isLeft) ∨ D.top.IsToKnot ∧ ∃ h : 0 < D.arity,
    (∃ a : LinkChord K₁ p₁, a.IsFromKnot ∧ D.chord ⟨D.arity - 1, by omega⟩ = .inr a) ∧
      ∀ i : Fin D.arity, (i : ℕ) < D.arity - 1 → (D.chord i).isLeft

end KnotContact

end
