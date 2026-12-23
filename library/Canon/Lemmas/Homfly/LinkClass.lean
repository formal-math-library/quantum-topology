/-
Isotopy classes of oriented links: two links have the same class exactly when they are equivalent.
-/
import Canon.Homfly.SkeinModule
import Canon.Lemmas.Knot.Isotopy

/-!
# Isotopy classes of oriented links

`Homfly.LinkClass I M` is the quotient of the oriented links of `M`, with any number of
components, by the relation `Homfly.LinkRel I M`: the same number of components, and equivalent.
This relation is an equivalence relation, so two links have the same class exactly when they are
related.

## Main results

* `Homfly.linkRel_of_eqvGen`: the relation is its own equivalence closure.
* `Homfly.LinkClass.of_eq_of_iff`: two links with the same number of components have the same
  class if and only if they are equivalent.
-/

open scoped Manifold ContDiff

namespace Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The relation `Homfly.LinkRel` on oriented links is reflexive, symmetric and transitive, so
it contains its equivalence closure. -/
theorem linkRel_of_eqvGen {a b : Σ n : ℕ, Knot.Link I M n}
    (hab : Relation.EqvGen (LinkRel I M) a b) : LinkRel I M a b := by
  induction hab with
  | rel a b h => exact h
  | refl a => exact ⟨rfl, Knot.Link.Equivalent.refl _⟩
  | symm a b _ ih =>
    obtain ⟨na, Ka⟩ := a
    obtain ⟨nb, Kb⟩ := b
    obtain ⟨h, e⟩ := ih
    change na = nb at h
    subst h
    exact ⟨rfl, e.symm⟩
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨na, Ka⟩ := a
    obtain ⟨nb, Kb⟩ := b
    obtain ⟨nc, Kc⟩ := c
    obtain ⟨h, e⟩ := ih1
    obtain ⟨h', e'⟩ := ih2
    change na = nb at h
    change nb = nc at h'
    subst h
    subst h'
    exact ⟨rfl, e.trans e'⟩

/-- Two oriented links with the same number of components have the same isotopy class if and
only if they are equivalent. -/
theorem LinkClass.of_eq_of_iff {n : ℕ} {K K' : Knot.Link I M n} :
    LinkClass.of K = LinkClass.of K' ↔ K.Equivalent K' := by
  refine ⟨fun h => ?_, fun h => Quot.sound ⟨rfl, h⟩⟩
  obtain ⟨h1, e⟩ := linkRel_of_eqvGen (Quot.eqvGen_exact h)
  cases h1
  exact e

end Homfly
