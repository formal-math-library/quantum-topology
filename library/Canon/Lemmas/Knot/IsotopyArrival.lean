/-
The numbering and the parameters at which an isotopy of oriented links arrives.
-/
import Canon.Knot.LinkIsotopy

/-!
# The arrival of an isotopy of links

An isotopy from `L` to `L'` ends at a parametrization of `L'`. The numbering and the parameters of
`L'` at which it arrives are determined by the isotopy, the parameters up to full turns.

## Main results

* `Knot.Link.Isotopy.toFun_one_eq_iff`
-/

open scoped Manifold

namespace Knot.Link.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {L L' : Link I M n}

/-- The point `s` of the component `i` arrives at the point `u` of the component `j` of `L'` just
if `j` is the component `endPerm i` and `u` is `endParam i s` up to full turns. -/
theorem toFun_one_eq_iff (f : Isotopy L L') (i j : Fin n) (s u : ℝ) :
    f.toFun 1 i s = L' j u ↔
      j = f.endPerm i ∧ ∃ k : ℤ, u = f.endParam i s + k * (2 * Real.pi) := by
  rw [(f.endParam_spec i).2.2.2 s]
  constructor
  · intro h
    obtain ⟨h, k, hk⟩ := L'.injective h
    exact ⟨h.symm, -k, by push_cast; linarith⟩
  · rintro ⟨rfl, k, rfl⟩
    exact ((L'.periodic _).int_mul k _).symm

end Knot.Link.Isotopy
