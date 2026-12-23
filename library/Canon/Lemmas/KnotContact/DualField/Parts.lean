/-
The conditions on a dual field, one by one.
-/
import Canon.KnotContact.DiscWeight

/-!
# The conditions on a dual field

Names for the parts of `KnotContact.IsDualField`.
-/

open scoped RealInnerProductSpace ContDiff

namespace KnotContact.IsDualField

variable {K : SpaceKnot} {w : Space → Space}

/-- A dual field is smooth. -/
theorem contDiff (hw : IsDualField K w) : ContDiff ℝ ∞ w :=
  hw.1

/-- A dual field vanishes nowhere. -/
theorem ne_zero (hw : IsDualField K w) : ∀ q, w q ≠ 0 :=
  hw.2.1

/-- The rays of a dual field miss the Reeb chords. -/
theorem reebFlow_notMem (hw : IsDualField K w) : ∀ c : ReebChord K, ∀ τ ∈ Set.Icc 0 c.length,
    reebFlow τ c.start ∉ Set.range (rays w) :=
  hw.2.2.2.1

/-- Some field normal to a dual field pushes the knot off to a curve that links it `-1` times. -/
theorem lk_eq (hw : IsDualField K w) : ∃ v : Space → Space, ContDiff ℝ ∞ v ∧
    (∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) ∧ ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) = -1 :=
  hw.2.2.2.2

end KnotContact.IsDualField
