/-
Pretzel knots whose shortest band is the one of the other sign are not slice.
-/
import Canon.Knot.SliceKnot
import Canon.Lemmas.Knot.SliceRibbon.PretzelBandsDiagram
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry
import Canon.Lemmas.Knot.SliceRibbon.QuasipositiveCycle
import Canon.Lemmas.Lee.KnotValues

/-!
# An obstruction to sliceness from Rasmussen's invariant

For odd `0 < c < a, b` the pretzel knot `P(-a, -b, c)` has a cycle of Lee homology of degree three,
so its invariant `s` is at least two and it is not smoothly slice; nor is its mirror image
`P(a, b, -c)`.

## Main results

* `Knot.IsPretzel.not_isSlice_of_lt`: `P(a, b, -c)` is not slice.
-/

open scoped Manifold

namespace Knot

variable {a b c : ℤ} {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- For odd `0 < c < a, b` the knot `P(-a, -b, c)` is not slice. -/
theorem IsPretzel.not_isSlice_of_neg_neg_pos (h : IsPretzel [-a, -b, c] K) (ha : Odd a)
    (hb : Odd b) (hc : Odd c) (hc0 : 0 < c) (hca : c < a) (hcb : c < b) : ¬ IsSlice K := by
  intro hK
  obtain ⟨o, ho⟩ := h
  let k : Fin 3 → ℤ := ![-a, -b, c]
  have hk : ∀ i, k i ≠ 0 := by
    intro i
    fin_cases i <;> simp [k] <;> omega
  have hodd : ∀ i, Odd (k i).natAbs := by
    intro i
    fin_cases i <;> simpa [k] using (by assumption)
  have hmax : 3 ≤ KhovanovB.sMax (Diagram.pretzel [-a, -b, c]) o :=
    KhovanovB.PretzelCycle.three_le_sMax (Diagram.isThreeBands_pretzel hk) (ρ := 2) hodd
      (by simp [k, hc0])
      (by simp [k, show (2 : Fin 3) + 1 = 0 from rfl]; omega)
      (by simp [k, show (2 : Fin 3) + 2 = 1 from rfl]; omega)
      (by simp [k, show (2 : Fin 3) + 1 = 0 from rfl]; omega)
      (by simp [k, show (2 : Fin 3) + 2 = 1 from rfl]; omega) o
  have hg := KhovanovB.abs_rasmussenS_le_of_isDiagramOfSphere (K := K) ho
  rw [show sliceGenus K = 0 from hK, KhovanovB.rasmussenS, Nat.cast_zero, mul_zero,
    abs_le] at hg
  omega

/-- For odd `0 < c < a, b` the knot `P(a, b, -c)` is not slice. -/
theorem IsPretzel.not_isSlice_of_lt (h : IsPretzel [a, b, -c] K) (ha : Odd a) (hb : Odd b)
    (hc : Odd c) (hc0 : 0 < c) (hca : c < a) (hcb : c < b) : ¬ IsSlice K := fun hK =>
  IsPretzel.not_isSlice_of_neg_neg_pos (by simpa using h.sphereMirror) ha hb hc hc0 hca hcb
    (isSlice_sphereMirror_iff.2 hK)

end Knot
