/-
The parameters of a knot over one period.
-/
import Canon.Knot.Basic

/-!
# One period of a knot

A knot is a curve of period `2π`, and a half-open period runs through it once.

## Main results

* `Published2.ThinPosition.injOn_Ico`: different parameters of a period are different points.
* `Published2.ThinPosition.exists_mem_Ico`: every point has a parameter in a given period.
-/

open Set

namespace Published2.ThinPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : Knot.Link I M 1}

/-- The points of a knot are the values of its parametrization. -/
theorem mem_carrier_iff {p : M} : p ∈ K.carrier ↔ ∃ t, K 0 t = p := by
  simp [Knot.Link.carrier]

/-- A period of the parameter runs through a knot once. -/
theorem injOn_Ico (K : Knot.Link I M 1) (a : ℝ) : InjOn (K 0) (Ico a (a + 2 * Real.pi)) := by
  intro s hs t ht he
  obtain ⟨-, k, hk⟩ := K.injective he
  have hpi := Real.two_pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra hcon
    nlinarith [hs.2, ht.1, not_lt.1 hcon]
  have h2 : (-1 : ℝ) < k := by
    by_contra hcon
    nlinarith [hs.1, ht.2, not_lt.1 hcon]
  have h3 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [h3] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- Every point of a knot has a parameter in a given period. -/
theorem exists_mem_Ico (K : Knot.Link I M 1) (a t : ℝ) :
    ∃ s ∈ Ico a (a + 2 * Real.pi), K 0 s = K 0 t := by
  obtain ⟨s, hs, he⟩ := (K.periodic 0).exists_mem_Ico Real.two_pi_pos t a
  exact ⟨s, hs, he.symm⟩

end Published2.ThinPosition
