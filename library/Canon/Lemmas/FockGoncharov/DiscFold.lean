import Canon.Lemmas.FockGoncharov.DiscDiameter
import Mathlib.Topology.Order.IntermediateValue

/-!
# A path along the diameter of the disc that turns back

A path from `-1` to `1` along the real diameter of the closed unit disc which is not injective:
it reaches `1`, comes back to `-1` and then runs to `1`.  It has the same ends and covers the
same set as the diameter, but it is not an edge of a graph drawn on the disc.

## Main definitions

* `FockGoncharov.Disc.foldedEdge`: the path `t ↦ 2 t (4 t - 3) ^ 2 - 1`.
* `FockGoncharov.Disc.threeQuarters`: the time `3 / 4`, at which the path is at `-1` again.
-/

open scoped unitInterval

noncomputable section

namespace FockGoncharov

namespace Disc

/-- The polynomial `t (4 t - 3) ^ 2`, which runs from `0` to `1` on the unit interval, reaching
`1` at `t = 1 / 4` and coming back to `0` at `t = 3 / 4`. -/
def foldPoly (t : ℝ) : ℝ :=
  t * (4 * t - 3) ^ 2

/-- The polynomial `t (4 t - 3) ^ 2` is non-negative for `0 ≤ t`. -/
theorem foldPoly_nonneg {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ foldPoly t :=
  mul_nonneg h0 (sq_nonneg _)

/-- The polynomial `t (4 t - 3) ^ 2` is at most `1` for `t ≤ 1`. -/
theorem foldPoly_le_one {t : ℝ} (h1 : t ≤ 1) : foldPoly t ≤ 1 := by
  have h : foldPoly t - 1 = (t - 1) * (4 * t - 1) ^ 2 := by
    unfold foldPoly
    ring
  have h2 : (t - 1) * (4 * t - 1) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- A path along the real diameter of the closed unit disc from `-1` to `1` that turns back: the
time `t` goes to `2 t (4 t - 3) ^ 2 - 1`, which is `-1` again at `t = 3 / 4`. -/
def foldedEdge : C(I, Disc) :=
  ⟨fun t => mk (((2 * foldPoly t - 1 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [foldPoly_nonneg t.2.1, foldPoly_le_one t.2.2]), by
    refine Continuous.subtype_mk ?_ _
    unfold foldPoly
    fun_prop⟩

/-- The folded path along the real diameter of the closed unit disc is at the real number `2 *
foldPoly t - 1` at the time `t`. -/
@[simp]
theorem coe_foldedEdge (t : I) : (foldedEdge t : ℂ) = ((2 * foldPoly t - 1 : ℝ) : ℂ) :=
  rfl

/-- The folded path along the real diameter of the closed unit disc starts at `-1`. -/
theorem foldedEdge_zero : foldedEdge 0 = negOne :=
  Subtype.ext (by simp [foldPoly])

/-- The folded path along the real diameter of the closed unit disc ends at `1`. -/
theorem foldedEdge_one : foldedEdge 1 = one :=
  Subtype.ext (by simp [foldPoly]; norm_num)

/-- The point of the unit interval at time `3 / 4`. -/
def threeQuarters : I :=
  ⟨3 / 4, by norm_num, by norm_num⟩

/-- The time `3 / 4` of the unit interval is not `0`. -/
theorem threeQuarters_ne_zero : threeQuarters ≠ 0 := fun h => by
  have h1 : (3 / 4 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at h1

/-- The time `3 / 4` of the unit interval is not `1`. -/
theorem threeQuarters_ne_one : threeQuarters ≠ 1 := fun h => by
  have h1 : (3 / 4 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at h1

/-- The folded path is at `-1` again at the time `3 / 4`. -/
theorem foldedEdge_threeQuarters : foldedEdge threeQuarters = negOne :=
  Subtype.ext (by simp [foldPoly, threeQuarters]; norm_num)

/-- Both ends of the folded path are ends of the diameter. -/
theorem foldedEdge_end_mem (p : Unit × Bool) :
    foldedEdge (cond p.2 1 0) ∈ diameterVertices := by
  rw [mem_diameterVertices]
  obtain ⟨_, b⟩ := p
  cases b
  · exact Or.inl foldedEdge_zero
  · exact Or.inr foldedEdge_one

/-- One end of the folded path lies at `-1`. -/
theorem ncard_foldedEdge_end_negOne :
    {p : Unit × Bool | foldedEdge (cond p.2 1 0) = negOne}.ncard = 1 := by
  have h : {p : Unit × Bool | foldedEdge (cond p.2 1 0) = negOne} = {((), false)} := by
    ext ⟨_, b⟩
    cases b
    · simp [foldedEdge_zero]
    · simpa [foldedEdge_one] using one_ne_negOne
  rw [h, Set.ncard_singleton]

/-- One end of the folded path lies at `1`. -/
theorem ncard_foldedEdge_end_one :
    {p : Unit × Bool | foldedEdge (cond p.2 1 0) = one}.ncard = 1 := by
  have h : {p : Unit × Bool | foldedEdge (cond p.2 1 0) = one} = {((), true)} := by
    ext ⟨_, b⟩
    cases b
    · simpa [foldedEdge_zero] using one_ne_negOne.symm
    · simp [foldedEdge_one]
  rw [h, Set.ncard_singleton]

/-- The folded path covers the diameter. -/
theorem range_diameterEdge_subset_range_foldedEdge :
    Set.range diameterEdge ⊆ Set.range foldedEdge := by
  rintro _ ⟨s, rfl⟩
  have hcont : Continuous fun t : I => 2 * foldPoly t - 1 := by
    unfold foldPoly
    fun_prop
  have hmem : 2 * (s : ℝ) - 1 ∈ Set.Icc (2 * foldPoly ((0 : I) : ℝ) - 1)
      (2 * foldPoly ((1 : I) : ℝ) - 1) := by
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rw [h0, h1]
    unfold foldPoly
    constructor <;> norm_num <;> linarith [s.2.1, s.2.2]
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hcont hmem
  have ht' : 2 * foldPoly t - 1 = 2 * (s : ℝ) - 1 := ht
  exact ⟨t, Subtype.ext (by rw [coe_foldedEdge, coe_diameterEdge, ht'])⟩

/-- The real part of a point of the closed unit disc lies on the folded path. -/
theorem reRetract_mem_folded (z : Disc) :
    reRetract z ∈ (↑diameterVertices ∪ ⋃ _ : Unit, Set.range foldedEdge : Set Disc) := by
  rcases reRetract_mem_diameter z with h | h
  · exact Or.inl h
  · obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
    exact Or.inr (Set.mem_iUnion.2 ⟨(), range_diameterEdge_subset_range_foldedEdge h⟩)

/-- The retraction by the real part fixes the points of the folded path. -/
theorem reRetract_eq_self_of_mem_folded {z : Disc}
    (hz : z ∈ (↑diameterVertices ∪ ⋃ _ : Unit, Set.range foldedEdge : Set Disc)) :
    reRetract z = z := by
  rcases hz with h | h
  · exact reRetract_eq_self_of_mem_diameter (Or.inl h)
  · obtain ⟨_, t, rfl⟩ := Set.mem_iUnion.1 h
    exact Subtype.ext (by simp)

end Disc

end FockGoncharov

end
