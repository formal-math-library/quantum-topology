import Canon.Lemmas.LMO.PairCode
import Canon.Lemmas.LMO.Iota

/-!
# The maps `ι_1` and `ι_2` on the chord diagrams with two chords on one circle

The map `ι_1` sends the diagram of two crossing chords to `-1/3` times the theta graph and the
diagram of two chords side by side to `1/6` times the theta graph, by the values of the formula
on their codes (`Canon.Lemmas.LMO.TreeClosure`).

For `n = 2` a circle with four feet is replaced by `T_4^2`, the sum of the three ways of joining
the four feet in pairs by two edges, and the four legs are glued along the two chords. Each of
the three terms closes up to circles without vertices: two circles when the edges join the feet
of each chord, one circle otherwise. So `ι_2` sends both diagrams with two chords on one circle
to `δ² + 2δ` times the empty graph, where `δ` is the value of a circle without vertices: to `8`
for `δ = -4`, the value of the relation `O_2` of the source.

More generally `ι_n` kills the chord diagrams with fewer than `n` chords for each circle. In the
truncation `A(∅)/D_{>n}` the class of the empty graph plus graphs with trivalent vertices is
invertible.
-/

noncomputable section

namespace LMO

open Jacobi ChordDiagram

open tree forest

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The map `ι_1` sends the diagram of two crossing chords on one circle to `-1/3` times the
theta graph. -/
theorem iota_one_cross (δ : R) :
    iota.withLoop R δ 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
      algebraMap ℚ R (-1 / 3) • Diagram.theta.cls R := by
  rw [iota_of R δ 1 1 _]
  have hc : (OnCircles.mk ![[0, 1, 0, 1]] (by decide) : OnCircles 1).1 = {![[0, 1, 0, 1]]} := by
    change codes ![[0, 1, 0, 1]] = _
    decide
  unfold iota.value
  rw [hc, Finset.card_singleton, Finset.sum_singleton, iota.code_cross]
  simp

/-- The map `ι_1` sends the diagram of two chords side by side on one circle to `1/6` times the
theta graph. -/
theorem iota_one_side (δ : R) :
    iota.withLoop R δ 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) =
      algebraMap ℚ R (1 / 6) • Diagram.theta.cls R := by
  rw [iota_of R δ 1 1 _]
  have hc : (OnCircles.mk ![[0, 0, 1, 1]] (by decide) : OnCircles 1).1 =
      {![[0, 0, 2, 2]], ![[0, 1, 1, 0]]} := by
    change codes ![[0, 0, 1, 1]] = _
    decide
  unfold iota.value
  rw [hc, Finset.card_pair (by decide), Finset.sum_pair (by decide), iota.code_side,
    iota.code_nest, ← add_smul, smul_smul, ← map_add, ← map_mul]
  norm_num

/-- The map `ι_2` sends the diagram of two chords side by side on one circle to `δ² + 2δ` times
the empty graph. -/
theorem iota_two_side (δ : R) :
    iota.withLoop R δ 2 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide))) =
      (δ ^ 2 + 2 * δ) • 1 := by
  rw [iota_of_mk, iota.code_two_side]

/-- The map `ι_2` sends the diagram of two crossing chords on one circle to `δ² + 2δ` times the
empty graph. -/
theorem iota_two_cross (δ : R) :
    iota.withLoop R δ 2 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) =
      (δ ^ 2 + 2 * δ) • 1 := by
  rw [iota_of_mk, iota.code_two_cross]

/-- The map `ι_n` kills the chord diagrams on `k` circles with fewer than `nk` chords: one of
the circles has fewer than `2n` feet, and is replaced by zero. -/
theorem iota_eq_zero_of_mem_degree_lt (δ : R) (n k : ℕ) {d : ℕ} (hd : d < n * k)
    {x : ChordDiagram.Space R k} (hx : x ∈ ChordDiagram.Space.degree R k d) :
    iota.withLoop R δ n k x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [iota_of]
    unfold iota.value
    rw [Finset.sum_eq_zero, smul_zero]
    intro w hw
    refine iota.code_eq_zero_of_lt R δ n w ?_
    rw [length_of_mem_codes D hw, show D.order = d from hD, Nat.mul_assoc]
    omega
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- There are two chord diagrams with two chords on one circle: the chords lie side by side or
they cross. -/
theorem ofOrder_one_two : ∀ D ∈ OnCircles.ofOrder 1 2,
    D = OnCircles.mk ![[0, 0, 1, 1]] (by decide) ∨
      D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) := by
  decide

/-- The map `ι_2` sends every combination of chord diagrams with two chords on one circle to a
multiple of `δ² + 2δ` times the empty graph. -/
theorem iota_two_of_mem_degree_two (δ : R) {x : ChordDiagram.Space R 1}
    (hx : x ∈ ChordDiagram.Space.degree R 1 2) :
    ∃ c : R, iota.withLoop R δ 2 1 x = ((δ ^ 2 + 2 * δ) * c) • 1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rcases ofOrder_one_two D (OnCircles.mem_ofOrder.mpr hD) with rfl | rfl
    · exact ⟨1, by rw [iota_two_side, mul_one]⟩
    · exact ⟨1, by rw [iota_two_cross, mul_one]⟩
  | zero => exact ⟨0, by rw [map_zero, mul_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [map_add, hc, hc', ← add_smul, mul_add]⟩
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨r * c, by rw [map_smul, hc, smul_smul, mul_left_comm]⟩

/-- The image under `ι_2` of the terms of degree at most four of a series of chord diagrams on
one circle whose term of degree two is `a` times the diagram of two chords side by side plus `b`
times the diagram of two crossing chords: it is `(δ² + 2δ)(a + b)` times the empty graph plus
graphs with two and with four trivalent vertices. -/
theorem iota_two_sum (δ : R) (z : ChordDiagram.Space.Completed R 1) (a b : R)
    (h2 : (z 2 : ChordDiagram.Space R 1) =
      a • ChordDiagram.Space.of R (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) +
        b • ChordDiagram.Space.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    ∃ m₂ ∈ Space.trivalentPart R Empty 2, ∃ m₄ ∈ Space.trivalentPart R Empty 4,
      ∑ d ∈ Finset.range 5, iota.withLoop R δ 2 1 (z d) =
        ((δ ^ 2 + 2 * δ) * (a + b)) • 1 + (m₂ + m₄) := by
  have h3 : iota.withLoop R δ 2 1 (z 3) ∈ Space.trivalentPart R Empty (2 * 3 - 2 * 2 * 1) :=
    iota_mem_trivalentPart R δ 2 1 (z 3).2
  have h4 : iota.withLoop R δ 2 1 (z 4) ∈ Space.trivalentPart R Empty (2 * 4 - 2 * 2 * 1) :=
    iota_mem_trivalentPart R δ 2 1 (z 4).2
  refine ⟨iota.withLoop R δ 2 1 (z 3), h3, iota.withLoop R δ 2 1 (z 4), h4, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_lt R δ 2 1 (by norm_num) (z 0).2,
    iota_eq_zero_of_mem_degree_lt R δ 2 1 (by norm_num) (z 1).2, h2, map_add, map_smul,
    map_smul, iota_two_side, iota_two_cross, smul_smul, smul_smul, ← add_smul, zero_add,
    zero_add, add_assoc]
  congr 2
  ring

end LMO

namespace Jacobi.Space

variable (R : Type*) [CommRing R]

/-- In the truncation `A(∅)/D_{>n}` the class of an element of a part with a positive number of
trivalent vertices is nilpotent. -/
theorem Truncated.isNilpotent_mk {n e : ℕ} (he : 0 < e) {m : Space R Empty}
    (hm : m ∈ trivalentPart R Empty e) : IsNilpotent (Truncated.mk R n m) := by
  refine ⟨2 * n + 1, ?_⟩
  rw [← map_pow]
  refine Truncated.mk_eq_zero_of_mem R (e := (2 * n + 1) • e) ?_ (SetLike.pow_mem_graded _ hm)
  rw [smul_eq_mul]
  nlinarith

/-- In the truncation `A(∅)/D_{>n}` the class of the empty graph plus two elements of parts with
positive numbers of trivalent vertices is invertible. -/
theorem Truncated.isUnit_mk_one_add {n e e' : ℕ} (he : 0 < e) (he' : 0 < e')
    {m m' : Space R Empty} (hm : m ∈ trivalentPart R Empty e)
    (hm' : m' ∈ trivalentPart R Empty e') :
    IsUnit (Truncated.mk R n (1 + (m + m'))) := by
  rw [map_add, map_one, map_add]
  exact (Commute.isNilpotent_add (Commute.all _ _) (Truncated.isNilpotent_mk R he hm)
    (Truncated.isNilpotent_mk R he' hm')).isUnit_one_add

end Jacobi.Space

end
