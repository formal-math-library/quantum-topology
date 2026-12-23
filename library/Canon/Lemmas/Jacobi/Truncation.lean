import Canon.Jacobi.Truncation

/-!
# The grading of the algebra of trivalent graphs and its truncations

Lemmas on the parts of the space of diagrams with a given number of trivalent vertices, the
projections onto them, and the truncated algebras: the projection onto a part is the identity on
it and kills the other parts, the ideal of the graphs with more than `d` vertices is their linear
span, an element vanishes in the truncation exactly when its parts with at most `d` vertices
vanish, and the class of an element whose part without vertices is invertible and whose other
parts have more than `d / 2` vertices is invertible; the product of two classes of this form.
-/

noncomputable section

namespace Jacobi.Space

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L]

/-- The number of trivalent vertices is a grading of the algebra of trivalent graphs too: it is
additive under the disjoint union, and the empty graph has no vertices. -/
instance trivalentPart.gradedMonoid : SetLike.GradedMonoid (trivalentPart R Empty) where
  one_mem := one_mem_trivalentPart R
  mul_mem _ _ _ _ hx hy := mul_mem_trivalentPart R hx hy

/-- The projection onto the part with `d` vertices is the identity on that part. -/
theorem vertexProj_of_mem (d : ℕ) {x : Space R L} (hx : x ∈ trivalentPart R L d) :
    vertexProj R L d x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [vertexProj_of, if_pos rfl]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, hx]

/-- The projection onto the part with `d` vertices kills the part with `e ≠ d` vertices. -/
theorem vertexProj_of_mem_ne {d e : ℕ} (hde : e ≠ d) {x : Space R L}
    (hx : x ∈ trivalentPart R L e) : vertexProj R L d x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [vertexProj_of, if_neg hde]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The projection onto the part with `d` vertices takes its values in that part. -/
theorem vertexProj_mem (d : ℕ) (x : Space R L) : vertexProj R L d x ∈ trivalentPart R L d := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero]; exact zero_mem _
  | hof n D =>
    rw [vertexProj_of]
    split_ifs with h
    · subst h
      exact of_mem_trivalentPart R n D
    · exact zero_mem _
  | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
  | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- An element is the sum of its parts: the difference between an element and the sum of its
projections onto the parts with at most `d` vertices is a combination of graphs with more than
`d` vertices. -/
theorem sub_sum_vertexProj_mem (d : ℕ) (x : Space R L) :
    x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j x ∈
      Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) L, y = Space.of R n D} := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    by_cases hn : n ≤ d
    · have : ∑ j ∈ Finset.range (d + 1), vertexProj R L j (Space.of R n D) = Space.of R n D := by
        rw [Finset.sum_eq_single n]
        · rw [vertexProj_of, if_pos rfl]
        · intro j _ hj
          rw [vertexProj_of, if_neg (Ne.symm hj)]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [this, sub_self]
      exact zero_mem _
    · have : ∑ j ∈ Finset.range (d + 1), vertexProj R L j (Space.of R n D) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [vertexProj_of, if_neg (by have := Finset.mem_range.mp hj; omega)]
      rw [this, sub_zero]
      exact Submodule.subset_span ⟨n, by omega, D, rfl⟩
  | hadd x y hx hy =>
    have : x + y - ∑ j ∈ Finset.range (d + 1), vertexProj R L j (x + y) =
        (x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j x) +
          (y - ∑ j ∈ Finset.range (d + 1), vertexProj R L j y) := by
      simp only [map_add, Finset.sum_add_distrib]
      abel
    rw [this]
    exact add_mem hx hy
  | hsmul r x hx =>
    have : r • x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j (r • x) =
        r • (x - ∑ j ∈ Finset.range (d + 1), vertexProj R L j x) := by
      simp only [map_smul, smul_sub, Finset.smul_sum]
    rw [this]
    exact Submodule.smul_mem _ r hx

/-- A multiple of a graph with more than `d` vertices is a combination of graphs with more than
`d` vertices. -/
theorem mul_of_mem_span (d : ℕ) (x : Space R Empty) {n : ℕ} (hn : d < n)
    (D : Diagram (Fin n) Empty) :
    x * Space.of R n D ∈
      Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D} := by
  induction x using Space.induction_on with
  | h0 => rw [zero_mul]; exact zero_mem _
  | hof m E =>
    rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := R) n D, cls_mul_cls]
    refine Submodule.subset_span ⟨Fintype.card (Fin m ⊕ Fin n), ?_, _, rfl⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  | hadd x y hx hy => rw [add_mul]; exact add_mem hx hy
  | hsmul r x hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- A multiple of a combination of graphs with more than `d` vertices is such a combination. -/
theorem mul_mem_span (d : ℕ) (a : Space R Empty) {y : Space R Empty}
    (hy : y ∈ Submodule.span R
      {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D}) :
    a * y ∈ Submodule.span R
      {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D} := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, hn, D, rfl⟩ := hz
    exact mul_of_mem_span R d a hn D
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- The ideal generated by the graphs with more than `d` trivalent vertices is their linear
span. -/
theorem mem_vertexGT_iff (d : ℕ) (x : Space R Empty) :
    x ∈ vertexGT R d ↔
      x ∈ Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) Empty, y = Space.of R n D} := by
  constructor
  · intro hx
    unfold vertexGT at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul]
      exact mul_mem_span R d a hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy =>
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hy

/-- The projections onto the parts with at most `d` vertices kill the combinations of graphs with
more than `d` vertices. -/
theorem vertexProj_of_mem_span {d j : ℕ} (hj : j ≤ d) {x : Space R L}
    (hx : x ∈ Submodule.span R {y | ∃ n, d < n ∧ ∃ D : Diagram (Fin n) L, y = Space.of R n D}) :
    vertexProj R L j x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, hn, D, rfl⟩ := hy
    rw [vertexProj_of, if_neg (by omega)]
  | zero => rw [map_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul r y _ hy => rw [map_smul, hy, smul_zero]

/-- An element vanishes in the truncated algebra `A(∅)/D_{>n}` exactly when its parts with at
most `2 * n` trivalent vertices vanish. -/
theorem Truncated.mk_eq_zero_iff (n : ℕ) (x : Space R Empty) :
    Truncated.mk R n x = 0 ↔ ∀ j ≤ 2 * n, vertexProj R Empty j x = 0 := by
  have hmk : Truncated.mk R n x = 0 ↔ x ∈ vertexGT R (2 * n) := Ideal.Quotient.eq_zero_iff_mem
  rw [hmk, mem_vertexGT_iff]
  constructor
  · intro hx j hj
    exact vertexProj_of_mem_span R hj hx
  · intro h
    have hs := sub_sum_vertexProj_mem R (2 * n) x
    have h0 : ∑ j ∈ Finset.range (2 * n + 1), vertexProj R Empty j x = 0 :=
      Finset.sum_eq_zero fun j hj => h j (by have := Finset.mem_range.mp hj; omega)
    rwa [h0, sub_zero] at hs

/-- Two elements with the same class in the truncated algebra `A(∅)/D_{>n}` have the same parts
with at most `2 * n` trivalent vertices. -/
theorem Truncated.vertexProj_eq_of_mk_eq {n j : ℕ} (hj : j ≤ 2 * n) {x y : Space R Empty}
    (h : Truncated.mk R n x = Truncated.mk R n y) :
    vertexProj R Empty j x = vertexProj R Empty j y := by
  have h0 : Truncated.mk R n (x - y) = 0 := by rw [map_sub, h, sub_self]
  have h1 := (Truncated.mk_eq_zero_iff R n (x - y)).1 h0 j hj
  rwa [map_sub, sub_eq_zero] at h1

/-- The class of an element of a part with more than `2 * n` vertices vanishes in the truncation
`A(∅)/D_{>n}`. -/
theorem Truncated.mk_eq_zero_of_mem {n e : ℕ} (hde : 2 * n < e) {x : Space R Empty}
    (hx : x ∈ trivalentPart R Empty e) : Truncated.mk R n x = 0 := by
  rw [Truncated.mk_eq_zero_iff]
  intro j hj
  exact vertexProj_of_mem_ne R (by omega) hx

/-- In the truncation `A(∅)/D_{>n}` the class of `c + m` is invertible when `c` is a scalar of
square one and `m` lies in a part with more than `n` vertices: its inverse is the class of
`c - m`. -/
theorem Truncated.mk_add_mul_mk_sub {n e : ℕ} (hde : 2 * n < e + e) {c : R} (hc : c * c = 1)
    {m : Space R Empty} (hm : m ∈ trivalentPart R Empty e) :
    Truncated.mk R n (c • 1 + m) * Truncated.mk R n (c • 1 - m) = 1 := by
  rw [← map_mul]
  have h : (c • (1 : Space R Empty) + m) * (c • 1 - m) = 1 - m * m := by
    have hcc : (c • (1 : Space R Empty)) * (c • 1) = 1 := by
      rw [smul_mul_smul_comm, hc, one_mul, one_smul]
    calc (c • (1 : Space R Empty) + m) * (c • 1 - m)
        = (c • (1 : Space R Empty)) * (c • 1) - m * m := by ring
      _ = 1 - m * m := by rw [hcc]
  rw [h, map_sub, map_one, Truncated.mk_eq_zero_of_mem R hde (mul_mem_trivalentPart R hm hm),
    sub_zero]

/-- In the truncation `A(∅)/D_{>n}` the class of `c + m` is invertible when `c` is a scalar of
square one and `m` lies in a part with more than `n` vertices. -/
theorem Truncated.isUnit_mk_add {n e : ℕ} (hde : 2 * n < e + e) {c : R} (hc : c * c = 1)
    {m : Space R Empty} (hm : m ∈ trivalentPart R Empty e) :
    IsUnit (Truncated.mk R n (c • 1 + m)) :=
  IsUnit.of_mul_eq_one _ (Truncated.mk_add_mul_mk_sub R hde hc hm)

/-- In the truncation `A(∅)/D_{>n}`, the product of the classes of `a + m` and `b + m'`, for
scalars `a` and `b` and elements `m` and `m'` of a part with more than `n` vertices, is the
class of `ab + (a m' + b m)`: the product `m m'` has more than `2 * n` vertices. -/
theorem Truncated.mk_add_mul_mk_add {n e : ℕ} (hde : 2 * n < e + e) (a b : R)
    {m m' : Space R Empty} (hm : m ∈ trivalentPart R Empty e) (hm' : m' ∈ trivalentPart R Empty e) :
    Truncated.mk R n (a • 1 + m) * Truncated.mk R n (b • 1 + m')
      = Truncated.mk R n ((a * b) • 1 + (a • m' + b • m)) := by
  rw [← map_mul]
  have h : (a • (1 : Space R Empty) + m) * (b • 1 + m')
      = (a * b) • 1 + (a • m' + b • m) + m * m' := by
    have hab : (a • (1 : Space R Empty)) * (b • 1) = (a * b) • 1 := by
      rw [smul_mul_smul_comm, one_mul]
    calc (a • (1 : Space R Empty) + m) * (b • 1 + m')
        = (a • (1 : Space R Empty)) * (b • 1) + ((a • (1 : Space R Empty)) * m'
          + m * (b • (1 : Space R Empty))) + m * m' := by ring
      _ = (a * b) • 1 + (a • m' + b • m) + m * m' := by
        rw [hab, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  rw [h, map_add, Truncated.mk_eq_zero_of_mem R hde (mul_mem_trivalentPart R hm hm'), add_zero]

end Jacobi.Space

end
