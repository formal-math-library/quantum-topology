/-
The leading part of an element of a module, for a family of submodules indexed by a linear order.
-/
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Leading parts

Let `G` be a family of submodules of a module `M`, indexed by a linear order.  An element `y` is
a *leading part* of `x` when `y` is not zero, `y` lies in some `G k`, and `x - y` lies in the sum
of the `G m` with `m < k`: so `x` is `y` plus terms of lower index.

When the family comes with projections, linear maps `π k` that fix `G k` and kill the other
`G m`, an element has at most one leading part; when moreover the `G m` span `M`, every non-zero
element has exactly one, the value at it of the projection of the largest index at which it
does not vanish.

## Main definitions and statements

* `Submodule.IsLeadingPart G x y`: `y` is a leading part of `x`.
* `Submodule.iSupIndep_of_proj`: a family with projections is independent.
* `Submodule.IsLeadingPart.unique`, `Submodule.exists_isLeadingPart`,
  `Submodule.existsUnique_isLeadingPart`, `Submodule.not_isLeadingPart_zero`: uniqueness and
  existence.
* `Submodule.isLeadingPart_iff_proj`: the leading part through the projections.
* `Submodule.isLeadingPart_sum`: the leading part of a sum of elements of the `G m`, when the
  terms of the largest index do not cancel.
* `Submodule.IsLeadingPart.mul`: in an algebra with `G k * G k' ⊆ G (k + k')`, the product of
  two leading parts is the leading part of the product when it is not zero.
-/

namespace Submodule

variable {R M ι : Type*} [Semiring R] [AddCommGroup M] [Module R M] [LinearOrder ι]

/-- The element `y` is a *leading part* of the element `x` for the family `G` of submodules:
`y` is not zero, it lies in `G k` for some index `k`, and `x - y` lies in the sum of the
submodules `G m` with `m < k`. -/
def IsLeadingPart (G : ι → Submodule R M) (x y : M) : Prop :=
  y ≠ 0 ∧ ∃ k, y ∈ G k ∧ x - y ∈ ⨆ m : {m // m < k}, G m

variable (G : ι → Submodule R M)

/-- A non-zero element of `G k` is its own leading part. -/
theorem isLeadingPart_self {k : ι} {y : M} (hy : y ∈ G k) (h0 : y ≠ 0) : IsLeadingPart G y y :=
  ⟨h0, k, hy, by rw [sub_self]; exact zero_mem _⟩

/-- A non-zero element of `G k` is the leading part of its sum with an element of the sum of the
`G m`, `m < k`. -/
theorem isLeadingPart_add {k : ι} {y z : M} (hy : y ∈ G k) (h0 : y ≠ 0)
    (hz : z ∈ ⨆ m : {m // m < k}, G m) : IsLeadingPart G (y + z) y :=
  ⟨h0, k, hy, by rw [add_sub_cancel_left]; exact hz⟩

/-- **The leading part of a sum.**  Let `x` be a finite sum of elements `g j` of the submodules
`G (d j)`, with all indices `d j` at most `k`.  If the sum of the terms of index `k` is not zero,
it is a leading part of `x`. -/
theorem isLeadingPart_sum {α : Type*} (s : Finset α) (g : α → M) (d : α → ι) (k : ι)
    (hg : ∀ j ∈ s, g j ∈ G (d j)) (hk : ∀ j ∈ s, d j ≤ k)
    (hne : ∑ j ∈ s with d j = k, g j ≠ 0) :
    IsLeadingPart G (∑ j ∈ s, g j) (∑ j ∈ s with d j = k, g j) := by
  refine ⟨hne, k, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact hj.2 ▸ hg j hj.1
  · rw [← Finset.sum_filter_add_sum_filter_not s (fun j => d j = k) g, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact Submodule.mem_iSup_of_mem (⟨d j, lt_of_le_of_ne (hk j hj.1) hj.2⟩ : {m // m < k})
      (hg j hj.1)

/-- A multiple of a leading part is a leading part of the multiple, when it is not zero. -/
theorem IsLeadingPart.smul {x y : M} (h : IsLeadingPart G x y) (c : R) (hc : c • y ≠ 0) :
    IsLeadingPart G (c • x) (c • y) := by
  obtain ⟨-, k, hy, hxy⟩ := h
  exact ⟨hc, k, Submodule.smul_mem _ c hy, by
    rw [← smul_sub]; exact Submodule.smul_mem _ c hxy⟩

section Proj

variable (π : ι → M →ₗ[R] M)

include π in
/-- A projection of index at least `k` that kills the `G m` with `m ≠ j` kills the sum of the
`G m` with `m < k`. -/
theorem proj_eq_zero_of_mem_iSup_lt (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) {k j : ι}
    (hkj : k ≤ j) {z : M} (hz : z ∈ ⨆ m : {m // m < k}, G m) : π j z = 0 := by
  refine Submodule.iSup_induction (fun m : {m // m < k} => G m) (motive := fun z => π j z = 0)
    hz (fun m y hy => hkill j m (ne_of_lt (lt_of_lt_of_le m.2 hkj)) y hy) (map_zero _)
    fun u v hu hv => ?_
  rw [map_add, hu, hv, add_zero]

include π in
/-- If `y` lies in `G k` and `x - y` in the sum of the `G m` with `m < k`, then `y` is the value
at `x` of the projection of index `k`, and the projections of larger index vanish at `x`. -/
theorem proj_eq_of_sub_mem (hfix : ∀ k, ∀ y ∈ G k, π k y = y)
    (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) {k : ι} {x y : M} (hy : y ∈ G k)
    (hxy : x - y ∈ ⨆ m : {m // m < k}, G m) : π k x = y ∧ ∀ j, k < j → π j x = 0 := by
  have hx : ∀ j, π j x = π j y + π j (x - y) := fun j => by
    rw [← map_add, add_sub_cancel]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hx, hfix k y hy, proj_eq_zero_of_mem_iSup_lt G π hkill le_rfl hxy, add_zero]
  · rw [hx, hkill j k (ne_of_lt hj) y hy, proj_eq_zero_of_mem_iSup_lt G π hkill hj.le hxy,
      add_zero]

include π in
/-- A family of submodules with projections that fix `G k` and kill the other `G m` is
independent: its sum is direct. -/
theorem iSupIndep_of_proj (hfix : ∀ k, ∀ y ∈ G k, π k y = y)
    (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) : iSupIndep G := by
  intro k
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h2 : π k x = 0 := by
    refine Submodule.iSup_induction (fun m => ⨆ (_ : m ≠ k), G m) (motive := fun z => π k z = 0)
      hx' (fun m y hy => ?_) (map_zero _) fun u v hu hv => ?_
    · by_cases hmk : m = k
      · rw [iSup_neg (not_not.2 hmk), Submodule.mem_bot] at hy
        rw [hy, map_zero]
      · rw [iSup_pos hmk] at hy
        exact hkill k m hmk y hy
    · rw [map_add, hu, hv, add_zero]
  exact (hfix k x hx).symm.trans h2

include π in
/-- **An element has at most one leading part**, for a family of submodules with projections
that fix `G k` and kill the other `G m`. -/
theorem IsLeadingPart.unique (hfix : ∀ k, ∀ y ∈ G k, π k y = y)
    (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) {x y y' : M} (h : IsLeadingPart G x y)
    (h' : IsLeadingPart G x y') : y = y' := by
  obtain ⟨h0, k, hy, hxy⟩ := h
  obtain ⟨h0', k', hy', hxy'⟩ := h'
  obtain ⟨h1, h2⟩ := proj_eq_of_sub_mem G π hfix hkill hy hxy
  obtain ⟨h1', h2'⟩ := proj_eq_of_sub_mem G π hfix hkill hy' hxy'
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact absurd (h1'.symm.trans (h2 k' hlt)) h0'
  · exact h1.symm.trans h1'
  · exact absurd (h1.symm.trans (h2' k hlt)) h0

include π in
/-- Zero has no leading part. -/
theorem not_isLeadingPart_zero (hfix : ∀ k, ∀ y ∈ G k, π k y = y)
    (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) (y : M) : ¬ IsLeadingPart G 0 y := by
  rintro ⟨h0, k, hy, hxy⟩
  exact h0 ((proj_eq_of_sub_mem G π hfix hkill hy hxy).1.symm.trans (map_zero _))

/-- **Every non-zero element has a leading part**, when the submodules `G m` span the
module. -/
theorem exists_isLeadingPart (htop : ∀ x, x ∈ ⨆ m, G m) {x : M} (hx : x ≠ 0) :
    ∃ y, IsLeadingPart G x y := by
  classical
  obtain ⟨s, hs⟩ := Submodule.exists_finset_of_mem_iSup G (htop x)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum G x).1 hs
  set s' : Finset ι := s.filter fun i => (μ i : M) ≠ 0 with hs'
  have hsum : ∑ i ∈ s', (μ i : M) = x := by
    rw [← hμ, hs', Finset.sum_filter_ne_zero]
  have hne : s'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    exact hx hsum.symm
  have hk : s'.max' hne ∈ s' := Finset.max'_mem s' hne
  refine ⟨(μ (s'.max' hne) : M), (Finset.mem_filter.1 hk).2, s'.max' hne, (μ _).2, ?_⟩
  rw [← hsum, ← Finset.add_sum_erase s' (fun i => (μ i : M)) hk, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_erase] at hi
  exact Submodule.mem_iSup_of_mem
    (⟨i, lt_of_le_of_ne (Finset.le_max' s' i hi.2) hi.1⟩ : {m // m < s'.max' hne}) (μ i).2

include π in
/-- **Every non-zero element has exactly one leading part**, for a family of submodules that
span the module, with projections that fix `G k` and kill the other `G m`. -/
theorem existsUnique_isLeadingPart (hfix : ∀ k, ∀ y ∈ G k, π k y = y)
    (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) (htop : ∀ x, x ∈ ⨆ m, G m) {x : M}
    (hx : x ≠ 0) : ∃! y, IsLeadingPart G x y := by
  obtain ⟨y, hy⟩ := exists_isLeadingPart G htop hx
  exact ⟨y, hy, fun y' hy' => IsLeadingPart.unique G π hfix hkill hy' hy⟩

include π in
/-- **The leading part through the projections.**  The element `y` is the leading part of `x`
exactly when it is not zero and it is the value at `x` of a projection such that all projections
of larger index vanish at `x`: the component of `x` of the largest index at which `x` has a
non-zero component. -/
theorem isLeadingPart_iff_proj (hfix : ∀ k, ∀ y ∈ G k, π k y = y)
    (hkill : ∀ k m, m ≠ k → ∀ y ∈ G m, π k y = 0) (htop : ∀ x, x ∈ ⨆ m, G m) {x y : M} :
    IsLeadingPart G x y ↔ y ≠ 0 ∧ ∃ k, π k x = y ∧ ∀ j, k < j → π j x = 0 := by
  constructor
  · rintro ⟨h0, k, hy, hxy⟩
    exact ⟨h0, k, proj_eq_of_sub_mem G π hfix hkill hy hxy⟩
  · rintro ⟨h0, k, h1, h2⟩
    have hx : x ≠ 0 := by
      rintro rfl
      exact h0 (h1.symm.trans (map_zero _))
    obtain ⟨y', hy'⟩ := exists_isLeadingPart G htop hx
    obtain ⟨h0', k', hyk', hxy'⟩ := hy'
    obtain ⟨h1', h2'⟩ := proj_eq_of_sub_mem G π hfix hkill hyk' hxy'
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · exact absurd (h1'.symm.trans (h2 k' hlt)) h0'
    · rw [← h1, h1']
      exact ⟨h0', k, hyk', hxy'⟩
    · exact absurd (h1.symm.trans (h2' k hlt)) h0

end Proj

end Submodule

namespace Submodule

variable {R A ι : Type*} [CommSemiring R] [Ring A] [Algebra R A] [AddCommMonoid ι]
  [LinearOrder ι] [IsOrderedCancelAddMonoid ι] (G : ι → Submodule R A)

/-- The product of an element of the sum of the `G m`, `m < k`, with an element of `G k'` lies
in the sum of the `G m`, `m < k + k'`. -/
theorem mul_mem_iSup_lt_of_left (hmul : ∀ k k', ∀ a ∈ G k, ∀ b ∈ G k', a * b ∈ G (k + k'))
    {k k' : ι} {u b : A} (hu : u ∈ ⨆ m : {m // m < k}, G m) (hb : b ∈ G k') :
    u * b ∈ ⨆ m : {m // m < k + k'}, G m := by
  refine Submodule.iSup_induction (fun m : {m // m < k} => G m)
    (motive := fun u => u * b ∈ ⨆ m : {m // m < k + k'}, G m) hu (fun m a ha => ?_) ?_
    fun u v hu hv => ?_
  · exact Submodule.mem_iSup_of_mem
      (⟨m.1 + k', add_lt_add_left m.2 k'⟩ : {m // m < k + k'}) (hmul _ _ a ha b hb)
  · rw [zero_mul]
    exact zero_mem _
  · rw [add_mul]
    exact add_mem hu hv

/-- The product of an element of `G k` with an element of the sum of the `G m`, `m < k'`, lies
in the sum of the `G m`, `m < k + k'`. -/
theorem mul_mem_iSup_lt_of_right (hmul : ∀ k k', ∀ a ∈ G k, ∀ b ∈ G k', a * b ∈ G (k + k'))
    {k k' : ι} {a u : A} (ha : a ∈ G k) (hu : u ∈ ⨆ m : {m // m < k'}, G m) :
    a * u ∈ ⨆ m : {m // m < k + k'}, G m := by
  refine Submodule.iSup_induction (fun m : {m // m < k'} => G m)
    (motive := fun u => a * u ∈ ⨆ m : {m // m < k + k'}, G m) hu (fun m b hb => ?_) ?_
    fun u v hu hv => ?_
  · exact Submodule.mem_iSup_of_mem
      (⟨k + m.1, add_lt_add_right m.2 k⟩ : {m // m < k + k'}) (hmul _ _ a ha b hb)
  · rw [mul_zero]
    exact zero_mem _
  · rw [mul_add]
    exact add_mem hu hv

/-- The product of an element of the sum of the `G m`, `m < k`, with an element of the sum of
the `G m`, `m < k'`, lies in the sum of the `G m`, `m < k + k'`. -/
theorem mul_mem_iSup_lt (hmul : ∀ k k', ∀ a ∈ G k, ∀ b ∈ G k', a * b ∈ G (k + k'))
    {k k' : ι} {u v : A} (hu : u ∈ ⨆ m : {m // m < k}, G m)
    (hv : v ∈ ⨆ m : {m // m < k'}, G m) : u * v ∈ ⨆ m : {m // m < k + k'}, G m := by
  refine Submodule.iSup_induction (fun m : {m // m < k} => G m)
    (motive := fun u => u * v ∈ ⨆ m : {m // m < k + k'}, G m) hu (fun m a ha => ?_) ?_
    fun u w hu hw => ?_
  · have h1 := mul_mem_iSup_lt_of_right G hmul ha hv
    refine (iSup_le fun j : {j // j < m.1 + k'} => ?_ :
      (⨆ j : {j // j < m.1 + k'}, G j) ≤ ⨆ j : {j // j < k + k'}, G j) h1
    exact le_iSup (fun j : {j // j < k + k'} => G j)
      ⟨j.1, lt_trans j.2 (add_lt_add_left m.2 k')⟩
  · rw [zero_mul]
    exact zero_mem _
  · rw [add_mul]
    exact add_mem hu hw

/-- **Leading parts are multiplicative.**  In an algebra with a family of submodules such that
`G k * G k' ⊆ G (k + k')`, the product of a leading part of `x` and a leading part of `x'` is a
leading part of `x * x'`, when this product is not zero. -/
theorem IsLeadingPart.mul (hmul : ∀ k k', ∀ a ∈ G k, ∀ b ∈ G k', a * b ∈ G (k + k'))
    {x x' y y' : A} (h : IsLeadingPart G x y) (h' : IsLeadingPart G x' y') (hne : y * y' ≠ 0) :
    IsLeadingPart G (x * x') (y * y') := by
  obtain ⟨-, k, hy, hxy⟩ := h
  obtain ⟨-, k', hy', hxy'⟩ := h'
  refine ⟨hne, k + k', hmul _ _ y hy y' hy', ?_⟩
  have e : x * x' - y * y' = y * (x' - y') + (x - y) * y' + (x - y) * (x' - y') := by
    noncomm_ring
  rw [e]
  exact add_mem (add_mem (mul_mem_iSup_lt_of_right G hmul hy hxy')
    (mul_mem_iSup_lt_of_left G hmul hxy hy')) (mul_mem_iSup_lt G hmul hxy hxy')

end Submodule
