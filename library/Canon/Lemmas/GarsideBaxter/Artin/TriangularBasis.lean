import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.OrderDual
import Mathlib.Tactic.Linarith

/-!
# Triangular bases with nonpositive upper part

Let `E` be a bilinear form and `g` a finite ordered family with `E (g j) (g i) = 0` for `i < j`,
positive values `E (g j) (g j)` and `E (g i) (g j) ≤ 0` for `i < j`. The coefficients of a vector
in such a family have the signs of its values against the family, so that no vector in the span
can precede the whole family. With a linear form `d` dividing the family into a positive, a zero
and a negative part, the sign hypothesis is needed only for pairs outside the zero part.

These are the linear-algebraic facts behind the lexicographic shellability of noncrossing
partition posets: for roots, `E` is the Euler form of a Coxeter element, the family is an
increasing factorisation and `d` is the defect.

## Main results

* `GarsideBaxter.TriangularBasis.eq_zero_of_apply_le`: no nonzero vector of the span precedes the
  family.
* `GarsideBaxter.TriangularBasis.mem_span_of_forall_lt`: with a linear form `d`, a vector
  preceding the family lies in the span of the zero part; `mem_span_of_forall_gt` is the dual.
* `GarsideBaxter.TriangularBasis.coeff_nonneg_of_key`: an increasing family in an ordered set of
  vectors is the simple system of that set in its span.
-/

namespace GarsideBaxter.TriangularBasis

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι] [LinearOrder ι]
  {E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {g : ι → V} {c : ι → ℝ}

/-- On a final segment `p` of a triangular family with nonpositive upper part, nonnegative values
`E (g j) a` give nonnegative coefficients of `a`. -/
theorem coeff_nonneg {p : ι → Prop} (hp : ∀ i j, p i → i < j → p j)
    (htri : ∀ i j, i < j → E (g j) (g i) = 0) (hdiag : ∀ j, p j → 0 < E (g j) (g j))
    (hneg : ∀ i j, p i → i < j → E (g i) (g j) ≤ 0)
    (ha : ∀ j, p j → 0 ≤ E (g j) (∑ i, c i • g i)) (j : ι) (hj : p j) : 0 ≤ c j := by
  induction j using (wellFounded_gt (α := ι)).induction with
  | _ j ih =>
    have hrest : ∑ i ∈ univ.erase j, c i * E (g j) (g i) ≤ 0 := by
      refine sum_nonpos fun i hi ↦ ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with hij | hji
      · rw [htri i j hij, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (ih i hji (hp j i hj hji)) (hneg j i hj hji)
    have hval : E (g j) (∑ i, c i • g i) =
        c j * E (g j) (g j) + ∑ i ∈ univ.erase j, c i * E (g j) (g i) := by
      rw [add_sum_erase univ (fun i ↦ c i * E (g j) (g i)) (mem_univ j)]
      simp [map_sum]
    have hmul : 0 ≤ c j * E (g j) (g j) := by linarith [ha j hj]
    exact nonneg_of_mul_nonneg_left hmul (hdiag j hj)

/-- On a final segment `p` of a triangular family with nonpositive upper part, nonpositive values
`E (g j) a` give nonpositive coefficients of `a`. -/
theorem coeff_nonpos {p : ι → Prop} (hp : ∀ i j, p i → i < j → p j)
    (htri : ∀ i j, i < j → E (g j) (g i) = 0) (hdiag : ∀ j, p j → 0 < E (g j) (g j))
    (hneg : ∀ i j, p i → i < j → E (g i) (g j) ≤ 0)
    (ha : ∀ j, p j → E (g j) (∑ i, c i • g i) ≤ 0) (j : ι) (hj : p j) : c j ≤ 0 := by
  refine neg_nonneg.1 (coeff_nonneg (c := -c) hp htri hdiag hneg (fun j hj ↦ ?_) j hj)
  simpa [sum_neg_distrib, neg_smul] using ha j hj

/-- On an initial segment `p` of a triangular family with nonpositive upper part, nonnegative
values `E a (g j)` give nonnegative coefficients of `a`. -/
theorem coeff_nonneg_of_left {p : ι → Prop} (hp : ∀ i j, p j → i < j → p i)
    (htri : ∀ i j, i < j → E (g j) (g i) = 0) (hdiag : ∀ j, p j → 0 < E (g j) (g j))
    (hneg : ∀ i j, p j → i < j → E (g i) (g j) ≤ 0)
    (ha : ∀ j, p j → 0 ≤ E (∑ i, c i • g i) (g j)) (j : ι) (hj : p j) : 0 ≤ c j :=
  coeff_nonneg (ι := ιᵒᵈ) (E := E.flip) (g := g ∘ OrderDual.ofDual) (c := c ∘ OrderDual.ofDual)
    (p := p ∘ OrderDual.ofDual) (fun _ _ hi hij ↦ hp _ _ hi hij) (fun i j hij ↦ htri j i hij)
    hdiag (fun i j hi hij ↦ hneg j i hi hij) ha (OrderDual.toDual j) hj

/-- On an initial segment `p` of a triangular family with nonpositive upper part, nonpositive
values `E a (g j)` give nonpositive coefficients of `a`. -/
theorem coeff_nonpos_of_left {p : ι → Prop} (hp : ∀ i j, p j → i < j → p i)
    (htri : ∀ i j, i < j → E (g j) (g i) = 0) (hdiag : ∀ j, p j → 0 < E (g j) (g j))
    (hneg : ∀ i j, p j → i < j → E (g i) (g j) ≤ 0)
    (ha : ∀ j, p j → E (∑ i, c i • g i) (g j) ≤ 0) (j : ι) (hj : p j) : c j ≤ 0 :=
  coeff_nonpos (ι := ιᵒᵈ) (E := E.flip) (g := g ∘ OrderDual.ofDual) (c := c ∘ OrderDual.ofDual)
    (p := p ∘ OrderDual.ofDual) (fun _ _ hi hij ↦ hp _ _ hi hij) (fun i j hij ↦ htri j i hij)
    hdiag (fun i j hi hij ↦ hneg j i hi hij) ha (OrderDual.toDual j) hj

/-- A vector of the span which precedes a triangular family with nonpositive upper part, in the
sense of the signs of both `E a (g j)` and `E (g j) a`, is zero. -/
theorem eq_zero_of_apply_le (htri : ∀ i j, i < j → E (g j) (g i) = 0)
    (hdiag : ∀ j, 0 < E (g j) (g j)) (hneg : ∀ i j, i < j → E (g i) (g j) ≤ 0) {a : V}
    (hmem : a ∈ Submodule.span ℝ (Set.range g)) (hle : ∀ j, E a (g j) ≤ 0)
    (hge : ∀ j, 0 ≤ E (g j) a) : a = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine sum_eq_zero fun j _ ↦ ?_
  have h₁ := coeff_nonneg (p := fun _ ↦ True) (fun _ _ _ _ ↦ trivial) htri (fun j _ ↦ hdiag j)
    (fun i j _ ↦ hneg i j) (fun j _ ↦ hge j) j trivial
  have h₂ := coeff_nonpos_of_left (p := fun _ ↦ True) (fun _ _ _ _ ↦ trivial) htri
    (fun j _ ↦ hdiag j) (fun i j _ ↦ hneg i j) (fun j _ ↦ hle j) j trivial
  rw [le_antisymm h₂ h₁, zero_smul]

/-- The form is nondegenerate on the span of a triangular family: a vector of the span with all
values `E (g j) a` zero is zero. -/
theorem eq_zero_of_apply_eq_zero (htri : ∀ i j, i < j → E (g j) (g i) = 0)
    (hdiag : ∀ j, 0 < E (g j) (g j)) {a : V} (hmem : a ∈ Submodule.span ℝ (Set.range g))
    (ha : ∀ j, E (g j) a = 0) : a = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  suffices h : ∀ j, c j = 0 by simp [h]
  intro j
  induction j using (wellFounded_gt (α := ι)).induction with
  | _ j ih =>
    have hj := ha j
    rw [map_sum, Finset.sum_eq_single j] at hj
    · simpa [(hdiag j).ne'] using hj
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · simp [htri i j h]
      · simp [ih i h]
    · simp

variable {d : V →ₗ[ℝ] ℝ}

/-- Let `g` be a triangular family, divided by the sign of `d` into a positive part, then a zero
part, then a negative part, with nonpositive upper part outside the zero part. A nonzero vector
of the span preceding the family has `d = 0` and lies in the span of the zero part. -/
theorem mem_span_of_forall_lt (htri : ∀ i j, i < j → E (g j) (g i) = 0)
    (hdiag : ∀ j, 0 < E (g j) (g j))
    (hdec : ∀ i j, i < j → (0 < d (g j) → 0 < d (g i)) ∧ (d (g i) < 0 → d (g j) < 0))
    (hneg : ∀ i j, i < j → ¬(d (g i) = 0 ∧ d (g j) = 0) → E (g i) (g j) ≤ 0) {a : V}
    (hmem : a ∈ Submodule.span ℝ (Set.range g)) (hne : a ≠ 0)
    (hlt : ∀ j, ¬(d a = 0 ∧ d (g j) = 0) → E a (g j) ≤ 0 ∧ 0 ≤ E (g j) a)
    (hfirst : ∀ j, (0 < d (g j) → 0 < d a) ∧ (d a < 0 → d (g j) < 0)) :
    d a = 0 ∧ a ∈ Submodule.span ℝ (g '' {j | d (g j) = 0}) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hI : ∀ j, d (g j) < 0 → 0 ≤ c j :=
    coeff_nonneg (p := fun j ↦ d (g j) < 0) (fun i j hi hij ↦ (hdec i j hij).2 hi) htri
      (fun j _ ↦ hdiag j) (fun i j hi hij ↦ hneg i j hij fun h ↦ hi.ne h.1)
      fun j hj ↦ (hlt j fun h ↦ hj.ne h.2).2
  have hd : d (∑ i, c i • g i) = ∑ i, c i * d (g i) := by simp [map_sum]
  rcases lt_trichotomy (d (∑ i, c i • g i)) 0 with ha | ha | ha
  · refine absurd (eq_zero_of_apply_le htri hdiag (fun i j hij ↦ ?_) hmem
      (fun j ↦ (hlt j fun h ↦ ha.ne h.1).1) fun j ↦ (hlt j fun h ↦ ha.ne h.1).2) hne
    exact hneg i j hij fun h ↦ ((hfirst i).2 ha).ne h.1
  · have hle : ∀ j, d (g j) ≤ 0 := fun j ↦ not_lt.1 fun h ↦ ((hfirst j).1 h).ne' ha
    have hzero : ∀ j, c j * d (g j) = 0 := fun j ↦ by
      refine (sum_eq_zero_iff_of_nonpos (fun i _ ↦ ?_)).1 (hd.symm.trans ha) j (mem_univ j)
      rcases (hle i).lt_or_eq with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (hI i h) h.le
      · rw [h, mul_zero]
    refine ⟨ha, Submodule.sum_mem _ fun j _ ↦ ?_⟩
    rcases mul_eq_zero.1 (hzero j) with h | h
    · simp [h]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, h, rfl⟩)
  · have hP : ∀ j, 0 < d (g j) → c j ≤ 0 :=
      coeff_nonpos_of_left (p := fun j ↦ 0 < d (g j)) (fun i j hj hij ↦ (hdec i j hij).1 hj)
        htri (fun j _ ↦ hdiag j) (fun i j hj hij ↦ hneg i j hij fun h ↦ hj.ne' h.2)
        fun j _ ↦ (hlt j fun h ↦ ha.ne' h.1).1
    refine absurd (hd.trans_le (sum_nonpos fun j _ ↦ ?_)) ha.not_ge
    rcases lt_trichotomy (d (g j)) 0 with h | h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (hI j h) h.le
    · rw [h, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hP j h) h.le

/-- The dual of `mem_span_of_forall_lt`: a nonzero vector of the span following the family has
`d = 0` and lies in the span of the zero part. -/
theorem mem_span_of_forall_gt (htri : ∀ i j, i < j → E (g j) (g i) = 0)
    (hdiag : ∀ j, 0 < E (g j) (g j))
    (hdec : ∀ i j, i < j → (0 < d (g j) → 0 < d (g i)) ∧ (d (g i) < 0 → d (g j) < 0))
    (hneg : ∀ i j, i < j → ¬(d (g i) = 0 ∧ d (g j) = 0) → E (g i) (g j) ≤ 0) {a : V}
    (hmem : a ∈ Submodule.span ℝ (Set.range g)) (hne : a ≠ 0)
    (hgt : ∀ j, ¬(d a = 0 ∧ d (g j) = 0) → E (g j) a ≤ 0 ∧ 0 ≤ E a (g j))
    (hlast : ∀ j, (0 < d a → 0 < d (g j)) ∧ (d (g j) < 0 → d a < 0)) :
    d a = 0 ∧ a ∈ Submodule.span ℝ (g '' {j | d (g j) = 0}) := by
  have h := mem_span_of_forall_lt (ι := ιᵒᵈ) (E := E.flip) (g := g ∘ OrderDual.ofDual) (d := -d)
    (fun i j hij ↦ htri j i hij) hdiag ?_ (fun i j hij h ↦ hneg j i hij fun h' ↦ h ⟨?_, ?_⟩)
    (a := a) hmem hne
    (fun j hj ↦ hgt (OrderDual.ofDual j) ?_) ?_
  · refine ⟨neg_eq_zero.1 h.1, Submodule.span_mono ?_ h.2⟩
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨OrderDual.ofDual j, neg_eq_zero.1 hj, rfl⟩
  · intro i j hij
    simpa [and_comm] using hdec (OrderDual.ofDual j) (OrderDual.ofDual i) hij
  · exact neg_eq_zero.2 h'.2
  · exact neg_eq_zero.2 h'.1
  · simpa using hj
  · intro j
    simpa [and_comm] using hlast (OrderDual.ofDual j)

/-- A vector of `P` in the span of an increasing triangular family has nonnegative
coefficients. -/
theorem coeff_nonneg_of_key {α : Type*} [LinearOrder α] {P : Set V} {key : V → α}
    (hP : ∀ x ∈ P, ∀ y ∈ P, key x < key y → E x y ≤ 0 ∧ 0 ≤ E y x)
    (hinj : Set.InjOn key P) (hdiag : ∀ x ∈ P, 0 < E x x) (hg : ∀ i, g i ∈ P)
    (hinc : StrictMono (key ∘ g)) (htri : ∀ i j, i < j → E (g j) (g i) = 0) {c : ι → ℝ}
    (ha : ∑ i, c i • g i ∈ P) (j : ι) : 0 ≤ c j := by
  have hneg : ∀ i j, i < j → E (g i) (g j) ≤ 0 :=
    fun i j hij ↦ (hP _ (hg i) _ (hg j) (hinc hij)).1
  rcases lt_or_ge (key (∑ i, c i • g i)) (key (g j)) with h | h
  · exact coeff_nonneg (p := fun k ↦ key (∑ i, c i • g i) < key (g k))
      (fun i k hi hik ↦ hi.trans (hinc hik)) htri (fun k _ ↦ hdiag _ (hg k))
      (fun i k _ hik ↦ hneg i k hik) (fun k hk ↦ (hP _ ha _ (hg k) hk).2) j h
  · refine coeff_nonneg_of_left (p := fun k ↦ key (g k) ≤ key (∑ i, c i • g i))
      (fun i k hk hik ↦ (hinc hik).le.trans hk) htri (fun k _ ↦ hdiag _ (hg k))
      (fun i k _ hik ↦ hneg i k hik) (fun k hk ↦ ?_) j h
    rcases hk.lt_or_eq with hlt | heq
    · exact (hP _ (hg k) _ ha hlt).2
    · conv_rhs => arg 2; rw [hinj (hg k) ha heq]
      exact (hdiag _ ha).le

end GarsideBaxter.TriangularBasis
