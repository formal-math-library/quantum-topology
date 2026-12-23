/-
Slopes that fit together round a pair of pants times a circle.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Slopes that fit together round a pair of pants times a circle

The group of the product of a pair of pants and a circle has a central element `h`, the fibre, and
elements `c 0`, `c 1`, `c 2` with product one, the boundary curves.  A slope on the `j`-th boundary
torus is a line in the real plane spanned by `c j` and `h`, given here by a functional that vanishes
on it: the number `t` stands for the functional with the values `t` at `c j` and `1` at `h`, and the
point at infinity for the one with the values `1` and `0`, whose line is the fibre.  We say which
triples of slopes fit together, with a sharper condition at the tori that are filled.

## Main definitions

* `HasUnitBound F t`: some multiple of the numbers `t` is bounded by integers with sum one, strictly
  in the places of `F`.
* `IsCoherent F s`: the slopes `s` fit together when the tori of `F` are filled along them.

## Main results

* `IsCoherent.mono`, `IsCoherent.comp_perm`: fewer filled tori, and a permutation of the tori.
* `isCoherent_univ_coe_iff_of_pos`: the condition for the sphere with three exceptional fibres.
-/

open scoped OnePoint

namespace FurtherProofs.GraphManifold

/-- Some positive multiple of the numbers `t j` is bounded by integers with sum one, strictly for
the `j` in `F`. -/
def HasUnitBound (F : Set (Fin 3)) (t : Fin 3 → ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ a : Fin 3 → ℤ, ∑ j, a j = 1 ∧
    ∀ j, m * t j ≤ a j ∧ (j ∈ F → m * t j < a j)

/-- The slopes `s` on the boundary tori of the product of a pair of pants and a circle **fit
together**, where the tori of `F` are filled along them: two of the slopes are the fibre, or none is
and, if their sum is positive, a multiple of them is bounded by integers with sum one, if it is
negative, a multiple of their negatives. -/
def IsCoherent (F : Set (Fin 3)) (s : Fin 3 → OnePoint ℝ) : Prop :=
  (∃ i j, i ≠ j ∧ s i = ∞ ∧ s j = ∞) ∨
    ∃ t : Fin 3 → ℝ, (∀ j, s j = t j) ∧ (0 < ∑ j, t j → HasUnitBound F t) ∧
      (∑ j, t j < 0 → HasUnitBound F (-t))

variable {F F' : Set (Fin 3)} {t t' : Fin 3 → ℝ} {s : Fin 3 → OnePoint ℝ}

/-- The bound is inherited by smaller numbers and by fewer strict places. -/
theorem HasUnitBound.mono (h : HasUnitBound F t) (hF : F' ⊆ F) (ht : t' ≤ t) :
    HasUnitBound F' t' := by
  obtain ⟨m, hm, a, ha, hle⟩ := h
  have hmt : ∀ j, m * t' j ≤ m * t j := fun j =>
    mul_le_mul_of_nonneg_left (ht j) (Nat.cast_nonneg m)
  exact ⟨m, hm, a, ha, fun j => ⟨(hmt j).trans (hle j).1, fun hj =>
    (hmt j).trans_lt ((hle j).2 (hF hj))⟩⟩

/-- It is enough to have integers whose sum is at most one. -/
theorem hasUnitBound_of_sum_le {m : ℕ} (hm : 0 < m) {a : Fin 3 → ℤ} (ha : ∑ j, a j ≤ 1)
    (hle : ∀ j, m * t j ≤ a j ∧ (j ∈ F → m * t j < a j)) : HasUnitBound F t := by
  refine ⟨m, hm, fun j => a j + if j = 0 then 1 - ∑ i, a i else 0, ?_, fun j => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
    simp
  · have h0 : (a j : ℝ) ≤ ((a j + if j = 0 then 1 - ∑ i, a i else 0 : ℤ) : ℝ) := by
      rw [Int.cast_le]
      split_ifs <;> omega
    exact ⟨(hle j).1.trans h0, fun hj => ((hle j).2 hj).trans_le h0⟩

/-- The bound is kept by a permutation of the places. -/
theorem HasUnitBound.comp_perm (h : HasUnitBound F t) (e : Equiv.Perm (Fin 3)) :
    HasUnitBound (e ⁻¹' F) (t ∘ e) := by
  obtain ⟨m, hm, a, ha, hle⟩ := h
  exact ⟨m, hm, a ∘ e, (Equiv.sum_comp e a).trans ha, fun j => hle (e j)⟩

/-- The bound is kept when integers with sum zero are added. -/
theorem HasUnitBound.add_intCast (h : HasUnitBound F t) {n : Fin 3 → ℤ} (hn : ∑ j, n j = 0) :
    HasUnitBound F fun j => t j + n j := by
  obtain ⟨m, hm, a, ha, hle⟩ := h
  refine ⟨m, hm, fun j => a j + m * n j, ?_, fun j => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hn, ha, mul_zero, add_zero]
  · push_cast
    rw [mul_add]
    exact ⟨add_le_add_left (hle j).1 _, fun hj => add_lt_add_left ((hle j).2 hj) _⟩

/-- If all places are strict, the bound says that the integral parts of some multiple have sum at
most minus two. -/
theorem hasUnitBound_univ_iff :
    HasUnitBound Set.univ t ↔ ∃ m : ℕ, 0 < m ∧ ∑ j, ⌊m * t j⌋ ≤ -2 := by
  constructor
  · rintro ⟨m, hm, a, ha, hle⟩
    refine ⟨m, hm, ?_⟩
    have h1 : ∑ j, (⌊m * t j⌋ + 1) ≤ ∑ j, a j := Finset.sum_le_sum fun j _ =>
      Int.add_one_le_iff.2 (Int.floor_lt.2 ((hle j).2 (Set.mem_univ j)))
    rw [Finset.sum_add_distrib, ha] at h1
    simp at h1
    omega
  · rintro ⟨m, hm, h⟩
    refine hasUnitBound_of_sum_le hm (a := fun j => ⌊m * t j⌋ + 1) ?_ fun j => ?_
    · rw [Finset.sum_add_distrib]
      simp
      omega
    · push_cast
      exact ⟨(Int.lt_floor_add_one _).le, fun _ => Int.lt_floor_add_one _⟩

/-- If no place is strict, the bound says that the integral parts of some negative multiple have
sum at least minus one. -/
theorem hasUnitBound_empty_iff :
    HasUnitBound ∅ t ↔ ∃ m : ℕ, 0 < m ∧ ∑ j, ⌈m * t j⌉ ≤ 1 := by
  constructor
  · rintro ⟨m, hm, a, ha, hle⟩
    exact ⟨m, hm, (Finset.sum_le_sum fun j _ => Int.ceil_le.2 (hle j).1).trans_eq ha⟩
  · rintro ⟨m, hm, h⟩
    exact hasUnitBound_of_sum_le hm h fun j => ⟨Int.le_ceil _, fun hj => hj.elim⟩

/-- Numbers with negative sum have a bound. -/
theorem hasUnitBound_of_sum_neg (h : ∑ j, t j < 0) : HasUnitBound F t := by
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / -∑ j, t j)
  have h0 : (0 : ℝ) < -∑ j, t j := neg_pos.2 h
  have hm0 : (0 : ℝ) < m := (div_pos three_pos h0).trans hm
  refine hasUnitBound_of_sum_le (Nat.cast_pos.1 hm0) (a := fun j => ⌊m * t j⌋ + 1) ?_ fun j => ?_
  · rw [← @Int.cast_le ℝ]
    push_cast
    have h1 : ∑ j, ((⌊m * t j⌋ : ℝ) + 1) ≤ ∑ j, (m * t j + 1) :=
      Finset.sum_le_sum fun j _ => add_le_add_left (Int.floor_le _) _
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [div_lt_iff₀ h0] at hm
    simp
    linarith
  · push_cast
    exact ⟨(Int.lt_floor_add_one _).le, fun _ => Int.lt_floor_add_one _⟩

/-- Slopes none of which is the fibre. -/
theorem isCoherent_coe_iff : IsCoherent F (fun j => (t j : OnePoint ℝ)) ↔
    (0 < ∑ j, t j → HasUnitBound F t) ∧ (∑ j, t j < 0 → HasUnitBound F (-t)) := by
  constructor
  · rintro (⟨i, j, -, hi, -⟩ | ⟨t', ht', h⟩)
    · exact (OnePoint.coe_ne_infty _ hi).elim
    · rwa [show t = t' from funext fun j => OnePoint.coe_injective (ht' j)]
  · exact fun h => Or.inr ⟨t, fun _ => rfl, h⟩

/-- With all tori filled: the condition for the sphere with three exceptional fibres. -/
theorem isCoherent_univ_coe_iff_of_pos (h : 0 < ∑ j, t j) :
    IsCoherent Set.univ (fun j => (t j : OnePoint ℝ)) ↔
      ∃ m : ℕ, 0 < m ∧ ∑ j, ⌊m * t j⌋ ≤ -2 := by
  rw [isCoherent_coe_iff, ← hasUnitBound_univ_iff]
  exact ⟨fun h' => h'.1 h, fun h' => ⟨fun _ => h', fun h'' => (h.not_gt h'').elim⟩⟩

/-- A triple stays coherent when fewer tori are filled. -/
theorem IsCoherent.mono (h : IsCoherent F s) (hF : F' ⊆ F) : IsCoherent F' s := by
  refine h.imp_right fun ⟨t, hst, h1, h2⟩ => ⟨t, hst, fun h => (h1 h).mono hF le_rfl, fun h =>
    (h2 h).mono hF le_rfl⟩

/-- A coherent triple stays coherent when its places are permuted. -/
theorem IsCoherent.comp_perm (h : IsCoherent F s) (e : Equiv.Perm (Fin 3)) :
    IsCoherent (e ⁻¹' F) (s ∘ e) := by
  obtain ⟨i, j, hij, hi, hj⟩ | ⟨t, hst, h1, h2⟩ := h
  · exact Or.inl ⟨e.symm i, e.symm j, e.symm.injective.ne hij, by simpa using hi, by simpa using hj⟩
  · refine Or.inr ⟨t ∘ e, fun j => hst (e j), fun h => (h1 ?_).comp_perm e, fun h =>
      (h2 ?_).comp_perm e⟩
    · exact h.trans_eq (Equiv.sum_comp e t)
    · exact (Equiv.sum_comp e t).symm.trans_lt h

end FurtherProofs.GraphManifold
