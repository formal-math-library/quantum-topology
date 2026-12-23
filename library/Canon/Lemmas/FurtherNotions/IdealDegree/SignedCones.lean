/-
Signed cones on the faces of a simplex.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Signed cones on the faces of a simplex

The `n + 2` families that omit one of `n + 2` vectors of an open half-space of a real vector space
of dimension `n + 1` span cones. Counted with the signs of their determinants, these cones cover
every point in general position zero times: the solutions of `q = ∑ cᵢ vᵢ` form a line, and it
leaves the orthant `cᵢ ≥ 0` once in each direction.

## Main definitions and results

* `FurtherNotions.IdealDegree.coneSpan`: the cone of a finite family.
* `FurtherNotions.IdealDegree.sum_sign_det_coneSpan`: the signed cones of the faces cancel.
* `FurtherNotions.IdealDegree.exists_mem_coneSpan_succAbove`: one of the vectors can be omitted.
-/

open Finset Module

namespace FurtherNotions.IdealDegree

/-- The vectors that are combinations with nonnegative coefficients of a finite family. -/
def coneSpan {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E) : Set E :=
  {q | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ q = ∑ i, c i • v i}

/-- On a line in general position, the coordinates that vanish where it leaves the positive orthant
in the two directions have opposite slopes. -/
theorem sum_sign_exit {ι : Type*} [Fintype ι] {c r : ι → ℝ} (hp : ∃ i, 0 < r i)
    (hn : ∃ i, r i < 0) (hgen : ∀ i j, i ≠ j → r i ≠ 0 → r j ≠ 0 → c i / r i ≠ c j / r j)
    (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i, r i ≠ 0 → (P i ↔ ∀ j, 0 ≤ c j - c i / r i * r j)) :
    ∑ i, (SignType.sign (r i) : ℤ) * (if P i then 1 else 0) = 0 := by
  classical
  obtain ⟨a, ha, hamin⟩ := exists_min_image (univ.filter fun i => 0 < r i) (fun i => c i / r i)
    (hp.imp fun i hi => mem_filter.2 ⟨mem_univ i, hi⟩)
  obtain ⟨b, hb, hbmax⟩ := exists_max_image (univ.filter fun i => r i < 0) (fun i => c i / r i)
    (hn.imp fun i hi => mem_filter.2 ⟨mem_univ i, hi⟩)
  replace ha := (mem_filter.1 ha).2
  replace hb := (mem_filter.1 hb).2
  replace hamin : ∀ j, 0 < r j → c a / r a ≤ c j / r j := fun j hj =>
    hamin j (mem_filter.2 ⟨mem_univ j, hj⟩)
  replace hbmax : ∀ j, r j < 0 → c j / r j ≤ c b / r b := fun j hj =>
    hbmax j (mem_filter.2 ⟨mem_univ j, hj⟩)
  have hpos : ∀ s j, 0 < r j → (0 ≤ c j - s * r j ↔ s ≤ c j / r j) := fun s j hj => by
    rw [le_div_iff₀ hj, sub_nonneg]
  have hneg : ∀ s j, r j < 0 → (0 ≤ c j - s * r j ↔ c j / r j ≤ s) := fun s j hj => by
    rw [div_le_iff_of_neg hj, sub_nonneg]
  let Q : Prop := (∀ j, r j = 0 → 0 ≤ c j) ∧ c b / r b ≤ c a / r a
  have key : ∀ i, (SignType.sign (r i) : ℤ) * (if P i then 1 else 0) =
      (if i = a ∧ Q then 1 else 0) - (if i = b ∧ Q then 1 else 0) := fun i => by
    rcases lt_trichotomy (r i) 0 with hi | hi | hi
    · have h : P i ↔ i = b ∧ Q := by
        rw [hP i hi.ne]
        refine ⟨fun h => ?_, ?_⟩
        · obtain rfl : i = b := by_contra fun hne => hgen i b hne hi.ne hb.ne
            ((hbmax i hi).antisymm ((hneg _ b hb).1 (h b)))
          exact ⟨rfl, fun j hj => by simpa [hj] using h j, (hpos _ a ha).1 (h a)⟩
        · rintro ⟨rfl, h0, hba⟩ j
          rcases lt_trichotomy (r j) 0 with hj | hj | hj
          · exact (hneg _ j hj).2 (hbmax j hj)
          · simpa [hj] using h0 j hj
          · exact (hpos _ j hj).2 (hba.trans (hamin j hj))
      have hne : i ≠ a := fun e => (e ▸ hi).not_gt ha
      simp only [sign_neg hi, h, hne, false_and, if_false]
      split_ifs <;> simp
    · have h1 : i ≠ a := fun e => ha.ne' (e ▸ hi)
      have h2 : i ≠ b := fun e => hb.ne (e ▸ hi)
      simp [hi, h1, h2]
    · have h : P i ↔ i = a ∧ Q := by
        rw [hP i hi.ne']
        refine ⟨fun h => ?_, ?_⟩
        · obtain rfl : i = a := by_contra fun hne => hgen i a hne hi.ne' ha.ne'
            (((hpos _ a ha).1 (h a)).antisymm (hamin i hi))
          exact ⟨rfl, fun j hj => by simpa [hj] using h j, (hneg _ b hb).1 (h b)⟩
        · rintro ⟨rfl, h0, hba⟩ j
          rcases lt_trichotomy (r j) 0 with hj | hj | hj
          · exact (hneg _ j hj).2 ((hbmax j hj).trans hba)
          · simpa [hj] using h0 j hj
          · exact (hpos _ j hj).2 (hamin j hj)
      have hne : i ≠ b := fun e => (e ▸ hi).not_gt hb
      simp only [sign_pos hi, h, hne, false_and, if_false]
      split_ifs <;> simp
  rw [sum_congr rfl fun i _ => key i, sum_sub_distrib, sub_eq_zero]
  by_cases hQ : Q <;> simp [hQ]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The determinants that leave out one of `n + 2` vectors of a space of dimension `n + 1` are the
coefficients of a relation between the vectors. -/
theorem sum_det_smul_eq_zero (b : Basis (Fin (n + 1)) ℝ E) (v : Fin (n + 2) → E) :
    ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) * b.det (v ∘ i.succAbove)) • v i = 0 := by
  refine b.ext_elem fun k => ?_
  have h : (Matrix.of fun i => Fin.cons (b.repr (v i) k) fun l => b.repr (v i) l :
      Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).det = 0 :=
    Matrix.det_zero_of_column_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm fun i => by simp
  rw [Matrix.det_succ_column_zero] at h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply, Fin.cons_zero, mul_right_comm, Basis.det_apply, ← Matrix.det_transpose]
  rfl

/-- **The signed cones on the faces of a simplex cover every point in general position zero
times.** -/
theorem sum_sign_det_coneSpan (b : Basis (Fin (n + 1)) ℝ E) {v : Fin (n + 2) → E} {φ : E →ₗ[ℝ] ℝ}
    (hφ : ∀ i, 0 < φ (v i)) {q : E}
    (hq : ∀ i j, i ≠ j → q ∉ Submodule.span ℝ (v '' {k | k ≠ i ∧ k ≠ j})) :
    ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) * (SignType.sign (b.det (v ∘ i.succAbove)) : ℤ) *
      (coneSpan (v ∘ i.succAbove)).indicator (fun _ => 1) q = 0 := by
  classical
  set r : Fin (n + 2) → ℝ := fun i => (-1) ^ (i : ℕ) * b.det (v ∘ i.succAbove) with hr
  have hrel : ∑ i, r i • v i = 0 := sum_det_smul_eq_zero b v
  have hsign : ∀ i : Fin (n + 2),
      (-1) ^ (i : ℕ) * (SignType.sign (b.det (v ∘ i.succAbove)) : ℤ) = SignType.sign (r i) :=
    fun i => by
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h
      · have h' : (-1 : ℝ) ^ (i : ℕ) = 1 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) h
        simp [hr, h, h']
      · have h' : (-1 : ℝ) ^ (i : ℕ) = -1 := by exact_mod_cast congrArg (Int.cast (R := ℝ)) h
        simp [hr, h, h', Left.sign_neg]
  simp only [hsign]
  by_cases h0 : ∀ i, r i = 0
  · simp [h0]
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hli : ∀ i, r i ≠ 0 → LinearIndependent ℝ (v ∘ i.succAbove) ∧
      Submodule.span ℝ (Set.range (v ∘ i.succAbove)) = ⊤ := fun i hi =>
    (Basis.is_basis_iff_det b).2 (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hi))
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 2) → ℝ, q = ∑ i, c i • v i := by
    have hmem : q ∈ Submodule.span ℝ (Set.range (v ∘ i₀.succAbove)) := by
      rw [(hli i₀ hi₀).2]; trivial
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    refine ⟨i₀.insertNth 0 d, ?_⟩
    rw [Fin.sum_univ_succAbove _ i₀]
    simp [← hd]
  have hφr : ∑ i, r i * φ (v i) = 0 := by simpa using congrArg φ hrel
  have hline : ∀ s : ℝ, q = ∑ i, (c i - s * r i) • v i := fun s => by
    simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hrel, smul_zero, sub_zero, hc]
  have hex : (∃ i, 0 < r i) ∧ ∃ i, r i < 0 := by
    constructor <;> by_contra! h
    · exact hi₀ (by
        have := (sum_eq_zero_iff_of_nonpos fun i _ =>
          mul_nonpos_of_nonpos_of_nonneg (h i) (hφ i).le).1 hφr i₀ (mem_univ _)
        exact (mul_eq_zero.1 this).resolve_right (hφ i₀).ne')
    · exact hi₀ (by
        have := (sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (h i) (hφ i).le).1 hφr i₀ (mem_univ _)
        exact (mul_eq_zero.1 this).resolve_right (hφ i₀).ne')
  have key := sum_sign_exit (c := c) hex.1 hex.2 (fun i j hij hi hj he => ?_)
    (fun i => q ∈ coneSpan (v ∘ i.succAbove)) fun i hi => ⟨?_, fun h => ?_⟩
  · rw [← key]
    exact sum_congr rfl fun i _ => by simp [Set.indicator_apply]
  · refine hq i j hij ?_
    rw [hline (c i / r i)]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k ≠ i ∧ k ≠ j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · have : c k - c i / r i * r k = 0 := by
        rcases not_and_or.1 hk with hk | hk
        · rw [not_not.1 hk, div_mul_cancel₀ _ hi, sub_self]
        · rw [not_not.1 hk, he, div_mul_cancel₀ _ hj, sub_self]
      rw [this, zero_smul]
      exact Submodule.zero_mem _
  · rintro ⟨d, hd, hqd⟩
    have h1 : ∑ k, (c (i.succAbove k) - c i / r i * r (i.succAbove k) - d k) •
        (v ∘ i.succAbove) k = 0 := by
      have h2 := hline (c i / r i)
      rw [Fin.sum_univ_succAbove _ i, div_mul_cancel₀ _ hi, sub_self, zero_smul, zero_add] at h2
      simp only [sub_smul _ (d _), sum_sub_distrib]
      rw [← hqd]
      exact sub_eq_zero.2 h2.symm
    have h3 := Fintype.linearIndependent_iff.1 (hli i hi).1 _ h1
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [div_mul_cancel₀ _ hi, sub_self]
    · rw [sub_eq_zero.1 (h3 k)]
      exact hd k
  · refine ⟨fun k => c (i.succAbove k) - c i / r i * r (i.succAbove k), fun k => h _, ?_⟩
    conv_lhs => rw [hline (c i / r i), Fin.sum_univ_succAbove _ i, div_mul_cancel₀ _ hi, sub_self,
      zero_smul, zero_add]
    rfl

/-- A point of the cone of more vectors than the dimension is in the cone of all but one of them. -/
theorem exists_mem_coneSpan_succAbove [FiniteDimensional ℝ E] {n : ℕ} {v : Fin (n + 1) → E}
    (hn : finrank ℝ E < n + 1) {q : E} (hq : q ∈ coneSpan v) :
    ∃ i : Fin (n + 1), q ∈ coneSpan (v ∘ i.succAbove) := by
  obtain ⟨c, hc, rfl⟩ := hq
  obtain ⟨r, hr, i₀, hi₀⟩ : ∃ r : Fin (n + 1) → ℝ, ∑ i, r i • v i = 0 ∧ ∃ i, 0 < r i := by
    obtain ⟨r, hr, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun h : LinearIndependent ℝ v =>
      hn.not_ge (by simpa using h.fintype_card_le_finrank)
    rcases hi.lt_or_gt with h | h
    · exact ⟨-r, by simp [hr], i, by simpa using h⟩
    · exact ⟨r, hr, i, h⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun i => 0 < r i) (fun i => c i / r i)
    ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩⟩
  replace hi := (mem_filter.1 hi).2
  have hs : 0 ≤ c i / r i := div_nonneg (hc i) hi.le
  refine ⟨i, fun k => c (i.succAbove k) - c i / r i * r (i.succAbove k), fun k => ?_, ?_⟩
  · rcases lt_or_ge 0 (r (i.succAbove k)) with h | h
    · have := hmin _ (mem_filter.2 ⟨mem_univ (i.succAbove k), h⟩)
      rw [le_div_iff₀ h] at this
      exact sub_nonneg.2 this
    · exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos hs h).trans (hc _))
  · have h : ∑ j, c j • v j = ∑ j, (c j - c i / r i * r j) • v j := by
      simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hr, smul_zero, sub_zero]
    rw [h, Fin.sum_univ_succAbove _ i, div_mul_cancel₀ _ hi.ne', sub_self, zero_smul, zero_add]
    rfl

end FurtherNotions.IdealDegree
