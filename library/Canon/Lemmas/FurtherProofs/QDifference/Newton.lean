import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Newton series with infinitely many zeros

Over a non-archimedean field of characteristic zero, a Newton series with small coefficients that
vanishes at infinitely many natural numbers vanishes identically.  This is the analytic part of the
theorem of Skolem, Mahler and Lech, in the form of Hansel, which needs no power series: a polynomial
with many zeros in the unit ball is bounded there by its high coefficients.

## Main results

* `FurtherProofs.QDifference.norm_eval_le_of_zeros`
* `FurtherProofs.QDifference.eq_zero_of_newtonSeries`
-/

open Polynomial Filter Topology Finset

namespace FurtherProofs.QDifference

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

/-- Dividing a polynomial by `X - a`, where `a` lies in the closed unit ball, does not enlarge the
coefficients from a given index on, when the index is lowered by one. -/
theorem norm_coeff_le_of_mul_X_sub_C {P Q : F[X]} {a : F} (ha : ‖a‖ ≤ 1) (hP : P = (X - C a) * Q)
    {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, k + 1 ≤ j → ‖P.coeff j‖ ≤ c) {j : ℕ} (hj : k ≤ j) :
    ‖Q.coeff j‖ ≤ c := by
  have key : ∀ d j, k ≤ j → Q.natDegree < j + d → ‖Q.coeff j‖ ≤ c := by
    intro d
    induction d with
    | zero =>
      intro j _ hd
      rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      exact hc
    | succ d ih =>
      intro j hj hd
      have e : Q.coeff j = P.coeff (j + 1) + a * Q.coeff (j + 1) := by
        rw [hP, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_add_cancel]
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h _ (by omega)) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (ih _ (by omega) (by omega))
  exact key (Q.natDegree + 1) j hj (by omega)

/-- A polynomial with `k` zeros in the closed unit ball is bounded there by its coefficients from
the index `k` on. -/
theorem norm_eval_le_of_zeros {Z : Finset F} : ∀ {P : F[X]} {c : ℝ}, 0 ≤ c →
    (∀ z ∈ Z, ‖z‖ ≤ 1 ∧ P.eval z = 0) → (∀ j, Z.card ≤ j → ‖P.coeff j‖ ≤ c) →
      ∀ {t : F}, ‖t‖ ≤ 1 → ‖P.eval t‖ ≤ c := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro P c hc _ h t ht
    rw [eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i _ => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans
      (h i (by simp))
  | insert a Z ha ih =>
    intro P c hc hZ h t ht
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (hZ a (mem_insert_self a Z)).2
    have haz := (hZ a (mem_insert_self a Z)).1
    have hQt : ‖Q.eval t‖ ≤ c := by
      refine ih hc (fun z hz => ⟨(hZ z (mem_insert_of_mem hz)).1, ?_⟩) (fun j hj => ?_) ht
      · have h0 := (hZ z (mem_insert_of_mem hz)).2
        rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at h0
        exact (mul_eq_zero.1 h0).resolve_left fun e => ha (by rwa [← sub_eq_zero.1 e])
      · exact norm_coeff_le_of_mul_X_sub_C haz hQ hc
          (fun i hi => h i (by rw [card_insert_of_notMem ha]; exact hi)) hj
    rw [hQ, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hQt
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht (by rwa [norm_neg]))

/-- **Newton series with infinitely many zeros.**  Over a non-archimedean field of characteristic
zero, a Newton series `s m = ∑ i ≤ m, (m choose i) β i` whose coefficients `β i / i!` tend to zero
vanishes identically if it vanishes at infinitely many natural numbers. -/
theorem eq_zero_of_newtonSeries [CharZero F] {β s : ℕ → F}
    (hβ : Tendsto (fun i => ‖β i / (i.factorial : F)‖) atTop (𝓝 0))
    (hs : ∀ m, s m = ∑ i ∈ range (m + 1), (m.choose i : F) * β i)
    (h0 : {m | s m = 0}.Infinite) (t : ℕ) : s t = 0 := by
  classical
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hβ.eventually_le_const hε)
  obtain ⟨Z, hZ, hcard⟩ := h0.exists_subset_card_eq k
  obtain ⟨n, hn⟩ : ∃ n, t ≤ n ∧ ∀ z ∈ Z, z ≤ n :=
    ⟨max t (Z.sup id), le_max_left _ _, fun z hz => (le_sup (f := id) hz).trans (le_max_right _ _)⟩
  set P : F[X] := ∑ i ∈ range (n + 1), C (β i / (i.factorial : F)) * descPochhammer F i with hP
  have heval : ∀ m ≤ n, P.eval (m : F) = s m := by
    intro m hm
    rw [hP, eval_finsetSum, hs]
    symm
    rw [← sum_subset (range_subset_range.2 (by omega : m + 1 ≤ n + 1))]
    · refine sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)]
    · intro i _ hi
      rw [mem_range, not_lt] at hi
      rw [eval_mul, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.2 hi]
      simp
  rw [← heval t hn.1]
  refine norm_eval_le_of_zeros (Z := Z.image fun m : ℕ => (m : F)) hε.le ?_ ?_
    (IsUltrametricDist.norm_natCast_le_one F t)
  · intro z hz
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hz
    exact ⟨IsUltrametricDist.norm_natCast_le_one F m, (heval m (hn.2 m hm)).trans (hZ hm)⟩
  · intro j hj
    rw [card_image_of_injective _ Nat.cast_injective, hcard] at hj
    rw [hP, finsetSum_coeff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun i _ => ?_
    rw [coeff_C_mul, norm_mul]
    rcases lt_or_ge i j with hij | hij
    · have : (descPochhammer F i).coeff j = 0 := by
        refine coeff_eq_zero_of_natDegree_lt ?_
        rwa [descPochhammer_natDegree]
      rw [this, norm_zero, mul_zero]
      exact hε.le
    · refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hk i (hj.trans hij))
      rw [← descPochhammer_map (Int.castRingHom F) i, coeff_map]
      exact IsUltrametricDist.norm_intCast_le_one F _

end FurtherProofs.QDifference
