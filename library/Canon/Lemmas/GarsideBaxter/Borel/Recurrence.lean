/-
Sequences with a linear recurrence.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Recurrent sequences

A sequence in a vector space is recurrent when a nonzero polynomial in the shift kills it.  The
recurrent sequences form a subspace stable under linear maps and shifts; they span
finite-dimensional subspaces; orbits of endomorphisms of finite-dimensional spaces are recurrent;
and the recurrent scalar sequences are the coefficient sequences of rational series regular at
`0`.

## Main statements

* `GarsideBaxter.Borel.recurrent`, `mem_recurrent`.
* `GarsideBaxter.Borel.finiteDimensional_span_of_recurrent`.
* `GarsideBaxter.Borel.mem_recurrent_of_forall_apply`.
* `GarsideBaxter.Borel.mem_recurrent_of_exchange`.
* `GarsideBaxter.Borel.coeff_mem_recurrent_iff`.
-/

open Polynomial

namespace GarsideBaxter.Borel

variable {K : Type*} [Field K] {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N]

variable (K M) in
/-- The shift of sequences. -/
def seqShift : Module.End K (ℕ → M) :=
  LinearMap.funLeft K M Nat.succ

/-- The value of an iterated shift. -/
theorem seqShift_pow_apply (k : ℕ) (a : ℕ → M) (n : ℕ) :
    (seqShift K M ^ k) a n = a (n + k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    rfl

/-- The value of a polynomial in the shift. -/
theorem aeval_seqShift_apply (P : K[X]) (a : ℕ → M) (n : ℕ) :
    aeval (seqShift K M) P a n = P.sum fun k c => c • a (n + k) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply,
    P.sum_over_range (fun k => by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, seqShift_pow_apply]

/-- Linear maps commute with polynomials in the shift. -/
theorem map_aeval_seqShift (f : M →ₗ[K] N) (P : K[X]) (a : ℕ → M) (n : ℕ) :
    f (aeval (seqShift K M) P a n) = aeval (seqShift K N) P (fun n => f (a n)) n := by
  simp only [aeval_seqShift_apply, Polynomial.sum, map_sum, map_smul]

variable (K M) in
/-- The sequences that a nonzero polynomial in the shift kills. -/
def recurrent : Submodule K (ℕ → M) where
  carrier := {a | ∃ P : K[X], P ≠ 0 ∧ aeval (seqShift K M) P a = 0}
  zero_mem' := ⟨1, one_ne_zero, map_zero _⟩
  add_mem' := by
    rintro a b ⟨P, hP, ha⟩ ⟨Q, hQ, hb⟩
    refine ⟨P * Q, mul_ne_zero hP hQ, ?_⟩
    rw [map_add]
    nth_rw 1 [mul_comm P Q]
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb, map_zero, map_zero,
      add_zero]
  smul_mem' := by
    rintro c a ⟨P, hP, ha⟩
    exact ⟨P, hP, by rw [map_smul, ha, smul_zero]⟩

/-- Membership of `recurrent`. -/
theorem mem_recurrent {a : ℕ → M} :
    a ∈ recurrent K M ↔ ∃ P : K[X], P ≠ 0 ∧ aeval (seqShift K M) P a = 0 :=
  Iff.rfl

/-- A sequence is recurrent as soon as a nonzero polynomial in the shift makes it so. -/
theorem mem_recurrent_of_aeval {a : ℕ → M} {Q : K[X]} (hQ : Q ≠ 0)
    (h : aeval (seqShift K M) Q a ∈ recurrent K M) : a ∈ recurrent K M := by
  obtain ⟨P, hP, hPa⟩ := h
  exact ⟨P * Q, mul_ne_zero hP hQ, by rwa [map_mul, Module.End.mul_apply]⟩

/-- The shift of a recurrent sequence. -/
theorem seqShift_mem_recurrent {a : ℕ → M} (ha : a ∈ recurrent K M) :
    seqShift K M a ∈ recurrent K M := by
  obtain ⟨P, hP, hPa⟩ := ha
  refine ⟨P, hP, ?_⟩
  rw [show seqShift K M a = aeval (seqShift K M) (X : K[X]) a by rw [aeval_X],
    ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hPa, map_zero]

/-- A sequence whose shift is recurrent is recurrent. -/
theorem mem_recurrent_of_seqShift {a : ℕ → M} (ha : seqShift K M a ∈ recurrent K M) :
    a ∈ recurrent K M :=
  mem_recurrent_of_aeval X_ne_zero (by rwa [aeval_X])

/-- Images under linear maps. -/
theorem map_mem_recurrent (f : M →ₗ[K] N) {a : ℕ → M} (ha : a ∈ recurrent K M) :
    (fun n => f (a n)) ∈ recurrent K N := by
  obtain ⟨P, hP, hPa⟩ := ha
  exact ⟨P, hP, funext fun n => by
    rw [← map_aeval_seqShift, hPa, Pi.zero_apply, map_zero, Pi.zero_apply]⟩

/-- A recurrent sequence spans a finite-dimensional subspace. -/
theorem finiteDimensional_span_of_recurrent {a : ℕ → M} (ha : a ∈ recurrent K M) :
    FiniteDimensional K (Submodule.span K (Set.range a)) := by
  obtain ⟨P, hP, hPa⟩ := ha
  set W : Submodule K M := Submodule.span K (a '' Finset.range P.natDegree) with hW
  have hfin : FiniteDimensional K W :=
    FiniteDimensional.span_of_finite K ((Finset.range P.natDegree).finite_toSet.image a)
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
  rintro _ ⟨n, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n P.natDegree with hn | hn
    · exact Submodule.subset_span ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 hn), rfl⟩
    · have h := congrFun hPa (n - P.natDegree)
      rw [aeval_seqShift_apply, P.sum_over_range (fun k => by simp), Finset.sum_range_succ,
        Nat.sub_add_cancel hn, Pi.zero_apply, add_eq_zero_iff_eq_neg'] at h
      refine (W.smul_mem_iff (leadingCoeff_ne_zero.2 hP)).1 ?_
      rw [leadingCoeff, h]
      refine W.neg_mem (W.sum_mem fun k hk => W.smul_mem _ (ih _ ?_))
      have := Finset.mem_range.1 hk
      omega

/-- The orbit of a vector under an endomorphism of a finite-dimensional space is recurrent. -/
theorem pow_apply_mem_recurrent [FiniteDimensional K M] (T : Module.End K M) (v : M) :
    (fun n => (T ^ n) v) ∈ recurrent K M := by
  refine ⟨T.charpoly, T.charpoly_monic.ne_zero, funext fun n => ?_⟩
  rw [aeval_seqShift_apply, Pi.zero_apply]
  have h := congrArg (fun f : Module.End K M => (T ^ n) (f v)) T.aeval_self_charpoly
  simp only [LinearMap.zero_apply, map_zero, aeval_eq_sum_range, LinearMap.sum_apply, map_sum,
    LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_add] at h
  rw [Polynomial.sum_over_range _ (fun k => by simp)]
  exact h

/-- A sequence in a finite-dimensional space is recurrent when its images under a jointly
injective family of linear maps are. -/
theorem mem_recurrent_of_forall_apply [FiniteDimensional K M] {ι : Type*} (f : ι → M →ₗ[K] N)
    (hf : ∀ v, (∀ i, f i v = 0) → v = 0) {a : ℕ → M}
    (ha : ∀ i, (fun n => f i (a n)) ∈ recurrent K N) : a ∈ recurrent K M := by
  classical
  -- finitely many of the maps are jointly injective
  obtain ⟨W, ⟨s, hs⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt : WellFounded ((· < ·) : Submodule K M → Submodule K M → Prop))
    {W | ∃ s : Finset ι, W = ⨅ i ∈ s, LinearMap.ker (f i)} ⟨⊤, ∅, by simp⟩
  have hW : W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    refine fun v hv => hf v fun i => ?_
    have h := hmin (⨅ j ∈ insert i s, LinearMap.ker (f j)) ⟨insert i s, rfl⟩
    have hle : ⨅ j ∈ insert i s, LinearMap.ker (f j) = LinearMap.ker (f i) ⊓ W := by
      rw [Finset.iInf_insert, hs]
    rw [hle] at h
    have := (eq_of_le_of_not_lt inf_le_right h).ge hv
    exact LinearMap.mem_ker.1 this.1
  choose P hP hPa using ha
  refine ⟨∏ i ∈ s, P i, Finset.prod_ne_zero_iff.2 fun i _ => hP i, funext fun n => ?_⟩
  have hmem : aeval (seqShift K M) (∏ i ∈ s, P i) a n ∈ W := by
    simp only [hs, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i hi
    rw [map_aeval_seqShift, ← Finset.prod_erase_mul s P hi, map_mul, Module.End.mul_apply, hPa i,
      map_zero, Pi.zero_apply]
  rwa [hW, Submodule.mem_bot] at hmem

/-- **The torsion step of an exchange relation.** If `g (s + 1)` is `t` times the shift of `g s`
up to recurrent sequences and some nontrivial combination of the `g s` vanishes, then all `g s`
are recurrent. -/
theorem mem_recurrent_of_exchange {t : K} (ht : t ≠ 0) {g : ℕ → ℕ → M}
    (hg : ∀ s, g (s + 1) - t • seqShift K M (g s) ∈ recurrent K M) {Q : K[X]} (hQ : Q ≠ 0)
    (hQg : (Q.sum fun s c => c • g s) = 0) (s : ℕ) : g s ∈ recurrent K M := by
  have hpow : ∀ s, g s - (t ^ s) • (seqShift K M ^ s) (g 0) ∈ recurrent K M := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h := add_mem (hg s) (Submodule.smul_mem _ t (seqShift_mem_recurrent ih))
      rw [map_sub, map_smul, smul_sub, smul_smul, ← Module.End.mul_apply, ← pow_succ',
        ← pow_succ'] at h
      simpa only [sub_add_sub_cancel] using h
  have h0 : g 0 ∈ recurrent K M := by
    refine mem_recurrent_of_aeval (Q := Q.comp (C t * X))
      (fun h => hQ (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero ht) |>.1 h)) ?_
    have h := sum_mem (t := Q.support)
      fun s _ => Submodule.smul_mem (recurrent K M) (Q.coeff s) (hpow s)
    simp only [smul_sub, Finset.sum_sub_distrib] at h
    rw [show ∑ s ∈ Q.support, Q.coeff s • g s = 0 from hQg, zero_sub, neg_mem_iff] at h
    convert h using 1
    rw [comp_eq_sum_left, Polynomial.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, map_mul, aeval_C, map_pow, aeval_X,
      Module.End.mul_apply, Module.algebraMap_end_apply, smul_smul]
  induction s with
  | zero => exact h0
  | succ s ih =>
    simpa using add_mem (hg s) (Submodule.smul_mem _ t (seqShift_mem_recurrent ih))

/-- **Rational series regular at `0`** are those with recurrent coefficients. -/
theorem coeff_mem_recurrent_iff (f : PowerSeries K) :
    (fun n => PowerSeries.coeff n f) ∈ recurrent K K ↔
      ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ f * (Q : PowerSeries K) = (P : PowerSeries K) := by
  constructor
  · rintro ⟨R, hR, hRf⟩
    refine ⟨PowerSeries.trunc R.natDegree (f * (R.reverse : PowerSeries K)), R.reverse,
      by rwa [coeff_zero_reverse, leadingCoeff_ne_zero], PowerSeries.ext fun m => ?_⟩
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hm
    · rfl
    · have h := congrFun hRf (m - R.natDegree)
      rw [aeval_seqShift_apply, R.sum_over_range (fun k => by simp), Pi.zero_apply,
        ← Finset.sum_range_reflect] at h
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun a b => PowerSeries.coeff a f * PowerSeries.coeff b (R.reverse : PowerSeries K),
        ← Finset.sum_range_reflect, ← h]
      refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega))
        fun k hk hk' => ?_).symm.trans
        (Finset.sum_congr rfl fun k hk => ?_)
      · rw [Finset.mem_range] at hk hk'
        rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt, mul_zero]
        have := R.reverse_natDegree_le
        omega
      · rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_coe, coeff_reverse, revAt_le (by omega), smul_eq_mul, mul_comm]
        congr 2 <;> congr 1 <;> omega
  · rintro ⟨P, Q, hQ, hf⟩
    set d := max P.natDegree Q.natDegree + 1
    refine ⟨Q.reflect d, fun h => hQ ?_, funext fun n => ?_⟩
    · have := congrArg (fun R : K[X] => R.coeff d) h
      simpa [coeff_reflect] using this
    rw [aeval_seqShift_apply, Pi.zero_apply]
    have h := congrArg (PowerSeries.coeff (n + d)) hf
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (show P.natDegree < n + d by omega),
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun a b => PowerSeries.coeff a f * PowerSeries.coeff b (Q : PowerSeries K)] at h
    have hdeg : (Q.reflect d).natDegree ≤ d := by
      refine natDegree_reflect_le.trans ?_
      omega
    rw [Polynomial.sum_over_range' _ (fun k => by simp) (d + 1) (Nat.lt_succ_of_le hdeg), ← h,
      show (n + d).succ = n + (d + 1) by omega,
      Finset.sum_range_add _ n (d + 1),
      Finset.sum_eq_zero (s := Finset.range n) fun k hk => ?_, zero_add]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [smul_eq_mul, coeff_reflect, revAt_le (by omega), Polynomial.coeff_coe, mul_comm,
        show n + d - (n + k) = d - k by omega]
    · rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

end GarsideBaxter.Borel
