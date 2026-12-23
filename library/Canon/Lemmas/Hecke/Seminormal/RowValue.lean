/-
The values of the cycle weights at the idempotents of the rows.
-/
import Canon.Lemmas.Hecke.Seminormal.CycleTraceFamily
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.Hecke.Seminormal.SkewSymmetric
import Canon.Lemmas.Perm.CycleWeightSum
import Mathlib.Algebra.CharP.Invertible

/-!
# Row values at the parameter `1`

At `t = 1` the idempotent of the row with `k` cells is the mean of the permutations of `k` points,
so its cycle weight is `1 / k!` times the sum of the cycle weights: for power sums, the complete
homogeneous symmetric function, with Newton's recursion `k h_k = ∑ p_r h_(k - r)`.

* `HeckeAlgebraB.ContentRep.factorial_smul_rowValue_cycleTraceFamily`: the mean.
* `HeckeAlgebraB.ContentRep.succ_mul_rowValue_cycleTraceFamily`: Newton's recursion.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Equiv YoungDiagram

variable {K : Type*} [Field K] [CharZero K] {S : Type*} [CommRing S] [Algebra K S]

/-- **The idempotent of the row at `t = 1`** is the mean of the permutations. -/
theorem factorial_smul_permAlgHom_matUnit_row (k : ℕ) :
    (k.factorial : K) • permAlgHom K k (matUnit admissible_one (Std.row k) (Std.row k)) =
      ∑ g : Perm (Fin k), MonoidAlgebra.single g 1 := by
  set e := permAlgHom K k (matUnit admissible_one (Std.row k) (Std.row k)) with he
  have habs : ∀ g : Perm (Fin k), MonoidAlgebra.of K (Perm (Fin k)) g * e = e := by
    intro g
    have hg : g ∈ Submonoid.closure (Set.range (finSwap k)) := by
      rw [closure_range_finSwap]
      trivial
    induction hg using Submonoid.closure_induction with
    | mem g h =>
      obtain ⟨i, rfl⟩ := h
      rw [he, ← permAlgHom_T, ← map_mul, T_mul_matUnit_row, map_smul]
      exact one_smul K _
    | one => rw [map_one, one_mul]
    | mul g g' _ _ hg hg' => rw [map_mul, mul_assoc, hg', hg]
  obtain ⟨c, hc⟩ : ∃ c, e = c • ∑ g : Perm (Fin k), MonoidAlgebra.single g (1 : K) := by
    refine ⟨e.coeff 1, ?_⟩
    ext h
    have h1 := congrArg (fun x : MonoidAlgebra K (Perm (Fin k)) => x.coeff h) (habs h)
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul,
      inv_mul_cancel] at h1
    simp [← h1, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hne : e ≠ 0 := fun h0 => by
    have h1 : matUnit (admissible_one (k := K)) (Std.row k) (Std.row k) = 0 :=
      (permAlgEquiv _ _ (sub_self _) rfl).injective (h0.trans (map_zero _).symm)
    have h2 := congrArg (fun x => seminormalRep admissible_one k x (Std.row k) (Std.row k)) h1
    simp [seminormalRep_matUnit (admissible_one (k := K)) (U := Std.row k) rfl] at h2
  have hidem : e * e = e :=
    ((isIdempotentElem_matUnit_self admissible_one (Std.row k)).map (permAlgHom K k)).eq
  have hsq : ((k.factorial : K) * c) • e = e := by
    have hsum : (∑ g : Perm (Fin k), MonoidAlgebra.single g (1 : K)) * e = (k.factorial : K) • e := by
      rw [Finset.sum_mul, Finset.sum_congr rfl fun g _ => show MonoidAlgebra.single g (1 : K) * e = e
        from habs g, Finset.sum_const,
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    calc ((k.factorial : K) * c) • e
        = (c • ∑ g : Perm (Fin k), MonoidAlgebra.single g (1 : K)) * e := by
          rw [smul_mul_assoc, hsum, smul_smul, mul_comm]
      _ = e := by rw [← hc, hidem]
  have hkc : (k.factorial : K) * c = 1 := by
    by_contra h
    apply hne
    have h1 : ((k.factorial : K) * c - 1) • e = 0 := by rw [sub_smul, hsq, one_smul, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h)
  rw [hc, smul_smul, hkc, one_smul]

/-- The value of the cycle weights at the row with `k` cells is the mean of the cycle weights. -/
theorem factorial_smul_rowValue_cycleTraceFamily (p : ℕ → S) (k : ℕ) :
    (k.factorial : K) • rowValue (cycleTraceFamily (K := K) p) admissible_one k =
      ∑ g : Perm (Fin k), g.cycleWeight p := by
  rw [rowValue, cycleTraceFamily, LinearMap.comp_apply, ← map_smul, AlgHom.toLinearMap_apply,
    factorial_smul_permAlgHom_matUnit_row, map_sum]
  simp

/-- **Newton's recursion for the row values at `t = 1`.** -/
theorem succ_mul_rowValue_cycleTraceFamily (p : ℕ → S) (n : ℕ) :
    ((n + 1 : ℕ) : S) * rowValue (cycleTraceFamily (K := K) p) admissible_one (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        p (j + 1) * rowValue (cycleTraceFamily (K := K) p) admissible_one (n - j) := by
  have hu : IsUnit (n.factorial : K) := (Nat.cast_ne_zero.2 n.factorial_ne_zero).isUnit
  refine hu.smul_left_cancel.1 ?_
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, ← Nat.cast_mul, Nat.mul_comm,
    ← Nat.factorial_succ, factorial_smul_rowValue_cycleTraceFamily,
    Equiv.Perm.sum_cycleWeight_succ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [← factorial_smul_rowValue_cycleTraceFamily (K := K), mul_smul_comm, mul_assoc,
    ← Nat.factorial_mul_descFactorial hjn, Nat.cast_mul, mul_smul, ← nsmul_eq_mul]
  simp only [Nat.cast_smul_eq_nsmul]

end ContentRep

end HeckeAlgebraB
