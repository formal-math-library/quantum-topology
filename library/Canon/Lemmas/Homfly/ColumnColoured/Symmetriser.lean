/-
The antisymmetriser of positive permutation braids and the idempotent of a column.
-/
import Canon.Lemmas.Hecke.PermSum
import Canon.Lemmas.Hecke.Seminormal.SignSpecht
import Canon.Lemmas.Hecke.Symmetrizer
import Canon.Lemmas.LMOV.Congruence.YoungElement

/-!
# The sum over the permutations and the idempotent of a column

`Homfly.ColumnColoured.permComb c n` is the combination `∑ π, c ^ ℓ(π) w_π` of the positive
permutation braids on `n` strands.  In the Hecke algebra of crossings `s⁻¹ T`, at `c = -s⁻¹`, it
is the multiple by `∑ π, s ^ (-2 ℓ(π))` of the idempotent of the column with `n` cells, which is
the colour of the `n`-th exterior power.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.ColumnColoured.crossClass_permComb`: the sum is a multiple of the sign idempotent.
* `Homfly.ColumnColoured.shapeIdem_column`: the sign idempotent is the idempotent of the column.
-/

noncomputable section

namespace Homfly.ColumnColoured

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Braid LMOV.Congruence YoungDiagram

/-- The combination `∑ π, c ^ ℓ(π) w_π` of the positive permutation braids on `n` strands. -/
def permComb {R : Type*} [CommRing R] (c : R) (n : ℕ) : MonoidAlgebra R (BraidGroup n) :=
  ∑ π : Equiv.Perm (Fin n),
    MonoidAlgebra.single (Hecke.positivePermBraid π) (c ^ invCount π)

/-- A homomorphism of rings changes the weight of the combination. -/
theorem mapRingHom_permComb {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (n : ℕ) : MonoidAlgebra.mapRingHom _ f (permComb c n) = permComb (f c) n := by
  simp [permComb, map_pow]

/-- The generating function `∑ π, (s⁻¹) ^ (2 ℓ(π))` of the inversions on `n` strands. -/
def columnFactor {R : Type*} [CommRing R] (s : Rˣ) (n : ℕ) : R :=
  ∑ π : Equiv.Perm (Fin n), (((s⁻¹ : Rˣ) : R) ^ 2) ^ invCount π

variable {K : Type*} [Field K] {s : Kˣ} {n : ℕ}

/-- The generating function does not vanish at an admissible parameter. -/
theorem columnFactor_ne_zero (ht : Admissible (s ^ 2)) (n : ℕ) : columnFactor s n ≠ 0 := by
  rw [columnFactor, sum_pow_invCount]
  refine Finset.prod_ne_zero_iff.2 fun j _ hj => (ht j).ne_zero ?_
  have e : ∑ i ∈ Finset.range (j + 1), ((s ^ 2 : Kˣ) : K) ^ i =
      ((s : K) ^ 2) ^ j * ∑ i ∈ Finset.range (j + 1), (((s⁻¹ : Kˣ) : K) ^ 2) ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show j + 1 - 1 - i = j - i by omega, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      inv_pow, inv_pow, pow_sub₀ _ (pow_ne_zero _ s.ne_zero) hi']
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by norm_cast, qnum_natCast, e, hj, mul_zero]

/-- The crossing of two neighbouring strands in the Hecke algebra. -/
theorem crossHom_σ (i : Fin (n - 1)) :
    (crossHom s n (BraidGroup.σ i) : Hk s n) = ((s⁻¹ : Kˣ) : K) • T _ _ i := by
  rw [crossHom, BraidGroup.lift_σ]
  rfl

/-- The crossings satisfy the relation `g ^ 2 = (s - s⁻¹) g + 1`. -/
theorem crossing_mul_self (i : Fin (n - 1)) :
    (crossHom s n (BraidGroup.σ i) : Hk s n) * crossHom s n (BraidGroup.σ i) =
      ((s : K) - ((s⁻¹ : Kˣ) : K)) • (crossHom s n (BraidGroup.σ i) : Hk s n) + 1 := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  rw [crossHom_σ, smul_mul_smul_comm, T_mul_self, smul_add, smul_smul, smul_smul,
    Algebra.algebraMap_eq_smul_one, smul_smul, Units.val_inv_eq_inv_val,
    show (s : K)⁻¹ * (s : K)⁻¹ * ((s ^ 2 : Kˣ) : K) = 1 by
      rw [Units.val_pow_eq_pow_val]; field_simp,
    one_smul,
    show (s : K)⁻¹ * (s : K)⁻¹ * (((s ^ 2 : Kˣ) : K) - 1) = ((s : K) - (s : K)⁻¹) * (s : K)⁻¹ by
      rw [Units.val_pow_eq_pow_val]; field_simp]

/-- The image of the combination is the weighted sum of the lifts of the permutations. -/
theorem crossClass_permComb_eq_permSum (c : K) (m : ℕ) :
    crossClass s (m + 1) (permComb c (m + 1)) =
      permSum (fun i : Fin m => (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i) :
        Hk s (m + 1))) c := by
  rw [permComb, map_sum, permSum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [crossClass_single, Hecke.positivePermBraid]
  exact congrArg (_ • ·)
    (map_permBraid (Braid.braidRel_σ m) ((Units.coeHom _).comp (crossHom s (m + 1))) π)

/-- The crossings satisfy the braid relations. -/
theorem braidRel_crossing (m : ℕ) :
    BraidRel fun i : Fin m => (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i) : Hk s (m + 1)) :=
  ⟨fun i j h => by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, (Braid.braidRel_σ m).comm i j h],
    fun i j h => by
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, (Braid.braidRel_σ m).braid i j h]⟩

/-- The weight `-s⁻¹` is a root of the quadratic relation of the crossings. -/
theorem neg_inv_mul_self (s : Kˣ) :
    -((s⁻¹ : Kˣ) : K) * -((s⁻¹ : Kˣ) : K) =
      ((s : K) - ((s⁻¹ : Kˣ) : K)) * -((s⁻¹ : Kˣ) : K) + 1 := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  rw [Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Every generator multiplies the sum by `-1`. -/
theorem T_mul_crossClass_permComb : ∀ {n : ℕ} (i : Fin (n - 1)),
    (T _ _ i : Hk s n) * crossClass s n (permComb (-((s⁻¹ : Kˣ) : K)) n) =
      -crossClass s n (permComb (-((s⁻¹ : Kˣ) : K)) n)
  | 0, i => i.elim0
  | m + 1, i => by
    have hT : (T _ _ i : Hk s (m + 1)) = (s : K) • (crossHom s (m + 1) (BraidGroup.σ i) :
        Hk s (m + 1)) := by
      rw [crossHom_σ, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    rw [hT, crossClass_permComb_eq_permSum, smul_mul_assoc,
      gen_mul_permSum (braidRel_crossing m) (fun j => crossing_mul_self (n := m + 1) j) (neg_inv_mul_self s) i,
      smul_smul, mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, neg_smul, one_smul]

/-- An element that all generators negate is multiplied by a scalar by every element. -/
theorem exists_mul_eq_smul {Y : Hk s n} (hY : ∀ i, (T _ _ i : Hk s n) * Y = -Y) (X : Hk s n) :
    ∃ c : K, X * Y = c • Y := by
  induction X using HeckeAlgebraB.induction_on with
  | scalar r => exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
  | gen i => exact ⟨-1, by rw [hY, neg_smul, one_smul]⟩
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [add_mul, hc, hd, add_smul]⟩
  | mul a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨d * c, by rw [mul_assoc, hd, mul_smul_comm, hc, smul_smul]⟩

/-- The lift of a permutation goes into the sign idempotent by its sign weight. -/
theorem signIdem_mul_permBraid (ht : Admissible (s ^ 2)) {m : ℕ}
    (π : Equiv.Perm (Fin (m + 1))) :
    signIdem ht (m + 1) * permBraid (fun i : Fin m =>
        (crossHom s (m + 1) (BraidGroup.σ (n := m + 1) i) : Hk s (m + 1))) π =
      (-((s⁻¹ : Kˣ) : K)) ^ invCount π • signIdem ht (m + 1) := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced π
  rw [permBraid_wordPerm (braidRel_crossing m) hw, hw]
  clear hw
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, crossHom_σ, mul_smul_comm, signIdem_mul_T,
      smul_neg, ← neg_smul, smul_mul_assoc, ih, smul_smul, List.length_cons, pow_succ' _ w.length]

/-- The sign idempotent goes into the sum by the generating function. -/
theorem signIdem_mul_crossClass_permComb (ht : Admissible (s ^ 2)) : ∀ n : ℕ,
    signIdem ht n * crossClass s n (permComb (-((s⁻¹ : Kˣ) : K)) n) =
      columnFactor s n • signIdem ht n
  | 0 => by
    rw [permComb, columnFactor, map_sum, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [crossClass_single, Hecke.positivePermBraid, map_one, Units.val_one, mul_smul_comm,
      mul_one, ← pow_mul, two_mul, pow_add, ← mul_pow]
    congr 1
    rw [show invCount π = 0 from Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)]
    simp
  | m + 1 => by
    rw [crossClass_permComb_eq_permSum, permSum, Finset.mul_sum, columnFactor, Finset.sum_smul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [mul_smul_comm, signIdem_mul_permBraid ht π, smul_smul]
    congr 1
    rw [← mul_pow, neg_mul_neg, sq]

/-- What the generators negate, and the sign idempotent takes to `r` times itself, is that
multiple of it. -/
theorem eq_smul_signIdem (ht : Admissible (s ^ 2)) {Y : Hk s n}
    (hY : ∀ i, (T _ _ i : Hk s n) * Y = -Y) {r : K} (hr : r ≠ 0)
    (h1 : signIdem ht n * Y = r • signIdem ht n) : Y = r • signIdem ht n := by
  obtain ⟨c, hc⟩ := exists_mul_eq_smul hY (signIdem ht n)
  have hne : signIdem ht n ≠ 0 := fun h => by
    have h2 := congrArg (seminormalRep ht n) h
    rw [seminormalRep_signIdem, map_zero] at h2
    have h3 := congrFun (congrFun h2 (Std.column n)) (Std.column n)
    rw [Matrix.single_apply_same, Matrix.zero_apply] at h3
    exact one_ne_zero h3
  rw [h1] at hc
  have hc0 : c ≠ 0 := fun h => by
    rw [h, zero_smul] at hc
    exact smul_ne_zero hr hne hc
  have hYe : Y = (c⁻¹ * r) • signIdem ht n := by
    rw [← smul_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hc1 : c⁻¹ * r = r := by
    refine smul_left_injective K hne ?_
    show (c⁻¹ * r) • signIdem ht n = r • signIdem ht n
    conv_rhs => rw [← h1, hYe, mul_smul_comm, (isIdempotentElem_signIdem ht n).eq]
  rw [hYe, hc1]

/-- **The antisymmetriser is a multiple of the sign idempotent.** -/
theorem crossClass_permComb (ht : Admissible (s ^ 2)) (n : ℕ) :
    crossClass s n (permComb (-((s⁻¹ : Kˣ) : K)) n) = columnFactor s n • signIdem ht n :=
  eq_smul_signIdem ht T_mul_crossClass_permComb (columnFactor_ne_zero ht n)
    (signIdem_mul_crossClass_permComb ht n)

/-- **The sign idempotent is the idempotent of the column.** -/
theorem shapeIdem_column (ht : Admissible (s ^ 2)) (n : ℕ) :
    shapeIdem ht n (Std.column n).shape = signIdem ht n := by
  have h : ∃ U : Std n, U.shape = (Std.column n).shape := ⟨Std.column n, rfl⟩
  rw [shapeIdem, dif_pos h, Std.eq_column_of_shape_eq h.choose_spec]
  rfl

end Homfly.ColumnColoured
