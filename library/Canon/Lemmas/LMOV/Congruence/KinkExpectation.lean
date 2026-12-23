/-
The Markov move of a whole bundle of strands at any height.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Crossing

/-!
# The Markov move of a bundle

The trace with parameter `p` of a product through the crossing of the bundle on the strands
`o, …, o + r - 1` with the `r` strands above it is the `r`-th power of the value of a crossing
times the trace with the full twist in place of the crossing.  With the circle this value is
`v⁻¹` for a positive crossing and `v` for a negative one.

## Main results

* `LMOV.Congruence.topEps_slot`: the expectations commute with moving all strands up.
* `LMOV.Congruence.family_mul_slot_bundleCross`, `LMOV.Congruence.family_mul_slot_bundleCross_inv`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.Induced Configuration.Flip

section Tower

variable {R : Type*} [CommRing R] {a b : R}

/-- A slot inside the first strands is the slot. -/
theorem incl_slot {l M N o : ℕ} (h : o + l ≤ M) (h' : M ≤ N) (x : HeckeAlgebraB R a b l) :
    incl a b h' (slot a b M o x) = slot a b N o x := by
  rw [slot_of_le a b h, slot_of_le a b (h.trans h'), incl_incl]

/-- A slot of an element of the first strands of a bundle. -/
theorem slot_incl {l L N o : ℕ} (h : o + L ≤ N) (h' : l ≤ L) (x : HeckeAlgebraB R a b l) :
    slot a b N o (incl a b h' x) = slot a b N o x := by
  have e := slot_slot a b h (show 0 + l ≤ L by omega) x
  rwa [slot_zero_eq_tower h', Nat.add_zero] at e

/-- A slot is linear. -/
theorem slot_smul {l N o : ℕ} (h : o + l ≤ N) (c : R) (x : HeckeAlgebraB R a b l) :
    slot a b N o (c • x) = c • slot a b N o x := by
  rw [slot_of_le a b h, slot_of_le a b h, map_smul, map_smul]

/-- The conditional expectation commutes with moving all strands up. -/
theorem eps_slot (p : R) {o m M : ℕ} (hM : M = o + m) (u : HeckeAlgebraB R a b (m + 1 + 1)) :
    eps p M (slot a b (M + 1 + 1) o u) = slot a b (M + 1) o (eps p m u) := by
  have hup : ∀ x : HeckeAlgebraB R a b (m + 1),
      slot a b (M + 1 + 1) o (up m x) = up M (slot a b (M + 1) o x) := fun x => by
    rw [up, up, slot_incl (by omega), incl_slot (by omega)]
  have hgen : slot a b (M + 1 + 1) o (gen (m + 1) m : HeckeAlgebraB R a b (m + 1 + 1)) =
      gen (M + 1) M := by
    rw [gen_of_lt (Nat.lt_succ_self m), gen_of_lt (Nat.lt_succ_self M),
      slot_T a b (show o + (m + 1 + 1) ≤ M + 1 + 1 by omega)]
    exact congrArg (T a b) (Fin.ext hM.symm)
  induction u using induction_up with
  | hup x => rw [hup, eps_up, eps_up]
  | hmid x y =>
    rw [slot_mul a b (by omega), slot_mul a b (by omega), hup, hup, hgen, eps_mid, eps_mid,
      slot_smul (by omega), slot_mul a b (by omega)]
  | hadd x y hx hy =>
    have e : ∀ {L K : ℕ} (_ : o + L ≤ K) (x y : HeckeAlgebraB R a b L),
        slot a b K o (x + y) = slot a b K o x + slot a b K o y := fun h x y => by
      rw [slot_of_le a b h, slot_of_le a b h, slot_of_le a b h, map_add, map_add]
    rw [e (by omega), map_add, map_add, hx, hy, ← e (by omega)]

/-- The composite of the expectations commutes with moving all strands up. -/
theorem topEps_slot (p : R) (o m : ℕ) :
    ∀ (k : ℕ) (u : HeckeAlgebraB R a b (m + k + 1)),
      topEps p (o + m) k (slot a b (o + m + k + 1) o u) =
        slot a b (o + m + 1) o (topEps p m k u)
  | 0, _ => rfl
  | k + 1, u => by
    rw [topEps_succ, topEps_succ]
    refine (congrArg (topEps p (o + m) k)
      (eps_slot p (show o + m + k = o + (m + k) by omega) u)).trans ?_
    exact topEps_slot p o m k (eps p (m + k) u)

/-- The trace through an element on the top of a slot is the trace with its expectation. -/
theorem family_mul_slot_topEps (p : R) {o m k N : ℕ} (hN : o + m + k + 1 ≤ N)
    (x y : HeckeAlgebraB R a b (o + m + 1)) (u : HeckeAlgebraB R a b (m + k + 1)) :
    family p N (incl a b (show o + m + 1 ≤ N by omega) x * slot a b N o u *
        incl a b (show o + m + 1 ≤ N by omega) y) =
      family p (o + m + 1) (x * slot a b (o + m + 1) o (topEps p m k u) * y) := by
  rw [← incl_incl a b (show o + m + 1 ≤ o + m + k + 1 by omega) hN x,
    ← incl_incl a b (show o + m + 1 ≤ o + m + k + 1 by omega) hN y,
    ← incl_slot (show o + (m + k + 1) ≤ o + m + k + 1 by omega) hN u, ← map_mul, ← map_mul,
    compatible_of_succ a b (family p) (family_incl p) hN, ← family_topEps p (o + m) k,
    topEps_mul_incl, topEps_incl_mul, topEps_slot]

end Tower

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- **The Markov move of a bundle**, positive crossing. -/
theorem family_mul_slot_bundleCross (p : R) {o r M N : ℕ} (hM : o + r = M)
    (hN : o + (r + r) ≤ N) (x y : Hk s M) :
    family p N (incl _ _ (show M ≤ N by omega) x *
        slot _ _ N o (bundleCross s (r + r) r r : Hk s (r + r)) *
          incl _ _ (show M ≤ N by omega) y) =
      crossValue s p ^ r *
        family p M (x * slot _ _ M o (bundleTwist s r : Hk s r) * y) := by
  subst hM
  obtain rfl | ⟨m, rfl⟩ : r = 0 ∨ ∃ m, r = m + 1 :=
    (Nat.eq_zero_or_pos r).imp_right fun h => ⟨r - 1, by omega⟩
  · rw [bundleCross, ArtinFamily.blockProd_zero_right, map_one, Units.val_one, bundleTwist,
      pow_zero, pow_zero, Units.val_one, slot_of_le _ _ (show o + (0 + 0) ≤ N by omega),
      slot_of_le _ _ (show o + 0 ≤ o + 0 from le_rfl)]
    simp only [map_one, mul_one, one_mul]
    rw [← map_mul, compatible_of_succ _ _ (family p) (family_incl p)]
  rw [← slot_incl (show o + (m + (m + 1) + 1) ≤ N by omega)
      (show m + 1 + (m + 1) ≤ m + (m + 1) + 1 by omega),
    incl_bundleCross s (show m + 1 + (m + 1) = m + (m + 1) + 1 by omega)]
  refine (family_mul_slot_topEps p (show o + m + (m + 1) + 1 ≤ N by omega) x y _).trans ?_
  rw [topEps_bundleCross, slot_smul (show o + (m + 1) ≤ o + m + 1 by omega), mul_smul_comm,
    smul_mul_assoc, map_smul, smul_eq_mul]
  rfl

/-- **The Markov move of a bundle**, negative crossing. -/
theorem family_mul_slot_bundleCross_inv (p : R) {o r M N : ℕ} (hM : o + r = M)
    (hN : o + (r + r) ≤ N) (x y : Hk s M) :
    family p N (incl _ _ (show M ≤ N by omega) x *
        slot _ _ N o ((bundleCross s (r + r) r r)⁻¹ : (Hk s (r + r))ˣ).val *
          incl _ _ (show M ≤ N by omega) y) =
      crossInvValue s p ^ r *
        family p M (x * slot _ _ M o ((bundleTwist s r)⁻¹ : (Hk s r)ˣ).val * y) := by
  subst hM
  obtain rfl | ⟨m, rfl⟩ : r = 0 ∨ ∃ m, r = m + 1 :=
    (Nat.eq_zero_or_pos r).imp_right fun h => ⟨r - 1, by omega⟩
  · rw [bundleCross, ArtinFamily.blockProd_zero_right, map_one, inv_one, Units.val_one,
      bundleTwist, pow_zero, pow_zero, inv_one, Units.val_one,
      slot_of_le _ _ (show o + (0 + 0) ≤ N by omega),
      slot_of_le _ _ (show o + 0 ≤ o + 0 from le_rfl)]
    simp only [map_one, mul_one, one_mul]
    rw [← map_mul, compatible_of_succ _ _ (family p) (family_incl p)]
  rw [← slot_incl (show o + (m + (m + 1) + 1) ≤ N by omega)
      (show m + 1 + (m + 1) ≤ m + (m + 1) + 1 by omega),
    incl_bundleCross_inv s (show m + 1 + (m + 1) = m + (m + 1) + 1 by omega)]
  refine (family_mul_slot_topEps p (show o + m + (m + 1) + 1 ≤ N by omega) x y _).trans ?_
  rw [topEps_bundleCross_inv, slot_smul (show o + (m + 1) ≤ o + m + 1 by omega), mul_smul_comm,
    smul_mul_assoc, map_smul, smul_eq_mul]
  rfl

end LMOV.Congruence
