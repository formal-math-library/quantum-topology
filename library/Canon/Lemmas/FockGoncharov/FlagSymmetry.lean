/-
The cyclic symmetries of the vertex and edge functions of flags.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cyclic symmetries of the vertex and edge functions

A cyclic shift of the blocks of a minor multiplies it by the sign of a rotation of its rows, and
these signs cancel in the vertex and in the edge functions.

## Main statements

* `HigherTeichmuller.wedgeMinor_shift`: a minor with its first block moved to the end.
* `FockGoncharov.vertexCoordinate_cyclic`: `X_{b,c,a}(Y, Z, X) = X_{a,b,c}(X, Y, Z)`.
* `FockGoncharov.edgeCoordinate_shift`: `X_{b,a}(Z, T, X, Y) = X_{a,b}(X, Y, Z, T)`.
-/

open Matrix Equiv

namespace HigherTeichmuller

variable {K : Type*} [Field K] {m k : ℕ}

theorem finRotate_pow_val (j : Fin m) (n : ℕ) :
    (((finRotate m) ^ n) j : ℕ) = ((j : ℕ) + n) % m := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
    simp [Nat.add_mod, ← add_assoc]

/-- Moving the first block of a minor to the end rotates its rows. -/
theorem wedgeMinor_shift (x : Fin (k + 1) → Fin m → Fin m → K) (a : Fin (k + 1) → ℕ) :
    wedgeMinor (fun p => x (p + 1)) (fun p => a (p + 1)) =
      ((Perm.sign ((finRotate m) ^ a 0) : ℤ) : K) * wedgeMinor x a := by
  have hsum : ∑ p, a (p + 1) = ∑ p, a p := Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 1))) a
  by_cases h : ∑ i, a i = m
  swap
  · simp [wedgeMinor, hsum, h]
  have h' : ∑ p, a (p + 1) = m := hsum.trans h
  simp only [wedgeMinor, dif_pos h, dif_pos h']
  rw [← det_permute]
  congr 1
  ext j c
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id]
  set e := (finSigmaFinEquiv (n := a)).trans (finCongr h) with he
  set e' := (finSigmaFinEquiv (n := fun p => a (p + 1))).trans (finCongr h') with he'
  obtain ⟨⟨p, q⟩, rfl⟩ := e'.surjective j
  have hval : ∀ r, (e r : ℕ) = ∑ t : Fin r.1, a (Fin.castLE r.1.2.le t) + r.2 := fun r =>
    finSigmaFinEquiv_apply r
  have hval' : ∀ r, (e' r : ℕ) = ∑ t : Fin r.1, a (Fin.castLE r.1.2.le t + 1) + r.2 := fun r =>
    finSigmaFinEquiv_apply r
  have hrot : ((finRotate m) ^ a 0) (e' ⟨p, q⟩) = e ⟨p + 1, q⟩ := by
    apply Fin.ext
    rw [finRotate_pow_val, hval, hval']
    induction p using Fin.lastCases with
    | last =>
      have h1 : ∑ t : Fin k, a (t.castSucc + 1) + a 0 = m := by
        rw [← h', Fin.sum_univ_castSucc, Fin.last_add_one]
      have h2 : (q : ℕ) < a 0 := by
        have h3 := q.2
        simpa [Fin.last_add_one] using h3
      have h4 : ((Fin.last k + 1 : Fin (k + 1)) : ℕ) = 0 := by simp
      have h5 : ∑ t : Fin ((Fin.last k + 1 : Fin (k + 1)) : ℕ),
          a (Fin.castLE (Fin.last k + 1).2.le t) = 0 :=
        Finset.sum_eq_zero fun t _ => absurd t.2 (by omega)
      rw [h5, zero_add]
      show (∑ t : Fin k, a (t.castSucc + 1) + (q : ℕ) + a 0) % m = q
      rw [show ∑ t : Fin k, a (t.castSucc + 1) + (q : ℕ) + a 0 = q + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    | cast i =>
      have h4 : ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.coeSucc_eq_succ, Fin.val_succ]
      have hlt : (i : ℕ) + 1 ≤ k + 1 := by omega
      have h5 : ∑ t : Fin ((i.castSucc + 1 : Fin (k + 1)) : ℕ),
          a (Fin.castLE (i.castSucc + 1).2.le t) =
            a 0 + ∑ t : Fin (i.castSucc : ℕ), a (Fin.castLE (i.castSucc).2.le t + 1) := by
        rw [← Equiv.sum_comp (finCongr h4).symm, Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_congr rfl fun t _ => congrArg a (Fin.ext ?_)
        have := t.2
        simp [Fin.val_add, Nat.mod_eq_of_lt (show (t : ℕ) + 1 < k + 1 by omega)]
      rw [h5]
      have h6 := (e ⟨i.castSucc + 1, q⟩).2
      rw [hval, h5] at h6
      rw [Nat.mod_eq_of_lt (by simp only at h6 ⊢; omega)]
      simp only
      omega
  have hs : finSigmaFinEquiv.symm (Fin.cast h'.symm (e' ⟨p, q⟩)) = ⟨p, q⟩ :=
    e'.symm_apply_apply _
  have hs' : finSigmaFinEquiv.symm (Fin.cast h.symm (((finRotate m) ^ a 0) (e' ⟨p, q⟩))) =
      ⟨p + 1, q⟩ := by
    rw [hrot]
    exact e.symm_apply_apply _
  have hle : ∀ r, a r ≤ m := fun r =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ r)).trans h.le
  exact (congrArg (fun r : (r : Fin (k + 1)) × Fin (a (r + 1)) =>
      x (r.1 + 1) (Fin.castLE (hle _) r.2) c) hs).trans
    (congrArg (fun r : (r : Fin (k + 1)) × Fin (a r) =>
      x r.1 (Fin.castLE (hle _) r.2) c) hs').symm

end HigherTeichmuller

namespace FockGoncharov

open HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

theorem sign_rotate_ne_zero (n : ℕ) : ((Perm.sign ((finRotate m) ^ n) : ℤ) : K) ≠ 0 := by
  rcases Int.units_eq_one_or (Perm.sign ((finRotate m) ^ n)) with h | h <;> simp [h]

/-- The vertex function is invariant under cyclic shifts of the flags and indices together. -/
theorem vertexCoordinate_cyclic (F : Fin 3 → Flag K m) (a : Fin 3 → ℕ) :
    vertexCoordinate (fun p => F (p + 1)) (fun p => a (p + 1)) = vertexCoordinate F a := by
  simp only [vertexCoordinate, vertexXRatio]
  set x := fun i => flagFrame (F i) with hx
  have key : ∀ b b' : Fin 3 → ℕ, (∀ p, b' p = b (p + 1)) →
      wedgeMinor (fun p => flagFrame (F (p + 1))) b' =
        ((Perm.sign ((finRotate m) ^ b 0) : ℤ) : K) * wedgeMinor x b := fun b b' h => by
    rw [show b' = fun p => b (p + 1) from funext h, ← wedgeMinor_shift]
  rw [key (a - Pi.single 1 1 + Pi.single 2 1) _ fun p => by fin_cases p <;> simp,
    key (a - Pi.single 2 1 + Pi.single 0 1) _ fun p => by fin_cases p <;> simp,
    key (a - Pi.single 0 1 + Pi.single 1 1) _ fun p => by fin_cases p <;> simp,
    key (a + Pi.single 1 1 - Pi.single 2 1) _ fun p => by fin_cases p <;> simp,
    key (a + Pi.single 2 1 - Pi.single 0 1) _ fun p => by fin_cases p <;> simp,
    key (a + Pi.single 0 1 - Pi.single 1 1) _ fun p => by fin_cases p <;> simp]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq,
    not_false_eq_true, Pi.single_eq_of_ne, add_zero, tsub_zero]
  have h := fun n => sign_rotate_ne_zero (K := K) (m := m) n
  field_simp [h]

/-- The edge function is invariant under the twisted cyclic shift: reading the edge from its
other end exchanges the two indices. -/
theorem edgeCoordinate_shift (F : Fin 4 → Flag K m) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate ![F 2, F 3, F 0, F 1] (m - a) = edgeCoordinate F a := by
  simp only [edgeCoordinate, edgeXRatio, show m - (m - a) = a by omega]
  set b := m - a with hb
  set x := fun i => flagFrame (F i) with hx
  set s : ℕ → K := fun n => ((Perm.sign ((finRotate m) ^ n) : ℤ) : K)
  have key : ∀ c : Fin 4 → ℕ,
      wedgeMinor (fun p => flagFrame (![F 2, F 3, F 0, F 1] p)) ![c 2, c 3, c 0, c 1] =
        s (c 0 + c 1) * wedgeMinor x c := fun c => by
    have h1 : (fun p => flagFrame (![F 2, F 3, F 0, F 1] p)) = fun p => x (p + 1 + 1) := by
      funext p; fin_cases p <;> rfl
    have h2 : ![c 2, c 3, c 0, c 1] = fun p => c (p + 1 + 1) := by
      funext p; fin_cases p <;> rfl
    rw [h1, h2, wedgeMinor_shift (fun p => x (p + 1)) (fun p => c (p + 1)), wedgeMinor_shift x c]
    simp only [s, pow_add, map_mul, Units.val_mul, Int.cast_mul, zero_add]
    ring
  have k1 := key ![a - 1, 1, b, 0]
  have k2 := key ![a, 0, b - 1, 1]
  have k3 := key ![a, 1, b - 1, 0]
  have k4 := key ![a - 1, 0, b, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k1 k2 k3 k4
  rw [k1, k2, k3, k4]
  have hsq : s (a - 1 + 1) * s (a + 0) = s (a + 1) * s (a - 1 + 0) := by
    simp only [s, ← Int.cast_mul, ← Units.val_mul, ← map_mul, ← pow_add]
    rw [show a - 1 + 1 + (a + 0) = a + 1 + (a - 1 + 0) by omega]
  have h3 : s (a + 1) ≠ 0 := sign_rotate_ne_zero _
  have h4 : s (a - 1 + 0) ≠ 0 := sign_rotate_ne_zero _
  rw [mul_mul_mul_comm, mul_mul_mul_comm (s (a + 1)), hsq,
    mul_div_mul_left _ _ (mul_ne_zero h3 h4)]
  ring

end FockGoncharov
