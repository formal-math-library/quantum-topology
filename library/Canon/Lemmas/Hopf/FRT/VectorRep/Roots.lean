/-
The simple roots of types B, C and D in orthogonal coordinates.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Lemmas.Hopf.FRT.VectorRep.Uq
import Mathlib.Tactic.LinearCombination

/-!
# The simple roots of types B, C and D

The form of the Cartan datum of a classical series other than `A` is the scaled dot product of
the simple roots. Differences and Serre combinations of two different simple roots are longer
than differences of two weights of the vector representation, except at the fork of type D.

* `ClassicalSeries.form_eq`: the form of the datum.
* `ClassicalSeries.isTooFar_sub`, `ClassicalSeries.isTooFar_serre`: the two length bounds.
-/

open Matrix QuantumGroup QuantumGroup.VectorRep

namespace ClassicalSeries

variable {S : ClassicalSeries} {n : ℕ}

/-- The series other than type A. -/
theorem eq_B_or_C_or_D (hS : S ≠ A) : S = B ∨ S = C ∨ S = D := by
  rcases S with _ | _ | _
  · exact absurd rfl hS
  · rename_i o
    cases o
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Outside type A the rank is the parameter. -/
theorem rank_eq (hS : S ≠ A) : S.rank n = n := by
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;> rfl

/-- An index of a simple root is less than the parameter. -/
theorem lt_of_rankIndex (hS : S ≠ A) (i : Fin (S.rank n)) : (i : ℕ) < n := by
  have := i.isLt
  have := rank_eq (n := n) hS
  omega

/-- The simple roots along the chain. -/
theorem simpleRoot_of_lt {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n) (l : Fin n) :
    S.simpleRoot n i l =
      (if (l : ℕ) = i then 1 else 0) - (if (l : ℕ) = i + 1 then 1 else 0) :=
  if_pos hi

/-- The last simple root. -/
theorem simpleRoot_last (hS : S ≠ A) {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 = n) (l : Fin n) :
    S.simpleRoot n i l =
      if S = B then (if (l : ℕ) + 1 = n then 1 else 0)
      else if S = C then (if (l : ℕ) + 1 = n then 2 else 0)
      else if n ≤ (l : ℕ) + 2 then 1 else 0 := by
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;> simp_all [simpleRoot]

/-- The dot product with a simple root along the chain. -/
theorem simpleRoot_dotProduct_of_lt {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n) (f : Fin n → ℤ) :
    S.simpleRoot n i ⬝ᵥ f = f ⟨i, by omega⟩ - f ⟨i + 1, hi⟩ := by
  simp only [dotProduct, simpleRoot_of_lt hi, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem ⟨(i : ℕ), by omega⟩ (Finset.mem_univ _) ?_,
    Finset.sum_eq_single_of_mem ⟨(i : ℕ) + 1, hi⟩ (Finset.mem_univ _) ?_, if_pos rfl, if_pos rfl]
  all_goals
    intro b _ hb
    rw [Ne, Fin.ext_iff] at hb
    exact if_neg hb

/-- The dot product with the last simple root of types B and C. -/
theorem simpleRoot_dotProduct_last (hS : S = B ∨ S = C) {i : Fin (S.rank n)}
    (hi : (i : ℕ) + 1 = n) (f : Fin n → ℤ) :
    S.simpleRoot n i ⬝ᵥ f = (if S = B then 1 else 2) * f ⟨i, by omega⟩ := by
  have hA : S ≠ A := by rcases hS with rfl | rfl <;> exact fun h => by cases h
  simp only [dotProduct, simpleRoot_last hA hi]
  rw [Finset.sum_eq_single_of_mem ⟨(i : ℕ), by omega⟩ (Finset.mem_univ _) ?_]
  · rcases hS with rfl | rfl <;> simp [hi]
  · intro b _ hb
    rw [Ne, Fin.ext_iff] at hb
    simp only at hb
    rcases hS with rfl | rfl <;> simp [show ¬(b : ℕ) + 1 = n by omega]

/-- The dot product with the last simple root of type D. -/
theorem simpleRoot_dotProduct_fork (hS : S = D) {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 = n)
    (hn : 2 ≤ n) (f : Fin n → ℤ) :
    S.simpleRoot n i ⬝ᵥ f = f ⟨i - 1, by omega⟩ + f ⟨i, by omega⟩ := by
  subst hS
  simp only [dotProduct, simpleRoot_last (S := D) (fun h => by cases h) hi]
  rw [Finset.sum_eq_add_of_mem (⟨(i : ℕ) - 1, by omega⟩ : Fin n) ⟨(i : ℕ), by omega⟩
    (Finset.mem_univ _) (Finset.mem_univ _) (by rw [Ne, Fin.ext_iff]; simp; omega) ?_]
  · simp [show n ≤ (i : ℕ) - 1 + 2 by omega, show n ≤ (i : ℕ) + 2 by omega]
  · intro b _ hb
    rw [Ne, Fin.ext_iff, Ne, Fin.ext_iff] at hb
    simp only at hb
    simp [show ¬n ≤ (b : ℕ) + 2 by omega]

/-- The Cartan matrix of type B. -/
theorem cartan_B (i j : Fin (B.rank n)) : (B.cartanDatum n).cartan i j =
    if (j : ℕ) = i then 2 else if (j : ℕ) + 1 = i then (if (i : ℕ) = n - 1 then -2 else -1)
      else if (i : ℕ) + 1 = j then -1 else 0 := by
  have key : ∀ a b : Fin n, CartanMatrix.B n a b = if (a : ℕ) = b then 2 else
      if (a : ℕ) + 1 = b then (if (b : ℕ) = n - 1 then -2 else -1)
      else if (b : ℕ) + 1 = a then -1 else 0 := fun a b => by simp [CartanMatrix.B, Fin.ext_iff]
  exact key j i

/-- The Cartan matrix of type C. -/
theorem cartan_C (i j : Fin (C.rank n)) : (C.cartanDatum n).cartan i j =
    if (j : ℕ) = i then 2 else if (j : ℕ) + 1 = i then -1
      else if (i : ℕ) + 1 = j then (if (j : ℕ) = n - 1 then -2 else -1) else 0 := by
  have key : ∀ a b : Fin n, CartanMatrix.C n a b = if (a : ℕ) = b then 2 else
      if (a : ℕ) + 1 = b then -1 else if (b : ℕ) + 1 = a then
        (if (a : ℕ) = n - 1 then -2 else -1) else 0 := fun a b => by
    simp [CartanMatrix.C, Fin.ext_iff]
  exact key j i

/-- The Cartan matrix of type D, of rank at least two. -/
theorem cartan_D (i j : Fin (D.rank n)) : (D.cartanDatum n).cartan i j =
    if (i : ℕ) = j then 2 else
      if 3 ≤ n ∧ ((i : ℕ) + 1 = j ∧ (j : ℕ) + 2 < n ∨ (j : ℕ) + 1 = i ∧ (i : ℕ) + 2 < n ∨
        (i : ℕ) + 3 = n ∧ n ≤ (j : ℕ) + 2 ∨ (j : ℕ) + 3 = n ∧ n ≤ (i : ℕ) + 2) then -1
      else 0 := by
  have key : ∀ a b : Fin n, CartanMatrix.D n a b = if (a : ℕ) = b then 2 else
      if 3 ≤ n ∧ ((a : ℕ) + 1 = b ∧ (b : ℕ) + 2 < n ∨ (b : ℕ) + 1 = a ∧ (a : ℕ) + 2 < n ∨
        (a : ℕ) + 3 = n ∧ n ≤ (b : ℕ) + 2 ∨ (b : ℕ) + 3 = n ∧ n ≤ (a : ℕ) + 2) then -1
      else 0 := fun a b => by
    have := a.isLt
    have := b.isLt
    simp only [CartanMatrix.D, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  exact key i j

/-- The form of the Cartan datum is the scaled dot product of the simple roots. -/
theorem form_eq (hS : S ≠ A) (hn : S.minParam ≤ n) (i j : Fin (S.rank n)) :
    ((S.cartanDatum n).d i : ℤ) * (S.cartanDatum n).cartan i j =
      (S.scale : ℤ) * (S.simpleRoot n i ⬝ᵥ S.simpleRoot n j) := by
  have hil := lt_of_rankIndex hS i
  have hjl := lt_of_rankIndex hS j
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
  all_goals
    simp only [minParam] at hn
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
  all_goals
    first
      | rw [simpleRoot_dotProduct_of_lt hi]
      | rw [simpleRoot_dotProduct_last (Or.inl rfl) hi]
      | rw [simpleRoot_dotProduct_last (Or.inr rfl) hi]
      | rw [simpleRoot_dotProduct_fork rfl hi hn]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjl) with hj | hj
    all_goals
      first
        | simp only [simpleRoot_of_lt hj]
        | simp only [simpleRoot_last hS hj, reduceCtorEq, orthogonal.injEq, Bool.false_eq_true,
            if_true, if_false]
      simp only [cartan_B, cartan_C, cartan_D, scale, reduceCtorEq, if_true, if_false]
      simp only [cartanDatum, symmetrizer]
      split_ifs <;> push_cast <;> omega

/-- The first vanishing of a coordinate: a witness on three coordinates. -/
theorem isTooFar_triple {c : Fin n → ℤ} {a b e : ℕ} (ha : a < n) (hb : b < n) (he : e < n)
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (h : 3 ≤ |c ⟨a, ha⟩| + |c ⟨b, hb⟩| + |c ⟨e, he⟩|) : IsTooFar c :=
  Or.inl ⟨_, _, _, fun q => hab (Fin.ext_iff.1 q), fun q => hae (Fin.ext_iff.1 q),
    fun q => hbe (Fin.ext_iff.1 q), h⟩

/-- A witness on two coordinates. -/
theorem isTooFar_pair {c : Fin n → ℤ} {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (h : 3 ≤ |c ⟨a, ha⟩| + |c ⟨b, hb⟩|) : IsTooFar c :=
  Or.inr ⟨_, _, fun q => hab (Fin.ext_iff.1 q), h⟩

/-- The difference of two simple roots is too long, except at the fork. -/
theorem isTooFar_sub (hS : S ≠ A) (hn : S.minParam ≤ n) {i j : Fin (S.rank n)}
    (hij : (i : ℕ) < j) (hfork : ¬(S = D ∧ (i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n)) :
    IsTooFar (S.simpleRoot n i - S.simpleRoot n j) := by
  have hjl := lt_of_rankIndex hS j
  have hi : (i : ℕ) + 1 < n := by omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hij' | hij' <;>
    simp only [Nat.succ_eq_add_one] at hij'
  · refine isTooFar_pair (a := i) (b := i + 1) (by omega) hi (by omega) ?_
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjl) with hj | hj
    · simp only [Pi.sub_apply, simpleRoot_of_lt hi, simpleRoot_of_lt hj]
      simp (disch := omega) [if_pos, if_neg]
    · simp only [Pi.sub_apply, simpleRoot_of_lt hi, simpleRoot_last hS hj]
      rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
        simp (disch := omega) [if_pos, if_neg] at *
      all_goals omega
  · refine isTooFar_triple (a := i) (b := i + 1) (e := j) (by omega) hi hjl (by omega) (by omega)
      (by omega) ?_
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjl) with hj | hj
    · simp only [Pi.sub_apply, simpleRoot_of_lt hi, simpleRoot_of_lt hj]
      simp (disch := omega) [if_pos, if_neg]
    · simp only [Pi.sub_apply, simpleRoot_last hS hj, simpleRoot_of_lt hi]
      rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
        simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_true, if_false] at * <;>
        split_ifs <;>
        norm_num <;> omega

/-- The Serre combination of two simple roots is too long, except at the fork. -/
theorem isTooFar_serre (hS : S ≠ A) (hn : S.minParam ≤ n) {i j : Fin (S.rank n)}
    (hij : (i : ℕ) ≠ j) (hfork : ¬(S = D ∧ (i : ℕ) + 2 = n ∧ (j : ℕ) + 1 = n))
    (hfork' : ¬(S = D ∧ (j : ℕ) + 2 = n ∧ (i : ℕ) + 1 = n)) :
    IsTooFar ((S.cartanDatum n).serreExp i j • S.simpleRoot n i + S.simpleRoot n j) := by
  have hil := lt_of_rankIndex hS i
  have hjl := lt_of_rankIndex hS j
  have hm : ((S.cartanDatum n).serreExp i j : ℤ) = 1 - (S.cartanDatum n).cartan i j := by
    have := (S.cartanDatum n).cartan_nonpos i j (fun h => hij (congrArg Fin.val h))
    unfold CartanDatum.serreExp
    omega
  have hval : ∀ l, ((S.cartanDatum n).serreExp i j • S.simpleRoot n i + S.simpleRoot n j) l =
      (1 - (S.cartanDatum n).cartan i j) * S.simpleRoot n i l + S.simpleRoot n j l := fun l => by
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, hm]
  rcases (show (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∧ (i : ℕ) + 1 < n ∨
    (j : ℕ) + 1 = i ∧ (i : ℕ) + 1 = n ∨ (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i by omega)
    with h | h | h | h | h
  case' inl => refine isTooFar_pair (a := i) (b := j) hil hjl hij ?_
  case' inr.inl =>
    refine isTooFar_triple (a := j) (b := i) (e := i + 1) hjl hil h.2 ?_ ?_ ?_ ?_
  case' inr.inr.inl => refine isTooFar_pair (a := j) (b := i) hjl hil hij.symm ?_
  case' inr.inr.inr.inl =>
    refine isTooFar_triple (a := i) (b := i + 1) (e := j) hil (by omega) hjl ?_ ?_ ?_ ?_
  case' inr.inr.inr.inr =>
    refine isTooFar_triple (a := j) (b := j + 1) (e := i) hjl (by omega) hil ?_ ?_ ?_ ?_
  all_goals try omega
  all_goals
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi <;>
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjl) with hj | hj <;>
      (try (exfalso; omega)) <;>
      simp only [hval] <;>
      (first | simp only [simpleRoot_of_lt hi] | simp only [simpleRoot_last hS hi]) <;>
      (first | simp only [simpleRoot_of_lt hj] | simp only [simpleRoot_last hS hj]) <;>
      rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
      simp (disch := omega) only [reduceCtorEq, orthogonal.injEq,
        Bool.false_eq_true, if_true, if_false, if_pos, if_neg, cartan_B,
        cartan_C, cartan_D, minParam, true_and, false_and, not_false_eq_true] at * <;>
      (try omega) <;> (try split_ifs) <;> norm_num <;> omega

/-- The two roots at the fork of type D are orthogonal. -/
theorem serreExp_fork {i j : Fin (D.rank n)} (hi : (i : ℕ) + 2 = n)
    (hj : (j : ℕ) + 1 = n) : (D.cartanDatum n).serreExp i j = 1 := by
  rw [CartanDatum.serreExp, cartan_D]
  split_ifs <;> omega

/-- The two roots at the fork of type D are orthogonal, in the other order. -/
theorem serreExp_fork' {i j : Fin (D.rank n)} (hi : (i : ℕ) + 2 = n)
    (hj : (j : ℕ) + 1 = n) : (D.cartanDatum n).serreExp j i = 1 := by
  rw [CartanDatum.serreExp, cartan_D]
  split_ifs <;> omega

end ClassicalSeries
