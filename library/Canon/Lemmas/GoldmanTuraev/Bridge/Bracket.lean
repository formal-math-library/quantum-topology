/-
Goldman's bracket of two words as the derivation of the exponential field.
-/
import Canon.Lemmas.GoldmanTuraev.Bridge.Cut

/-!
# The bridge for the bracket

The image of the gap formula of Goldman's bracket of `w` and `v` is minus the class of what the
exponential field of the gradient of the value of `w` does to the value of `v`.  The cuts give for
every pair of gaps the linking of the four sides, up to an error at equal sides, and the errors
cancel between neighbouring pairs of gaps, which give conjugate loops.

## Main results

* `GoldmanTuraev.linearCombination_bracket`: the bridge.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion

variable {n : ℕ}

namespace Gap

/-- `1` if the ray of the side `s` lies before the side `t`. -/
def step (s t : ℤ) : ℤ :=
  if 2 * (s / 2) < t then 1 else 0

/-- The error of `step` at equal sides. -/
def sideError (s t : ℤ) : ℤ :=
  if s = t then (if s % 2 = 0 then 1 else -1) else 0

theorem sign_sub_eq (s t : ℤ) :
    (SignType.sign (t - s) : ℤ) = 2 * step s t - 1 + sideError s t := by
  unfold step sideError
  rcases lt_trichotomy (t - s) 0 with h | h | h
  · rw [sign_neg h, if_neg (by omega : ¬ s = t)]
    split_ifs <;> simp only [SignType.coe_neg_one] <;> omega
  · rw [h, sign_zero, if_pos (by omega : s = t)]
    split_ifs <;> simp only [SignType.coe_zero] <;> omega
  · rw [sign_pos h, if_neg (by omega : ¬ s = t)]
    split_ifs <;> simp only [SignType.coe_one] <;> omega

/-- The crossing number of two pieces by the rays before the sides. -/
theorem linking_eq (a b c d : ℤ) :
    linking a b c d = -2 * (step b d - step a d - step b c + step a c) -
      (sideError b d - sideError a d - sideError b c + sideError a c) := by
  rw [linking, sign_sub_eq, sign_sub_eq, sign_sub_eq, sign_sub_eq]
  ring

/-- The inverse letter. -/
def invLetter (l : Letter n) : Letter n :=
  (l.1, !l.2)

theorem entry_inj {l l' : Letter n} (h : entry l = entry l') : l = l' := by
  rcases l with ⟨i, _ | _⟩ <;> rcases l' with ⟨j, _ | _⟩ <;>
    simp [entry, Fin.ext_iff] at h ⊢ <;> omega

theorem sideError_exit_exit (l l' : Letter n) :
    sideError (exit l) (exit l') = -sideError (entry l) (entry l') := by
  rcases l with ⟨i, _ | _⟩ <;> rcases l' with ⟨j, _ | _⟩ <;>
    simp only [sideError, exit, entry, if_true, Bool.false_eq_true, if_false] <;>
    split_ifs <;> omega

theorem sideError_exit_entry (l l' : Letter n) :
    sideError (exit l) (entry l') = -sideError (entry l) (exit l') := by
  rcases l with ⟨i, _ | _⟩ <;> rcases l' with ⟨j, _ | _⟩ <;>
    simp only [sideError, exit, entry, if_true, Bool.false_eq_true, if_false] <;>
    split_ifs <;> omega

theorem eq_invLetter_of_sideError {l l' : Letter n} (h : sideError (entry l) (exit l') ≠ 0) :
    l' = invLetter l := by
  rcases l with ⟨i, _ | _⟩ <;> rcases l' with ⟨j, _ | _⟩ <;>
    simp [sideError, exit, entry, invLetter, Fin.ext_iff] at h ⊢ <;> omega

theorem eq_of_sideError {l l' : Letter n} (h : sideError (entry l) (entry l') ≠ 0) : l' = l := by
  refine (entry_inj ?_).symm
  by_contra hne
  exact h (if_neg hne)

/-- The gap after the gap `P`. -/
def next (w : List (Letter n)) (P : Fin w.length) : Fin w.length :=
  ⟨(P + 1) % w.length, Nat.mod_lt _ P.pos⟩

theorem next_bijective (w : List (Letter n)) : Function.Bijective (next w) := by
  refine Finite.injective_iff_bijective.1 fun P Q h => Fin.ext ?_
  have h' : ((P : ℕ) + 1) % w.length = ((Q : ℕ) + 1) % w.length := congrArg Fin.val h
  have h'' : (P : ℕ) ≡ Q [MOD w.length] := Nat.ModEq.add_right_cancel' 1 h'
  exact Nat.ModEq.eq_of_lt_of_lt h'' P.isLt Q.isLt

theorem sum_next {M : Type*} [AddCommMonoid M] (w : List (Letter n)) (f : Fin w.length → M) :
    ∑ P, f (next w P) = ∑ P, f P :=
  (next_bijective w).sum_comp f

theorem gapStart_next (w : List (Letter n)) (P : Fin w.length) :
    gapStart w (next w P) = exit w[P.val] := by
  unfold gapStart next
  congr 1
  congr 1
  change ((P + 1) % w.length + (w.length - 1)) % w.length = (P : ℕ)
  have hP := P.isLt
  rcases (Nat.lt_or_eq_of_le (show (P : ℕ) + 1 ≤ w.length by omega)) with h | h
  · rw [Nat.mod_eq_of_lt h, show (P : ℕ) + 1 + (w.length - 1) = P + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hP]
  · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem rotate_next (w : List (Letter n)) (P : Fin w.length) :
    w.rotate (next w P) = w.rotate (P + 1) :=
  List.rotate_mod w _

/-- The group element of the word read from the gap `P`. -/
abbrev turn (w : List (Letter n)) (P : Fin w.length) : FreeGroup (Fin n) :=
  FreeGroup.mk (w.rotate P)

/-- Turning by a letter conjugates. -/
theorem turn_next (w : List (Letter n)) (P : Fin w.length) :
    turn w (next w P) = (letterElt w[P.val])⁻¹ * turn w P * letterElt w[P.val] := by
  have h : FreeGroup.mk (w.rotate P) = letterElt w[P.val] *
      (FreeGroup.mk (w.drop (P + 1)) * FreeGroup.mk (w.take P)) := by
    rw [List.rotate_eq_drop_append_take P.isLt.le, List.drop_eq_getElem_cons P.isLt,
      List.cons_append, mk_cons, ← FreeGroup.mul_mk]
  rw [turn, turn, rotate_next, List.rotate_eq_drop_append_take P.isLt, h,
    List.take_succ_eq_append_getElem P.isLt, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  simp only [letterElt]
  group

theorem letterElt_invLetter (l : Letter n) : letterElt (invLetter l) = (letterElt l)⁻¹ := by
  simp [letterElt, FreeGroup.inv_mk, FreeGroup.invRev, invLetter]

/-- The two gaps before and after a common letter give conjugate loops. -/
theorem mk_turn_next_next {w v : List (Letter n)} {P : Fin w.length} {Q : Fin v.length}
    (h : v[Q.val] = w[P.val]) :
    ConjClasses.mk (turn w (next w P) * turn v (next v Q)) =
      ConjClasses.mk (turn w P * turn v Q) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨letterElt w[P.val], ?_⟩
  rw [turn_next, turn_next, h]
  group

/-- The gaps at two opposite crossings give conjugate loops. -/
theorem mk_turn_next_swap {w v : List (Letter n)} {P : Fin w.length} {Q : Fin v.length}
    (h : v[Q.val] = invLetter w[P.val]) :
    ConjClasses.mk (turn w (next w P) * turn v Q) =
      ConjClasses.mk (turn w P * turn v (next v Q)) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨letterElt w[P.val], ?_⟩
  rw [turn_next, turn_next, h, letterElt_invLetter]
  group

/-- **The errors at equal sides cancel.** -/
theorem sum_sideError_eq_zero {M : Type*} [AddCommGroup M] (w v : List (Letter n))
    (Z : ConjClasses (FreeGroup (Fin n)) → M) :
    ∑ P : Fin w.length, ∑ Q : Fin v.length,
      (sideError (gapEnd w P) (gapEnd v Q) - sideError (gapStart w P) (gapEnd v Q) -
        sideError (gapEnd w P) (gapStart v Q) + sideError (gapStart w P) (gapStart v Q)) •
          Z (ConjClasses.mk (turn w P * turn v Q)) = 0 := by
  simp only [add_smul, sub_smul, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ P : Fin w.length, ∑ Q : Fin v.length,
      sideError (gapStart w P) (gapStart v Q) • Z (ConjClasses.mk (turn w P * turn v Q)) =
      -∑ P : Fin w.length, ∑ Q : Fin v.length,
      sideError (gapEnd w P) (gapEnd v Q) • Z (ConjClasses.mk (turn w P * turn v Q)) := by
    rw [← sum_next w, ← sum_neg_distrib]
    refine sum_congr rfl fun P _ => ?_
    rw [← sum_next v, ← sum_neg_distrib]
    refine sum_congr rfl fun Q _ => ?_
    rw [gapStart_next, gapStart_next, sideError_exit_exit, neg_smul]
    by_cases h : sideError (entry w[P.val]) (entry v[Q.val]) = 0
    · simp [gapEnd, h]
    · rw [mk_turn_next_next (eq_of_sideError h)]
      rfl
  have h2 : ∑ P : Fin w.length, ∑ Q : Fin v.length,
      sideError (gapStart w P) (gapEnd v Q) • Z (ConjClasses.mk (turn w P * turn v Q)) =
      -∑ P : Fin w.length, ∑ Q : Fin v.length,
      sideError (gapEnd w P) (gapStart v Q) • Z (ConjClasses.mk (turn w P * turn v Q)) := by
    rw [← sum_next w, ← sum_neg_distrib]
    refine sum_congr rfl fun P _ => ?_
    rw [← sum_next v fun Q => sideError (gapEnd w P) (gapStart v Q) •
      Z (ConjClasses.mk (turn w P * turn v Q)), ← sum_neg_distrib]
    refine sum_congr rfl fun Q _ => ?_
    simp only [gapEnd]
    rw [gapStart_next, gapStart_next, sideError_exit_entry, neg_smul]
    by_cases h : sideError (entry w[P.val]) (exit v[Q.val]) = 0
    · simp [h]
    · rw [mk_turn_next_swap (eq_invLetter_of_sideError h)]
  rw [h1, h2]
  abel

end Gap

variable {K : Type*} [Field K] [CharZero K]

open Gap

/-- The sum over the letters of the rays before `2 m - 1`, gap by gap. -/
theorem forgetExtra_partialMoment_eq_sum_step (m : ℕ) (s : ℤ) (w : List (Letter n))
    (hm : ∀ j : Fin n, (j : ℕ) < m ↔ 2 * ((j : ℕ) : ℤ) < s) :
    forgetExtra (partialMoment (fun k => extraGradient k (thetaExp (K := K) (FreeGroup.mk w))) m) =
      ∑ P : Fin w.length,
        (step (gapEnd w P) s - step (gapStart w P) s) • thetaExp (K := K) (turn w P) := by
  rw [forgetExtra_partialMoment_thetaExp]
  simp only [sub_smul, sum_sub_distrib]
  rw [← sum_next w fun P => step (gapStart w P) s • thetaExp (K := K) (turn w P),
    ← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  simp only [gapEnd, gapStart_next, turn, rotate_next]
  have he : step (entry w[P.val]) s = if (w[P.val].1 : ℕ) < m then 1 else 0 := by
    rcases hl : w[P.val] with ⟨j, _ | _⟩ <;>
      simp only [step, entry, hm, if_true, Bool.false_eq_true, if_false] <;>
      exact if_congr (by omega) rfl rfl
  have hx : step (exit w[P.val]) s = if (w[P.val].1 : ℕ) < m then 1 else 0 := by
    rcases hl : w[P.val] with ⟨j, _ | _⟩ <;>
      simp only [step, exit, hm, if_true, Bool.false_eq_true, if_false] <;>
      exact if_congr (by omega) rfl rfl
  rw [he, hx]
  split_ifs <;> simp

/-- The moment before a side in the loops through a gap of the second word. -/
theorem cyclicClass_moment_mul (m : ℕ) (s : ℤ) (w : List (Letter n)) (g : FreeGroup (Fin n))
    (hm : ∀ j : Fin n, (j : ℕ) < m ↔ 2 * ((j : ℕ) : ℤ) < s) :
    Ass.cyclicClass (forgetExtra
        (partialMoment (fun k => extraGradient k (thetaExp (K := K) (FreeGroup.mk w))) m) *
          thetaExp g) =
      ∑ P : Fin w.length, (step (gapEnd w P) s - step (gapStart w P) s) •
        expClass (K := K) (ConjClasses.mk (turn w P * g)) := by
  rw [forgetExtra_partialMoment_eq_sum_step m s w hm, sum_mul, map_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [smul_mul_assoc, map_zsmul, expClass_mk, map_mul (thetaExp (K := K))]

omit [CharZero K] in
theorem cyclicClass_forgetExtra_conj (a b : Ass K (Fin n)) (X Y : Ass K (Fin (n + 1)))
    (L : Ass K (Fin n)) :
    Ass.cyclicClass (forgetExtra (extend a * (X * extend L - extend L * Y) * extend b)) =
      Ass.cyclicClass (forgetExtra X * (L * b * a)) -
        Ass.cyclicClass (forgetExtra Y * (b * (a * L))) := by
  have e : extend a * (X * extend L - extend L * Y) * extend b =
      extend a * X * extend (L * b) - extend (a * L) * Y * extend b := by
    simp only [extend_mul, mul_sub, sub_mul, mul_assoc]
  rw [e, map_sub, map_sub, forgetExtra_mul_extend, forgetExtra_extend_mul, forgetExtra_mul_extend,
    forgetExtra_extend_mul]
  congr 1
  · rw [mul_assoc a, Ass.cyclicClass_mul_comm a, mul_assoc]
  · rw [mul_assoc (a * L), Ass.cyclicClass_mul_comm (a * L), mul_assoc]

/-- **The bridge for the bracket.**  The image of the gap formula of Goldman's bracket of two
words is minus the class of the exponential field of the gradient of the first on the second. -/
theorem linearCombination_bracket (w v : List (Letter n)) :
    Finsupp.linearCombination K expClass (Gap.bracket K w v) =
      -Ass.cyclicClass (forgetExtra (tupleDer
        (expField fun k => extraGradient k (thetaExp (K := K) (FreeGroup.mk w)))
        (extend (thetaExp (FreeGroup.mk v))))) := by
  set Z : ConjClasses (FreeGroup (Fin n)) → CyclicSeries K (Fin n) := expClass
  set S := fun k => extraGradient k (thetaExp (K := K) (FreeGroup.mk w))
  let A : ℤ → ∀ Q : Fin v.length, CyclicSeries K (Fin n) := fun s Q => ∑ P : Fin w.length,
    (step (gapEnd w P) s - step (gapStart w P) s) • Z (ConjClasses.mk (turn w P * turn v Q))
  have hfield : Ass.cyclicClass (forgetExtra (tupleDer (expField S)
      (extend (thetaExp (FreeGroup.mk v))))) =
      ∑ Q : Fin v.length, (A (gapEnd v Q) Q - A (gapStart v Q) Q) := by
    have hd : ∀ f g : Ass K (Fin n), (tupleDer (expField S) ∘ₗ extend) (f * g) =
        (tupleDer (expField S) ∘ₗ extend) f * extend g +
          extend f * (tupleDer (expField S) ∘ₗ extend) g := fun f g => by
      simp only [LinearMap.comp_apply, extend_mul, tupleDer_mul]
      exact add_comm _ _
    have h := leibniz_thetaExp (d := tupleDer (expField S) ∘ₗ extend) hd v
    rw [LinearMap.comp_apply] at h
    rw [h, sum_sub_distrib, ← sum_next v fun Q => A (gapStart v Q) Q, ← sum_sub_distrib,
      map_sum, map_sum]
    refine sum_congr rfl fun Q _ => ?_
    rw [LinearMap.comp_apply, tupleDer_expField_thetaExp, cyclicClass_forgetExtra_conj,
      ← map_mul, ← mk_cons, ← List.drop_eq_getElem_cons Q.isLt, thetaExp_rotate v Q.isLt.le,
      ← map_mul (thetaExp (K := K)) (FreeGroup.mk _) (letterElt _), letterElt, FreeGroup.mul_mk,
      ← List.take_succ_eq_append_getElem Q.isLt, thetaExp_rotate v Q.isLt]
    congr 1
    · exact cyclicClass_moment_mul _ (gapEnd v Q) w (turn v Q) fun j => by
        unfold gapEnd
        rcases v[Q.val] with ⟨i, _ | _⟩ <;>
          (simp only [entry, if_true, Bool.false_eq_true, if_false]; omega)
    · simp only [A, turn, rotate_next, gapStart_next]
      exact cyclicClass_moment_mul _ (exit v[Q.val]) w (FreeGroup.mk (v.rotate (Q + 1))) fun j => by
        rcases v[Q.val] with ⟨i, _ | _⟩ <;>
          (simp only [exit, if_true, Bool.false_eq_true, if_false]; omega)
  have hbr : Finsupp.linearCombination K Z (Gap.bracket K w v) =
      (2 : K)⁻¹ • ∑ P : Fin w.length, ∑ Q : Fin v.length,
        linking (gapStart w P) (gapEnd w P) (gapStart v Q) (gapEnd v Q) •
          Z (ConjClasses.mk (turn w P * turn v Q)) := by
    simp only [Gap.bracket, map_sum, Finsupp.linearCombination_single, smul_sum, wordClass,
      ← FreeGroup.mul_mk, div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul]
  rw [hbr, hfield]
  have h2 : ∀ (a b c d : ℤ) (X : CyclicSeries K (Fin n)), linking a b c d • X =
      (-2 : ℤ) • ((step b d - step a d - step b c + step a c) • X) -
        (sideError b d - sideError a d - sideError b c + sideError a c) • X := fun a b c d X => by
    rw [linking_eq, sub_smul, mul_smul]
  have h3 : ∀ X : CyclicSeries K (Fin n), (-2 : ℤ) • X = -((2 : K) • X) := fun X => by
    rw [neg_smul, ← Int.cast_smul_eq_zsmul K]
    norm_num
  simp only [h2, sum_sub_distrib, sum_sideError_eq_zero, sub_zero, ← smul_sum, A]
  rw [h3, smul_neg, inv_smul_smul₀ (two_ne_zero' K), sum_comm, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun Q _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [← sub_smul]
  congr 1
  ring

end GoldmanTuraev

end
