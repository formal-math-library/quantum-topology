/-
One strand of colour `t` among strands of colour `s` in the quiver Hecke algebra.
-/
import Canon.Lemmas.KacMoody.HalfKLRCorner
import Canon.Lemmas.KLR.MarkedStrandDegree
import Canon.Lemmas.KLR.FlipVertical
import Canon.Lemmas.KLR.NilIdempotent

/-!
# The quiver Hecke algebra of `N` strands of one colour and one strand of another

For two colours `s ≠ t` the words with `N` letters `s` and one letter `t` are the words
`KacMoody.markedWord s t N j = s^j t s^(N - j)`, `j ≤ N`. In the opposite of the quiver Hecke
algebra `R(N s + t)`, where products are read from the first factor to the last as in the
diagrams of Rouquier's category `B`, the idempotents of these words, the dots and the crossings
satisfy the relations `KLRAlgebra.IsMarkedHecke` for the polynomial `Q s t`
(`KacMoody.isMarkedHecke_markedLetters`); they are named `KacMoody.markedP`, `KacMoody.markedX`
and `KacMoody.markedT`. For the grading of the quiver Hecke algebra by a form `c` they have the
degrees `KLRAlgebra.IsMarkedGraded` (`KacMoody.isMarkedGraded_markedLetters`).
-/

universe u w

namespace KacMoody

open KLRAlgebra MulOpposite

section Word

variable {I : Type u} (s t : I) (N : ℕ)

/-- The word `s^j t s^(N - j)`: the letter `t` at the place `j` among `N` letters `s`. -/
def markedWord (j : ℕ) : List I := List.replicate j s ++ t :: List.replicate (N - j) s

/-- The letters of the words `KacMoody.markedWord`: one `t` and `N` times `s`. -/
def markedLetters : Multiset I := t ::ₘ Multiset.replicate N s

/-- There are `N + 1` strands. -/
theorem card_markedLetters : Multiset.card (markedLetters s t N) = N + 1 := by
  simp [markedLetters]

/-- The word `s^j t s^(N - j)` has one letter `t` and `N` letters `s`. -/
theorem coe_markedWord {j : ℕ} (hj : j ≤ N) :
    ((markedWord s t N j : List I) : Multiset I) = markedLetters s t N := by
  have h1 : ((markedWord s t N j : List I) : Multiset I) =
      ((t :: (List.replicate j s ++ List.replicate (N - j) s) : List I) : Multiset I) :=
    Multiset.coe_eq_coe.2 List.perm_middle
  rw [h1, ← List.replicate_add, Nat.add_sub_cancel' hj, ← Multiset.cons_coe,
    Multiset.coe_replicate]
  rfl

/-- The letters of the word `s^j t s^(N - j)`. -/
theorem markedWord_getElem {j a : ℕ} (ha : a < (markedWord s t N j).length) :
    (markedWord s t N j)[a] = if a = j then t else s := by
  unfold markedWord at ha ⊢
  rcases lt_trichotomy a j with h | h | h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_replicate, if_neg h.ne]
  · subst h
    rw [List.getElem_append_right (by simp), if_pos rfl]
    simp
  · rw [List.getElem_append_right (by simp; omega), if_neg h.ne']
    obtain ⟨c, hc⟩ : ∃ c, a - j = c + 1 := ⟨a - j - 1, by omega⟩
    simp [hc]

/-- The sequence of the word `s^j t s^(N - j)`. -/
def markedSeq {j : ℕ} (hj : j ≤ N) : Seq (markedLetters s t N) :=
  Seq.ofWord (markedWord s t N j) (coe_markedWord s t N hj)

/-- The colours of the sequence of the word `s^j t s^(N - j)`. -/
theorem markedSeq_apply {j : ℕ} (hj : j ≤ N) (a : Fin (Multiset.card (markedLetters s t N))) :
    markedSeq s t N hj a = if a.1 = j then t else s :=
  markedWord_getElem s t N _

/-- Exchanging the letter `t` of `s^a t s^(N - a)` with the next letter gives
`s^(a + 1) t s^(N - a - 1)`. -/
theorem markedSeq_swap {a : ℕ} (ha : a < N)
    (a' : Fin (Multiset.card (markedLetters s t N) - 1)) (ha' : a'.1 = a) :
    (markedSeq s t N ha.le).swap a' = markedSeq s t N (Nat.succ_le_of_lt ha) := by
  ext b
  rw [Seq.swap_apply, markedSeq_apply, markedSeq_apply]
  by_cases h1 : b = lo a'
  · subst h1
    rw [Equiv.swap_apply_left, if_neg (by rw [hi_val, ha']; omega),
      if_neg (by rw [lo_val, ha']; omega)]
  by_cases h2 : b = hi a'
  · subst h2
    rw [Equiv.swap_apply_right, if_pos (by rw [lo_val, ha']), if_pos (by rw [hi_val, ha'])]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hb1 : b.1 ≠ a := fun e => h1 (Fin.ext (by rw [lo_val, ha', e]))
  have hb2 : b.1 ≠ a + 1 := fun e => h2 (Fin.ext (by rw [hi_val, ha', e]))
  rw [if_neg hb1, if_neg hb2]

/-- Exchanging the letter `t` of `s^(a + 1) t s^(N - a - 1)` with the letter before it gives
`s^a t s^(N - a)`. -/
theorem markedSeq_succ_swap {a : ℕ} (ha : a < N)
    (a' : Fin (Multiset.card (markedLetters s t N) - 1)) (ha' : a'.1 = a) :
    (markedSeq s t N (Nat.succ_le_of_lt ha)).swap a' = markedSeq s t N ha.le := by
  rw [← markedSeq_swap s t N ha a' ha', Seq.swap_swap]

end Word

section Relations

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (s t : I)
  (N : ℕ)

/-- The idempotent of the word `s^j t s^(N - j)` in the opposite of the quiver Hecke algebra
of `N` strands of colour `s` and one strand of colour `t`. -/
noncomputable def markedP (j : ℕ) : (KLRAlgebra Q (markedLetters s t N))ᵐᵒᵖ :=
  op (wordIdem Q (markedLetters s t N) (markedWord s t N j))

/-- The dot on the strand `a` in the opposite of the quiver Hecke algebra of `N` strands of
colour `s` and one strand of colour `t`. -/
noncomputable def markedX (a : ℕ) : (KLRAlgebra Q (markedLetters s t N))ᵐᵒᵖ :=
  op (dotAt Q (markedLetters s t N) a)

/-- The crossing of the strands `a` and `a + 1` in the opposite of the quiver Hecke algebra of
`N` strands of colour `s` and one strand of colour `t`. -/
noncomputable def markedT (a : ℕ) : (KLRAlgebra Q (markedLetters s t N))ᵐᵒᵖ :=
  op (crossAt Q (markedLetters s t N) a)

/-- In the opposite of the quiver Hecke algebra of `N` strands of colour `s` and one strand of
colour `t ≠ s`, the idempotents of the words `s^j t s^(N - j)`, the dots and the crossings
satisfy the relations `KLRAlgebra.IsMarkedHecke` for the polynomial `Q s t`, provided
`Q_ts(u, v) = Q_st(v, u)`. -/
theorem isMarkedHecke_markedLetters (hst : s ≠ t)
    (hQs : Q t s = MvPolynomial.rename (Equiv.swap 0 1) (Q s t)) :
    IsMarkedHecke (Q s t) (markedP Q s t N) (markedX Q s t N) (markedT Q s t N) (N + 1) := by
  change IsMarkedHecke (Q s t)
    (fun j => op (wordIdem Q (markedLetters s t N) (markedWord s t N j)))
    (fun a => op (dotAt Q (markedLetters s t N) a))
    (fun a => op (crossAt Q (markedLetters s t N) a)) (N + 1)
  have hc := card_markedLetters s t N
  have hP : ∀ {j : ℕ} (hj : j < N + 1),
      wordIdem Q (markedLetters s t N) (markedWord s t N j) =
        idem Q (markedSeq s t N (Nat.lt_succ_iff.1 hj)) := fun hj => wordIdem_of_eq _
  have hX : ∀ {a : ℕ} (ha : a < N + 1), dotAt Q (markedLetters s t N) a =
      dotSum Q ⟨a, by rw [hc]; exact ha⟩ := fun ha => dotAt_of_lt Q _
  have hT : ∀ {a : ℕ} (ha : a + 1 < N + 1), crossAt Q (markedLetters s t N) a =
      crossSum Q ⟨a, by rw [hc]; omega⟩ := fun ha => crossAt_of_lt Q _
  have hv : ∀ {j : ℕ} (hj : j ≤ N) (a : Fin (Multiset.card (markedLetters s t N))),
      markedSeq s t N hj a = if a.1 = j then t else s := fun hj a => markedSeq_apply s t N hj a
  refine
    { idem := fun j hj => ?_
      dot_idem := fun j a hj ha => ?_
      cross_idem := fun j a hj ha h1 h2 => ?_
      cross_idem_lo := fun a ha => ?_
      cross_idem_hi := fun a ha => ?_
      dot_comm := fun a b ha hb => ?_
      cross_comm := fun a b hab hb => ?_
      cross_dot := fun a b ha hb h1 h2 => ?_
      cross_sq := fun j a hj ha h1 h2 => ?_
      cross_sq_lo := fun a ha => ?_
      cross_sq_hi := fun a ha => ?_
      cross_dot_lo := fun j a hj ha h1 h2 => ?_
      dot_cross_lo := fun j a hj ha h1 h2 => ?_
      braid := fun j a hj ha h1 => ?_
      braid_mid := fun a ha => ?_ }
  · rw [← op_mul, wordIdem_mul_self]
  · rw [hP hj, hX ha, ← op_mul, ← op_mul, dotSum_mul_idem_comm]
  · rw [hP hj, hT ha, ← op_mul, ← op_mul, crossSum_mul_idem_comm, Seq.swap_eq_self]
    rw [hv, hv, if_neg fun e => h1 e.symm, if_neg fun e => h2 e.symm]
  · rw [hP (show a < N + 1 by omega), hP (show a + 1 < N + 1 by omega), hT ha, ← op_mul, ← op_mul,
      crossSum_mul_idem_comm, markedSeq_swap s t N (by omega) _ rfl]
  · rw [hP (show a < N + 1 by omega), hP (show a + 1 < N + 1 by omega), hT ha, ← op_mul, ← op_mul,
      crossSum_mul_idem_comm, markedSeq_succ_swap s t N (by omega) _ rfl]
  · rw [hX ha, hX hb, ← op_mul, ← op_mul, dotSum_comm]
  · rw [hT (show a + 1 < N + 1 by omega), hT hb, ← op_mul, ← op_mul]
    exact congrArg op (crossSum_comm_far Q hab).symm
  · rw [hT ha, hX hb, ← op_mul, ← op_mul]
    exact congrArg op (crossSum_mul_dotSum_far Q (fun e => h1 (congrArg Fin.val e))
      (fun e => h2 (congrArg Fin.val e))).symm
  · rw [hP hj, hT ha, ← op_mul, ← op_mul, crossSum_sq_mul_idem_of_eq, op_zero]
    rw [hv, hv, if_neg fun e => h1 e.symm, if_neg fun e => h2 e.symm]
  · have ha0 : a < N + 1 := by omega
    have e_lo : markedSeq s t N (Nat.lt_succ_iff.1 ha0) (lo ⟨a, by rw [hc]; omega⟩) = t := by
      rw [hv]
      exact if_pos rfl
    have e_hi : markedSeq s t N (Nat.lt_succ_iff.1 ha0) (hi ⟨a, by rw [hc]; omega⟩) = s := by
      rw [hv, if_neg (by simp [hi])]
    have key := crossSum_sq_mul_idem_of_ne Q (a := ⟨a, by rw [hc]; omega⟩)
      (i := markedSeq s t N (Nat.lt_succ_iff.1 ha0)) (by rw [e_lo, e_hi]; exact hst.symm)
    rw [e_lo, e_hi, hQs, evalTwo_rename_swap _ _ (dotSum_comm Q _ _)] at key
    rw [hP ha0, hT ha, hX ha0, hX (show a + 1 < N + 1 by omega),
      evalTwo_op (Q s t) (dotSum_mul_idem_comm Q _ _).symm (dotSum_mul_idem_comm Q _ _).symm
        (dotSum_comm Q _ _)]
    exact congrArg op key
  · have ha1 : a + 1 < N + 1 := by omega
    have e_lo : markedSeq s t N (Nat.lt_succ_iff.1 ha1) (lo ⟨a, by rw [hc]; omega⟩) = s := by
      rw [hv, if_neg (by simp [lo])]
    have e_hi : markedSeq s t N (Nat.lt_succ_iff.1 ha1) (hi ⟨a, by rw [hc]; omega⟩) = t := by
      rw [hv]
      exact if_pos rfl
    have key := crossSum_sq_mul_idem_of_ne Q (a := ⟨a, by rw [hc]; omega⟩)
      (i := markedSeq s t N (Nat.lt_succ_iff.1 ha1)) (by rw [e_lo, e_hi]; exact hst)
    rw [e_lo, e_hi] at key
    rw [hP ha1, hT ha, hX (show a < N + 1 by omega), hX ha1,
      evalTwo_op (Q s t) (dotSum_mul_idem_comm Q _ _).symm (dotSum_mul_idem_comm Q _ _).symm
        (dotSum_comm Q _ _)]
    exact congrArg op key
  · have heq : markedSeq s t N (Nat.lt_succ_iff.1 hj) (lo ⟨a, by rw [hc]; omega⟩) =
        markedSeq s t N (Nat.lt_succ_iff.1 hj) (hi ⟨a, by rw [hc]; omega⟩) := by
      rw [hv, hv, if_neg fun e => h1 e.symm, if_neg fun e => h2 e.symm]
    have key := crossSum_mul_dotSum_hi_of_eq Q heq
    have key' : dotSum Q (lo ⟨a, by rw [hc]; omega⟩) * crossSum Q ⟨a, by rw [hc]; omega⟩ *
        idem Q (markedSeq s t N (Nat.lt_succ_iff.1 hj)) =
        (crossSum Q ⟨a, by rw [hc]; omega⟩ * dotSum Q (hi ⟨a, by rw [hc]; omega⟩) + 1) *
          idem Q (markedSeq s t N (Nat.lt_succ_iff.1 hj)) := by
      rw [add_mul, one_mul]
      exact key.symm
    rw [hP hj, hT ha, hX (show a < N + 1 by omega), hX (show a + 1 < N + 1 by omega)]
    exact congrArg op key'
  · have heq : markedSeq s t N (Nat.lt_succ_iff.1 hj) (lo ⟨a, by rw [hc]; omega⟩) =
        markedSeq s t N (Nat.lt_succ_iff.1 hj) (hi ⟨a, by rw [hc]; omega⟩) := by
      rw [hv, hv, if_neg fun e => h1 e.symm, if_neg fun e => h2 e.symm]
    have key := crossSum_mul_dotSum_lo_of_eq Q heq
    have key' : crossSum Q ⟨a, by rw [hc]; omega⟩ * dotSum Q (lo ⟨a, by rw [hc]; omega⟩) *
        idem Q (markedSeq s t N (Nat.lt_succ_iff.1 hj)) =
        (dotSum Q (hi ⟨a, by rw [hc]; omega⟩) * crossSum Q ⟨a, by rw [hc]; omega⟩ + 1) *
          idem Q (markedSeq s t N (Nat.lt_succ_iff.1 hj)) := by
      rw [add_mul, one_mul]
      exact key
    rw [hP hj, hT ha, hX (show a < N + 1 by omega), hX (show a + 1 < N + 1 by omega)]
    exact congrArg op key'
  · have key := crossSum_braid Q (a := ⟨a, by rw [hc]; omega⟩) (b := ⟨a + 1, by rw [hc]; omega⟩)
      (markedSeq s t N (Nat.lt_succ_iff.1 hj)) rfl (by
        rintro ⟨h3, h4⟩
        rw [hv, hv] at h3 h4
        by_cases haj : a = j
        · have h3' : (if a = j then t else s) = if a + 1 + 1 = j then t else s := h3
          rw [if_pos haj, if_neg (by omega)] at h3'
          exact hst h3'.symm
        · have h4' : (if a = j then t else s) ≠ if a + 1 = j then t else s := h4
          rw [if_neg haj, if_neg fun e => h1 e.symm] at h4'
          exact h4' rfl)
    rw [mul_assoc (op _) (op _) (op _), mul_assoc (op _) (op _) (op _), hP hj,
      hT (show a + 1 < N + 1 by omega), hT (show a + 1 + 1 < N + 1 by omega)]
    exact congrArg op key
  · have ha1 : a + 1 < N + 1 := by omega
    have e_lo : markedSeq s t N (Nat.lt_succ_iff.1 ha1) (lo ⟨a, by rw [hc]; omega⟩) = s := by
      rw [hv, if_neg (by simp [lo])]
    have e_hi : markedSeq s t N (Nat.lt_succ_iff.1 ha1) (hi ⟨a, by rw [hc]; omega⟩) = t := by
      rw [hv]
      exact if_pos rfl
    have e_hi' : markedSeq s t N (Nat.lt_succ_iff.1 ha1) (hi ⟨a + 1, by rw [hc]; omega⟩) = s := by
      rw [hv, if_neg (by simp [hi])]
    have key := crossSum_braid_of_eq Q (a := ⟨a, by rw [hc]; omega⟩)
      (b := ⟨a + 1, by rw [hc]; omega⟩) (i := markedSeq s t N (Nat.lt_succ_iff.1 ha1)) rfl
      (by rw [e_lo, e_hi']) (by rw [e_lo, e_hi]; exact hst)
    rw [e_lo, e_hi] at key
    rw [mul_assoc (op _) (op _) (op _), mul_assoc (op _) (op _) (op _), hP ha1,
      hT (show a + 1 < N + 1 by omega), hT (show a + 1 + 1 < N + 1 by omega),
      hX (show a < N + 1 by omega), hX ha1, hX (show a + 2 < N + 1 by omega),
      divDiff_op (Q s t) (dotSum_mul_idem_comm Q _ _).symm (dotSum_mul_idem_comm Q _ _).symm
        (dotSum_mul_idem_comm Q _ _).symm (dotSum_comm Q _ _) (dotSum_comm Q _ _)
        (dotSum_comm Q _ _)]
    exact congrArg op key

/-- In the opposite of the quiver Hecke algebra of `N` strands of colour `s` and one strand of
colour `t`, graded by a form `c` with `c t s = c s t`, the products of the idempotents of the
words `s^j t s^(N - j)` with the dots and the crossings are homogeneous: a dot of a strand of
colour `s` has degree `c s s`, a crossing of two such strands degree `-c s s` and a crossing
with the strand of colour `t` degree `-c s t`. -/
theorem isMarkedGraded_markedLetters (c : I → I → ℤ) (hc : c t s = c s t) :
    IsMarkedGraded (markedP Q s t N) (markedX Q s t N) (markedT Q s t N) (N + 1)
      (fun i => unop ⁻¹' (grading c Q (markedLetters s t N) i : Set _)) (c s s) (-c s t) := by
  have hcard := card_markedLetters s t N
  have hP : ∀ {j : ℕ} (hj : j < N + 1),
      wordIdem Q (markedLetters s t N) (markedWord s t N j) =
        idem Q (markedSeq s t N (Nat.lt_succ_iff.1 hj)) := fun hj => wordIdem_of_eq _
  have hX : ∀ {a : ℕ} (ha : a < N + 1), dotAt Q (markedLetters s t N) a =
      dotSum Q ⟨a, by rw [hcard]; exact ha⟩ := fun ha => dotAt_of_lt Q _
  have hT : ∀ {a : ℕ} (ha : a + 1 < N + 1), crossAt Q (markedLetters s t N) a =
      crossSum Q ⟨a, by rw [hcard]; omega⟩ := fun ha => crossAt_of_lt Q _
  have hv : ∀ {j : ℕ} (hj : j ≤ N) (a : Fin (Multiset.card (markedLetters s t N))),
      markedSeq s t N hj a = if a.1 = j then t else s := fun hj a => markedSeq_apply s t N hj a
  refine
    { mul_mem := fun i j x y hx hy => ?_
      idem_mem := fun j hj => ?_
      dot_mem := fun j a hj ha hja => ?_
      cross_mem := fun j a hj ha h1 h2 => ?_
      cross_mem_lo := fun a ha => ?_
      cross_mem_hi := fun a ha => ?_ }
  · change unop (x * y) ∈ grading c Q (markedLetters s t N) (i + j)
    rw [unop_mul, add_comm]
    exact mul_mem_grading c Q _ hy hx
  · change wordIdem Q (markedLetters s t N) (markedWord s t N j) ∈
      grading c Q (markedLetters s t N) 0
    rw [hP hj]
    exact idem_mem_grading c Q _ _
  · change dotAt Q (markedLetters s t N) a * wordIdem Q (markedLetters s t N) (markedWord s t N j)
      ∈ grading c Q (markedLetters s t N) (c s s)
    rw [hP hj, hX ha, dotSum_mul_idem]
    have h1 := dot_mem_grading c Q (markedLetters s t N) ⟨a, by rw [hcard]; exact ha⟩
      (markedSeq s t N (Nat.lt_succ_iff.1 hj))
    rwa [hv, if_neg fun e => hja e.symm] at h1
  · change crossAt Q (markedLetters s t N) a *
      wordIdem Q (markedLetters s t N) (markedWord s t N j) ∈
        grading c Q (markedLetters s t N) (-c s s)
    rw [hP hj, hT ha, crossSum_mul_idem]
    have h3 := cross_mem_grading c Q (markedLetters s t N) ⟨a, by rw [hcard]; omega⟩
      (markedSeq s t N (Nat.lt_succ_iff.1 hj))
    rwa [hv, hv, if_neg fun e => h1 e.symm, if_neg fun e => h2 e.symm] at h3
  · change crossAt Q (markedLetters s t N) a *
      wordIdem Q (markedLetters s t N) (markedWord s t N a) ∈
        grading c Q (markedLetters s t N) (-c s t)
    rw [hP (show a < N + 1 by omega), hT ha, crossSum_mul_idem]
    have h3 := cross_mem_grading c Q (markedLetters s t N) ⟨a, by rw [hcard]; omega⟩
      (markedSeq s t N (Nat.lt_succ_iff.1 (show a < N + 1 by omega)))
    rwa [hv, hv, if_pos (lo_val _), if_neg (by simp [hi]), hc] at h3
  · change crossAt Q (markedLetters s t N) a *
      wordIdem Q (markedLetters s t N) (markedWord s t N (a + 1)) ∈
        grading c Q (markedLetters s t N) (-c s t)
    rw [hP ha, hT ha, crossSum_mul_idem]
    have h3 := cross_mem_grading c Q (markedLetters s t N) ⟨a, by rw [hcard]; omega⟩
      (markedSeq s t N (Nat.lt_succ_iff.1 ha))
    rwa [hv, hv, if_neg (by simp [lo]), if_pos (hi_val _)] at h3

end Relations

end KacMoody
