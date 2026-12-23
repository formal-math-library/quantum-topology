/-
Vanishing in the blocks of two red strands of weight one.
-/
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Two red strands of weight one with one kind of black strand: vanishing

For one letter and two red strands of weight one, a dot on a black strand that can cross a red
strand into a vanishing arrangement vanishes, and then so does an arrangement with a further
black strand beside it. So two black strands are never both between the red strands, and three or
more black strands leave nothing: the weights of `V ⊗ V` for the two-dimensional representation
`V` of `sl₂` are reached by at most two black strands.

## Main results

* `KhovanovStudies.WebsterBlocks.idem_eq_zero_of_dot_lo_eq_zero`: the nilHecke argument.
* `KhovanovStudies.WebsterBlocks.idem_eq_zero_of_two_le_kappa`: no two black strands in between.
* `KhovanovStudies.WebsterBlocks.subsingleton_of_three_le_card`: three black strands leave nothing.
-/

universe u v

noncomputable section

namespace KhovanovStudies.WebsterBlocks

open KLR
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- Two neighbouring black strands of one label, the left one of which kills every dot, vanish:
the relations of the nilHecke algebra write the idempotent through the dot. -/
theorem idem_eq_zero_of_dot_lo_eq_zero {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)} (hadj : s.Adjacent a)
    (heq : s.seq (lo a) = s.seq (hi a))
    (hd : TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam (lo a) s) = 0) :
    TensorProductAlgebra.idem Q lam s = 0 := by
  have hcc : TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s hadj) *
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s hadj) = 0 := by
    have e := congrArg (TensorProductAlgebra.mk Q lam)
      (StendhalAlgebra.cross_mul_cross_of_eq Q lam hadj heq)
    simp only [StendhalTriple.swap_eq_self heq] at e
    rwa [map_mul, map_zero] at e
  have e1 := congrArg (TensorProductAlgebra.mk Q lam)
    (StendhalAlgebra.cross_mul_dot_lo_of_eq Q lam hadj heq)
  have e2 := congrArg (TensorProductAlgebra.mk Q lam)
    (StendhalAlgebra.cross_mul_dot_hi_of_eq Q lam hadj heq)
  rw [map_add, map_mul, map_mul, hd, mul_zero, eq_comm, add_eq_zero_iff_eq_neg',
    TensorProductAlgebra.mk_idem] at e1
  rw [map_add, map_mul, map_mul, hd, zero_mul, add_eq_zero_iff_eq_neg',
    TensorProductAlgebra.mk_idem] at e2
  rw [← TensorProductAlgebra.idem_mul_idem Q lam s]
  nth_rw 1 [e1]
  rw [e2, neg_mul_neg, mul_assoc,
    ← mul_assoc (TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s hadj))
      (TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s hadj)),
    hcc, zero_mul, mul_zero]

/-- A black strand that can cross a red strand of weight one into a vanishing arrangement kills
its dot. -/
theorem dot_eq_zero_of_step {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) (hlam : lam m (s.seq h.strand) = 1)
    (ht : TensorProductAlgebra.idem Q lam t = 0) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam h.strand s) = 0 := by
  rw [← StendhalAlgebra.dot_mul_idem]
  have e := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.down_mul_up Q lam h)
  rw [hlam, pow_one, ← StendhalAlgebra.idem_mul_up Q lam h, map_mul, map_mul,
    TensorProductAlgebra.mk_idem, ht, zero_mul, mul_zero] at e
  exact e.symm

section TwoRed

variable {lam : Fin 2 → I → ℕ} {ν : Multiset I}

/-- A black strand on the left of both red strands leaves nothing. -/
theorem idem_eq_zero_of_kappa_zero_ne_zero {s : StendhalTriple lam ν}
    (hs : (s.kappa 0 : ℕ) ≠ 0) : TensorProductAlgebra.idem Q lam s = 0 := by
  have hle := Fin.le_def.1 (s.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide))
  have hlt := (s.kappa 0).isLt
  refine TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam ⟨⟨0, by omega⟩, fun m => ?_⟩
  fin_cases m
  · exact Nat.pos_of_ne_zero hs
  · show 0 < (s.kappa 1 : ℕ)
    omega

variable (hlam : ∀ m i, lam m i = 1)

include hlam in
/-- Between the red strands the first black strand carries no dot. -/
theorem dot_first_eq_zero_of_kappa_one_ne_zero {s : StendhalTriple lam ν}
    (h0 : (s.kappa 0 : ℕ) = 0) (h1 : (s.kappa 1 : ℕ) ≠ 0) {a : Fin (Multiset.card ν)}
    (ha : (a : ℕ) = 0) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) = 0 := by
  have := a.isLt
  obtain ⟨t, hst⟩ := s.exists_step 0 (by omega) fun m hm => by
    fin_cases m
    · exact absurd hm (lt_irrefl _)
    · rw [Fin.lt_def, h0]
      exact Nat.pos_of_ne_zero h1
  obtain rfl : hst.strand = a := Fin.ext (h0.trans ha.symm)
  refine dot_eq_zero_of_step Q hst (hlam _ _) (idem_eq_zero_of_kappa_zero_ne_zero Q ?_)
  rw [hst.2.1]
  omega

variable [Subsingleton I]

include hlam in
/-- **Two black strands are never both between the red strands.** -/
theorem idem_eq_zero_of_two_le_kappa {s : StendhalTriple lam ν} (h1 : 2 ≤ (s.kappa 1 : ℕ)) :
    TensorProductAlgebra.idem Q lam s = 0 := by
  by_cases h0 : (s.kappa 0 : ℕ) = 0
  · have := (s.kappa 1).isLt
    let a : Fin (Multiset.card ν - 1) := ⟨0, by omega⟩
    refine idem_eq_zero_of_dot_lo_eq_zero Q lam (a := a) (fun m => ?_) (Subsingleton.elim _ _)
      (dot_first_eq_zero_of_kappa_one_ne_zero Q hlam h0 (by omega) rfl)
    show (s.kappa m : ℕ) ≠ 1
    fin_cases m
    · show (s.kappa 0 : ℕ) ≠ 1
      omega
    · show (s.kappa 1 : ℕ) ≠ 1
      omega
  · exact idem_eq_zero_of_kappa_zero_ne_zero Q h0

include hlam in
/-- With one black strand between the red strands, the next one carries no dot. -/
theorem dot_second_eq_zero_of_kappa_one_eq_one {s : StendhalTriple lam ν}
    (h1 : (s.kappa 1 : ℕ) = 1) {a : Fin (Multiset.card ν)} (ha : (a : ℕ) = 1) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) = 0 := by
  have := a.isLt
  obtain ⟨t, hst⟩ := s.exists_step 1 (by omega) fun m hm => by
    fin_cases m <;> simp at hm
  obtain rfl : hst.strand = a := Fin.ext (h1.trans ha.symm)
  refine dot_eq_zero_of_step Q hst (hlam _ _) (idem_eq_zero_of_two_le_kappa Q hlam ?_)
  rw [hst.2.1]
  omega

include hlam in
/-- With three or more black strands an arrangement with one of them between the red strands
vanishes. -/
theorem idem_eq_zero_of_kappa_one_eq_one (hν : 3 ≤ Multiset.card ν) {s : StendhalTriple lam ν}
    (h1 : (s.kappa 1 : ℕ) = 1) : TensorProductAlgebra.idem Q lam s = 0 := by
  let a : Fin (Multiset.card ν - 1) := ⟨1, by omega⟩
  have hle := Fin.le_def.1 (s.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide))
  refine idem_eq_zero_of_dot_lo_eq_zero Q lam (a := a) (fun m => ?_) (Subsingleton.elim _ _)
    (dot_second_eq_zero_of_kappa_one_eq_one Q hlam h1 rfl)
  show (s.kappa m : ℕ) ≠ 2
  fin_cases m
  · show (s.kappa 0 : ℕ) ≠ 2
    omega
  · show (s.kappa 1 : ℕ) ≠ 2
    omega

include hlam in
/-- **Three black strands leave nothing**: the algebra is zero. -/
theorem subsingleton_of_three_le_card (hν : 3 ≤ Multiset.card ν) :
    Subsingleton (TensorProductAlgebra Q lam ν) := by
  classical
  refine subsingleton_of_zero_eq_one ((TensorProductAlgebra.sum_idem Q lam).symm.trans
    (Finset.sum_eq_zero fun s _ => ?_)).symm
  rcases Nat.lt_or_ge (s.kappa 1 : ℕ) 2 with h | h
  · rcases Nat.lt_or_ge (s.kappa 1 : ℕ) 1 with h' | h'
    · have hk : ∀ m, (s.kappa m : ℕ) = 0 := fun m => by
        have := Fin.le_def.1 (s.kappa.monotone (show m ≤ 1 by fin_cases m <;> decide))
        omega
      let a : Fin (Multiset.card ν - 1) := ⟨0, by omega⟩
      obtain ⟨t, hst⟩ := s.exists_step 1 (by omega) fun m hm => by
        fin_cases m <;> simp at hm
      refine idem_eq_zero_of_dot_lo_eq_zero Q lam (a := a) (fun m => ?_) (Subsingleton.elim _ _) ?_
      · rw [hk m]
        exact Nat.zero_ne_add_one 0
      · have ha : hst.strand = lo a := Fin.ext (hk 1)
        rw [← ha]
        refine dot_eq_zero_of_step Q hst (hlam _ _) (idem_eq_zero_of_kappa_one_eq_one Q hlam hν ?_)
        rw [hst.2.1, hk 1]
    · exact idem_eq_zero_of_kappa_one_eq_one Q hlam hν (by omega)
  · exact idem_eq_zero_of_two_le_kappa Q hlam h

end TwoRed

end KhovanovStudies.WebsterBlocks

end
