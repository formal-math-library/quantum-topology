import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Red strands labelled `0` and `1` with one kind of black strand

With one letter, let the left red strand have the label `0` and the right one the label `1`. A
black strand slides freely through the left red strand, so only the arrangement with all black
strands on the right of both survives; a dot on the leftmost of them is zero, so one black strand
leaves the scalars and two or more leave nothing.

## Main results

* `FoamCat.Webster.surjective_algebraMap_zero_one`: every block has nothing but scalars.
-/

universe u v

namespace FoamCat.Webster

open KLR
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 2 → I → ℕ) {ν : Multiset I}

/-- Only the arrangement with all black strands on the right of both red strands survives. -/
theorem idem_eq_zero_of_kappa_one_ne_zero (h0 : ∀ i, lam 0 i = 0) (s : StendhalTriple lam ν)
    (hs : (s.kappa 1 : ℕ) ≠ 0) : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem Q lam s) = 0 := by
  have hviol : ∀ t : StendhalTriple lam ν, (t.kappa 0 : ℕ) ≠ 0 →
      (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem Q lam t) = 0 := fun t ht => by
    have hle := Fin.le_def.1 (t.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide))
    have hlt := (t.kappa 0).isLt
    refine TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam
      ⟨⟨0, by omega⟩, fun m => ?_⟩
    fin_cases m
    · exact Nat.pos_of_ne_zero ht
    · show 0 < (t.kappa 1 : ℕ)
      omega
  by_cases h : (s.kappa 0 : ℕ) = 0
  · have hlt := (s.kappa 1).isLt
    obtain ⟨t, hst⟩ := s.exists_step 0 (by omega) fun m hm => by
      fin_cases m
      · exact absurd hm (lt_irrefl _)
      · rw [Fin.lt_def, h]
        exact Nat.pos_of_ne_zero hs
    have e := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.down_mul_up Q lam hst)
    rw [h0, pow_zero, one_mul, map_mul, ← StendhalAlgebra.idem_mul_up Q lam hst, map_mul,
      hviol t (by rw [hst.2.1]; omega), zero_mul, mul_zero] at e
    exact e.symm
  · exact hviol s h

/-- The dot on the leftmost black strand on the right of both red strands is zero. -/
theorem dot_zero_eq_zero (h0 : ∀ i, lam 0 i = 0) (h1 : ∀ i, lam 1 i = 1)
    (a : Fin (Multiset.card ν)) (ha : (a : ℕ) = 0) (s : StendhalTriple lam ν) :
    (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.dot Q lam a s) = 0 := by
  by_cases hs : (s.kappa 1 : ℕ) = 0
  · have hlt := a.isLt
    obtain ⟨t, hst⟩ := s.exists_step 1 (by omega) fun m hm => by
      fin_cases m <;> simp at hm
    have ea : hst.strand = a := Fin.ext (by rw [ha, ← hs]; rfl)
    have e := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.down_mul_up Q lam hst)
    rw [h1, pow_one, ea, StendhalAlgebra.dot_mul_idem, map_mul,
      ← StendhalAlgebra.idem_mul_up Q lam hst, map_mul,
      idem_eq_zero_of_kappa_one_ne_zero Q lam h0 t (by rw [hst.2.1]; omega), zero_mul,
      mul_zero] at e
    exact e.symm
  · rw [← StendhalAlgebra.dot_mul_idem, map_mul, idem_eq_zero_of_kappa_one_ne_zero Q lam h0 s hs,
      mul_zero]

/-- Two black strands leave nothing. -/
theorem subsingleton_of_two_le_card [Subsingleton I] (h0 : ∀ i, lam 0 i = 0)
    (h1 : ∀ i, lam 1 i = 1) (hν : 2 ≤ Multiset.card ν) :
    Subsingleton (TensorProductAlgebra Q lam ν) := by
  classical
  refine subsingleton_of_zero_eq_one ((TensorProductAlgebra.sum_idem Q lam).symm.trans
    (Finset.sum_eq_zero fun s _ => ?_)).symm
  show (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem Q lam s) = 0
  by_cases hs : (s.kappa 1 : ℕ) = 0
  · let a : Fin (Multiset.card ν - 1) := ⟨0, by omega⟩
    have hk : ∀ m, (s.kappa m : ℕ) = 0 := fun m => by
      have h := Fin.le_def.1 (s.kappa.monotone (show m ≤ 1 by fin_cases m <;> decide))
      omega
    have hadj : s.Adjacent a := fun m => by
      rw [hk m]
      exact Nat.zero_ne_add_one 0
    have heq : s.seq (lo a) = s.seq (hi a) := Subsingleton.elim _ _
    have hd : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.dot Q lam (lo a) s) = 0 :=
      dot_zero_eq_zero Q lam h0 h1 (lo a) rfl s
    have hcc : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross Q lam a s hadj) *
        (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross Q lam a s hadj) = 0 := by
      have e := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross_mul_cross_of_eq Q lam hadj heq)
      simp only [StendhalTriple.swap_eq_self heq] at e
      rwa [map_mul, map_zero] at e
    have e1 := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross_mul_dot_lo_of_eq Q lam hadj heq)
    have e2 := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.cross_mul_dot_hi_of_eq Q lam hadj heq)
    rw [map_add, map_mul, map_mul, hd, mul_zero, eq_comm, add_eq_zero_iff_eq_neg'] at e1
    rw [map_add, map_mul, map_mul, hd, zero_mul, add_eq_zero_iff_eq_neg'] at e2
    have ee := congrArg (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem_mul_idem Q lam s)
    rw [map_mul] at ee
    rw [← ee]
    nth_rw 1 [e1]
    rw [e2, neg_mul_neg, mul_assoc, ← mul_assoc ((TensorProductAlgebra.mk Q lam) _) ((TensorProductAlgebra.mk Q lam) _) ((TensorProductAlgebra.mk Q lam) _), hcc, zero_mul, mul_zero]
  · exact idem_eq_zero_of_kappa_one_ne_zero Q lam h0 s hs

/-- With the labels `0` and `1` and one letter every block has nothing but scalars. -/
theorem surjective_algebraMap_zero_one [Subsingleton I] (h0 : ∀ i, lam 0 i = 0)
    (h1 : ∀ i, lam 1 i = 1) (ν : Multiset I) :
    Function.Surjective (algebraMap k (TensorProductAlgebra Q lam ν)) := by
  classical
  rcases Nat.lt_or_ge (Multiset.card ν) 2 with hν | hν
  · intro x
    obtain ⟨y, rfl⟩ := TensorProductAlgebra.mk_surjective Q lam x
    refine Algebra.mem_bot.1 (StendhalAlgebra.mem_of_generators Q lam
      ((⊥ : Subalgebra k (TensorProductAlgebra Q lam ν)).comap (TensorProductAlgebra.mk Q lam)) (fun s => ?_) (fun a s => ?_)
      (fun a _ _ => ?_) (fun m s t h => ?_) (fun m s t h => ?_) y)
    · show (TensorProductAlgebra.mk Q lam) _ ∈ (⊥ : Subalgebra k (TensorProductAlgebra Q lam ν))
      by_cases hs : (s.kappa 1 : ℕ) = 0
      · have h : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem Q lam s) = 1 := by
          refine Eq.trans ?_ (TensorProductAlgebra.sum_idem Q lam)
          refine (Finset.sum_eq_single (f := fun t => (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem Q lam t)) s
            (fun t _ ht => ?_) fun h => absurd (Finset.mem_univ s) h).symm
          refine idem_eq_zero_of_kappa_one_ne_zero Q lam h0 t fun ht' => ht ?_
          refine StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
            (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
          have e := Fin.le_def.1 (t.kappa.monotone (show m ≤ 1 by fin_cases m <;> decide))
          have e' := Fin.le_def.1 (s.kappa.monotone (show m ≤ 1 by fin_cases m <;> decide))
          omega
        rw [h]
        exact Subalgebra.one_mem _
      · rw [idem_eq_zero_of_kappa_one_ne_zero Q lam h0 s hs]
        exact Subalgebra.zero_mem _
    · show (TensorProductAlgebra.mk Q lam) _ ∈ (⊥ : Subalgebra k (TensorProductAlgebra Q lam ν))
      rw [dot_zero_eq_zero Q lam h0 h1 a (by omega) s]
      exact Subalgebra.zero_mem _
    · have := a.isLt
      omega
    all_goals
      show (TensorProductAlgebra.mk Q lam) _ ∈ (⊥ : Subalgebra k (TensorProductAlgebra Q lam ν))
      have ht : (TensorProductAlgebra.mk Q lam) (StendhalAlgebra.idem Q lam t) = 0 := by
        refine idem_eq_zero_of_kappa_one_ne_zero Q lam h0 t ?_
        have e := Fin.le_def.1 (t.kappa.monotone (show m ≤ 1 by fin_cases m <;> decide))
        have := h.2.1
        omega
      first
        | rw [← StendhalAlgebra.idem_mul_up Q lam h, map_mul, ht, zero_mul]
        | rw [← StendhalAlgebra.down_mul_idem Q lam h, map_mul, ht, mul_zero]
      exact Subalgebra.zero_mem _
  · have := subsingleton_of_two_le_card Q lam h0 h1 hν
    exact fun x => ⟨0, Subsingleton.elim _ _⟩

end FoamCat.Webster
