import Canon.KLR.TensorProductGrading
import Canon.Lemmas.KLR.OneStrand
import Canon.Lemmas.KTheory.EulerForm
import Canon.Lemmas.KTheory.IdemSingle

/-!
# Small blocks of Webster's tensor product algebras

Facts on the blocks `T^λ_ν` of Webster's tensor product algebra that are known completely. In
the block without black strands `T^λ_0 = k`, concentrated in degree `0`; it is
finite-dimensional, and its Euler form takes the value `1` on the class of `T^λ_0`. Without
red strands all blocks are finite-dimensional. For one red strand of weight two and one black
strand, the constant term of the homomorphism to the dual numbers is a ring homomorphism
`T^λ → k` that vanishes in nonzero degrees. For one label and one red strand of weight at most
one, the blocks with two or more black strands vanish, so all blocks are finite-dimensional.
-/

universe u v

namespace KLR

namespace TensorProductAlgebra

open KTheory KTheory.GradedK0 IdemModule LaurentPolynomial

section General

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The idempotent `e(s)` of `T^λ` has degree `0`. -/
theorem idem_mem_grading (s : StendhalTriple lam ν) : idem Q lam s ∈ grading c d Q lam ν 0 :=
  mk_mem_grading Q lam c d (StendhalAlgebra.idem_mem_grading Q lam c d s)

/-! ### No black strands -/

/-- Without black strands, every element of `T^λ_0` has degree `0`. -/
theorem mem_grading_zero_zero (x : TensorProductAlgebra Q lam (0 : Multiset I)) :
    x ∈ grading c d Q lam (0 : Multiset I) 0 := by
  obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q lam).2 x
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_grading Q lam c d)

/-- Without black strands, the idempotent of the only triple is `1`. -/
theorem idem_eq_one_zero (s : StendhalTriple lam (0 : Multiset I)) : idem Q lam s = 1 := by
  rw [← mk_idem, StendhalAlgebra.idem_eq_one_zero, map_one]

/-- Without black strands, the inverse of the isomorphism `k → T^λ_0`. -/
noncomputable def toBase : TensorProductAlgebra Q lam (0 : Multiset I) →+* k :=
  ((RingEquiv.ofBijective (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I)))
    (algebraMap_zero_bijective Q lam)).symm : TensorProductAlgebra Q lam (0 : Multiset I) →+* k)

/-- The inverse of the isomorphism `k → T^λ_0` sends `1` to `1`. -/
theorem toBase_one : toBase Q lam (1 : TensorProductAlgebra Q lam (0 : Multiset I)) = 1 :=
  map_one _

/-- The block without black strands is finitely generated as a module over `k`. -/
theorem finite_zero : Module.Finite k (TensorProductAlgebra Q lam (0 : Multiset I)) :=
  Module.Finite.of_surjective (Algebra.linearMap k (TensorProductAlgebra Q lam 0))
    (algebraMap_zero_bijective Q lam).2

/-- Without red strands every block is finitely generated as a module over `k`: it is `k` or
the zero ring. -/
theorem finite_of_no_red (lam : Fin 0 → I → ℕ) (ν : Multiset I) :
    Module.Finite k (TensorProductAlgebra Q lam ν) := by
  by_cases hν : ν = 0
  · subst hν
    exact finite_zero Q lam
  · have := subsingleton_of_no_red Q lam hν
    exact Module.Finite.of_surjective (0 : k →ₗ[k] TensorProductAlgebra Q lam ν)
      fun x => ⟨0, Subsingleton.elim _ _⟩

variable [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

/-- Without black strands, `T^λ_0` has no nonzero elements of nonzero degree. -/
theorem eq_zero_of_mem_grading_zero {m : ℤ} (hm : m ≠ 0)
    {x : TensorProductAlgebra Q lam (0 : Multiset I)}
    (hx : x ∈ grading c d Q lam (0 : Multiset I) m) : x = 0 := by
  rw [← DirectSum.decompose_of_mem_same (grading c d Q lam (0 : Multiset I))
    (mem_grading_zero_zero c d Q lam x)]
  exact DirectSum.decompose_of_mem_ne (grading c d Q lam (0 : Multiset I)) hx hm

end General

/-! ### The Euler form of the block without black strands -/

section Euler

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ)

/-- Without black strands, the homogeneous component of degree `n` of `T^λ_0 = k` has
dimension `1` for `n = 0` and `0` otherwise. -/
theorem finrank_grading_zero (n : ℤ) :
    Module.finrank k (grading c d Q lam (0 : Multiset I) n) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    have htop : grading c d Q lam (0 : Multiset I) 0 = ⊤ :=
      eq_top_iff.2 fun x _ => mem_grading_zero_zero c d Q lam x
    rw [htop, finrank_top, if_pos rfl,
      ← (LinearEquiv.ofBijective (Algebra.linearMap k (TensorProductAlgebra Q lam 0))
        (algebraMap_zero_bijective Q lam)).finrank_eq, Module.finrank_self]
  · have hbot : grading c d Q lam (0 : Multiset I) n = ⊥ :=
      eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2
        (eq_zero_of_mem_grading_zero c d Q lam hn hx)
    rw [hbot, finrank_bot, if_neg hn]

/-- The Euler form of the block without black strands, where `T^λ_0 = k`, takes the value `1`
on the class of `T^λ_0` with itself. -/
theorem isEulerForm_one_zero
    {B : GradedK0 (grading c d Q lam (0 : Multiset I)) →+
      GradedK0 (grading c d Q lam (0 : Multiset I)) →+ LaurentPolynomial ℤ}
    (h : GradedK0.IsEulerForm B) :
    B (ofIdem (Datum.single (1 : TensorProductAlgebra Q lam (0 : Multiset I)) (one_mul 1)
        (one_mem_grading Q lam c d) 0))
      (ofIdem (Datum.single (1 : TensorProductAlgebra Q lam (0 : Multiset I)) (one_mul 1)
        (one_mem_grading Q lam c d) 0)) = 1 := by
  refine LaurentPolynomial.ext fun n => ?_
  rw [(h.coeff_ofIdem_single 1 (one_mul 1) (one_mem_grading Q lam c d) 0 1 (one_mul 1)
    (one_mem_grading Q lam c d) 0 n).2, add_zero, sub_zero, corner_one_one,
    finrank_grading_zero, ← T_zero, T_apply]
  by_cases hn : n = 0
  · rw [if_pos hn, if_pos hn.symm, Nat.cast_one]
  · rw [if_neg hn, if_neg (Ne.symm hn), Nat.cast_zero]

end Euler

/-! ### One red strand of weight two and one black strand -/

section Dual

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)

/-- For one red strand with `λ^i = 2` and one black strand with label `i`, the ring
homomorphism `T^λ → k` that is the constant term of the homomorphism to the dual numbers. -/
noncomputable def dualTrace : TensorProductAlgebra Q lam ({i} : Multiset I) →+* k :=
  (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k).comp
    (dualRep Q lam i hlam : TensorProductAlgebra Q lam ({i} : Multiset I) →+* DualNumber k)

/-- The constant term sends the idempotent of the triple with the black strand on the right
of the red strand to `1`. -/
theorem dualTrace_idem {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    dualTrace Q lam i hlam (idem Q lam s) = 1 := by
  change TrivSqZeroExt.fst (dualRep Q lam i hlam (idem Q lam s)) = 1
  rw [dualRep_idem Q lam i hlam hs]
  rfl

/-- The constant term vanishes on the elements of nonzero degree. -/
theorem dualTrace_eq_zero_of_mem_grading {m : ℤ} (hm : m ≠ 0)
    {x : TensorProductAlgebra Q lam ({i} : Multiset I)}
    (hx : x ∈ grading c d Q lam ({i} : Multiset I) m) : dualTrace Q lam i hlam x = 0 :=
  (dualRep_mem_dualGrading Q lam i hlam c d hx).1 hm

end Dual

/-! ### One label and one red strand of weight at most one -/

section Vector

open KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- With one label, one red strand of weight at most one and at least two black strands, every
idempotent `e(s)` vanishes in `T^λ`: for the triple with the red strand on the left, the dot on
the first black strand vanishes by the cyclotomic relation, and the relations of the nil Hecke
algebra then give `ψ = ψ e = -ψ ψ y = 0` and `e = -ψ y = 0`. -/
theorem idem_eq_zero_of_two_le [Subsingleton I] (lam : Fin 1 → I → ℕ) (h1 : ∀ i, lam 0 i ≤ 1)
    {ν : Multiset I} (hν : 2 ≤ Multiset.card ν) (s : StendhalTriple lam ν) :
    idem Q lam s = 0 := by
  have hviol : ∀ t : StendhalTriple lam ν, t.kappa 0 ≠ 0 → t.IsViolated := fun t ht =>
    ⟨⟨0, by omega⟩, fun m => by
      rw [Subsingleton.elim m 0]
      exact Nat.pos_of_ne_zero fun h => ht (Fin.ext h)⟩
  by_cases hs : s.kappa 0 = 0
  · obtain ⟨t, ht⟩ := s.exists_step 0 (by rw [hs]; simp only [Fin.val_zero]; omega)
      (fun m' hm' => absurd (Subsingleton.elim m' 0) (ne_of_gt hm'))
    have htv : t.IsViolated := hviol t fun h => by
      have := ht.kappa_eq
      rw [h, hs] at this
      simp at this
    have h0 := mk_dot_pow_mul_idem_eq_zero Q lam ht htv
    have hle := h1 (s.seq ht.strand)
    by_cases hl : lam 0 (s.seq ht.strand) = 0
    · rw [hl, pow_zero, one_mul] at h0
      exact h0
    · have hl1 : lam 0 (s.seq ht.strand) = 1 := by omega
      rw [hl1, pow_one, StendhalAlgebra.dot_mul_idem] at h0
      let a : Fin (Multiset.card ν - 1) := ⟨0, by omega⟩
      have hlo : lo a = ht.strand := Fin.ext (by
        rw [StendhalTriple.Step.strand_val, hs]
        rfl)
      have hadj : s.Adjacent a := fun m => by
        rw [Subsingleton.elim m 0, hs]
        simp [a]
      have heq : s.seq (lo a) = s.seq (hi a) := Subsingleton.elim _ _
      have r1 := congrArg (mk Q lam) (StendhalAlgebra.cross_mul_dot_hi_of_eq Q lam hadj heq)
      rw [hlo, map_mul, map_add, map_mul, h0, zero_mul, mk_idem] at r1
      have key : ∀ (s' : StendhalTriple lam ν) (h' : s'.Adjacent a), s' = s →
          StendhalAlgebra.cross Q lam a s' h' * StendhalAlgebra.cross Q lam a s hadj = 0 →
          StendhalAlgebra.cross Q lam a s hadj * StendhalAlgebra.cross Q lam a s hadj = 0 := by
        rintro s' h' rfl h
        exact h
      have r2 := congrArg (mk Q lam) (key _ _ (StendhalTriple.swap_eq_self heq)
        (StendhalAlgebra.cross_mul_cross_of_eq Q lam hadj heq))
      rw [map_mul, map_zero] at r2
      have r3 := congrArg (mk Q lam) (StendhalAlgebra.cross_mul_idem Q lam a s hadj)
      rw [map_mul, mk_idem] at r3
      have he : idem Q lam s = -(mk Q lam (StendhalAlgebra.cross Q lam a s hadj) *
          mk Q lam (StendhalAlgebra.dot Q lam (hi a) s)) := eq_neg_of_add_eq_zero_right r1
      have hψ : mk Q lam (StendhalAlgebra.cross Q lam a s hadj) = 0 := by
        rw [← r3, he, mul_neg, ← mul_assoc, r2, zero_mul, neg_zero]
      rw [he, hψ, zero_mul, neg_zero]
  · exact idem_eq_zero_of_isViolated Q lam (hviol s hs)

/-- With one label, one red strand of weight at most one and at least two black strands, the
algebra `T^λ` is zero. -/
theorem subsingleton_of_two_le [Subsingleton I] (lam : Fin 1 → I → ℕ) (h1 : ∀ i, lam 0 i ≤ 1)
    {ν : Multiset I} (hν : 2 ≤ Multiset.card ν) : Subsingleton (TensorProductAlgebra Q lam ν) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← sum_idem Q lam]
  exact (Finset.sum_eq_zero fun s _ => idem_eq_zero_of_two_le Q lam h1 hν s).symm

/-- With one label and one red strand of weight at most one, every block of `T^λ` is finitely
generated as a module over `k`: it is `k` without black strands, `k` or zero for one black
strand, and zero for more. -/
theorem finite_of_le_one [Nontrivial k] [Subsingleton I] (lam : Fin 1 → I → ℕ)
    (h1 : ∀ i, lam 0 i ≤ 1) (ν : Multiset I) : Module.Finite k (TensorProductAlgebra Q lam ν) := by
  rcases Nat.lt_or_ge (Multiset.card ν) 2 with h | h
  · rcases Nat.lt_or_ge (Multiset.card ν) 1 with h' | h'
    · have hν : ν = 0 := Multiset.card_eq_zero.1 (by omega)
      subst hν
      exact finite_zero Q lam
    · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card ν = 1 by omega)
      exact Module.Finite.of_basis (dotBasis Q lam i)
  · have := subsingleton_of_two_le Q lam h1 h
    exact Module.Finite.of_surjective (0 : k →ₗ[k] TensorProductAlgebra Q lam ν)
      fun x => ⟨0, Subsingleton.elim _ _⟩

end Vector

end TensorProductAlgebra

end KLR
