import Canon.KLR.DividedSequenceIdempotent
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.NilIdempotent
import Canon.Lemmas.KLR.NilHeckeClass
import Canon.Lemmas.KLR.NilHeckePoints
import Canon.Lemmas.KLR.IndecomposableProjective

/-!
# Lemmas on the idempotent of a divided-power sequence

The idempotent `1_i` of a divided-power sequence is an idempotent of degree `0`. For a
sequence with one block it is the idempotent of the nilHecke ring, and for the block `i^(2)`
it is not zero and is annihilated on the right by its flip `ψ(1_i)`. If all exponents are `1` it
is the idempotent of the sequence of its letters.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The element `1_i` of a divided-power sequence is an idempotent. -/
theorem dividedSeqIdem_mul_self :
    ∀ w : List (I × ℕ), dividedSeqIdem Q w * dividedSeqIdem Q w = dividedSeqIdem Q w
  | [] => one_mul 1
  | p :: w => by
    change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w) *
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w) =
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, nilIdem_mul_self,
      dividedSeqIdem_mul_self w]

/-- The idempotent `1_i` of a divided-power sequence is homogeneous of degree `0`. -/
theorem dividedSeqIdem_mem_grading (c : I → I → ℤ) :
    ∀ w : List (I × ℕ), dividedSeqIdem Q w ∈ grading c Q (divContent w) 0
  | [] => one_mem_grading c Q _
  | p :: w => by
    have h := juxt_mem_grading Q c (nilIdem_mem_grading Q c p.1 p.2)
      (dividedSeqIdem_mem_grading c w)
    rw [add_zero] at h
    exact h

/-- A sequence with one block `i^(n)` has the idempotent `e_{i,n}` of the nilHecke ring. -/
theorem dividedSeqIdem_singleton (p : I × ℕ) :
    dividedSeqIdem Q [p] =
      congr Q (add_zero (p.2 • ({p.1} : Multiset I))).symm (nilIdem Q p.1 p.2) := by
  have h := juxt_tmul_one Q (ν := p.2 • ({p.1} : Multiset I)) (nilIdem Q p.1 p.2)
  change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] (1 : KLRAlgebra Q 0)) = _
  rw [← congr_symm_apply Q (add_zero (p.2 • ({p.1} : Multiset I)))]
  exact (AlgEquiv.eq_symm_apply _).2 h

/-- The idempotent of a divided-power sequence is the idempotent `divIdem` that cuts out the
module of the class `K0.divClass`. -/
theorem dividedSeqIdem_eq_divIdem : ∀ w : List (I × ℕ), dividedSeqIdem Q w = divIdem Q w
  | [] => rfl
  | p :: w => by
    change juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] dividedSeqIdem Q w) =
      juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem Q w)
    rw [dividedSeqIdem_eq_divIdem w]

/-- The flip `ψ(1_i)` of the idempotent of a divided-power sequence is an idempotent. -/
theorem psi_dividedSeqIdem_mul_self (w : List (I × ℕ)) :
    psi Q (divContent w) (dividedSeqIdem Q w) * psi Q (divContent w) (dividedSeqIdem Q w) =
      psi Q (divContent w) (dividedSeqIdem Q w) := by
  rw [← psi_mul, dividedSeqIdem_mul_self]

/-- A sequence with the one block `i^(1)` has the idempotent `1`. -/
theorem dividedSeqIdem_single_one (i : I) : dividedSeqIdem Q [(i, 1)] = 1 := by
  rw [dividedSeqIdem_singleton]
  change congr Q _ (nilIdem Q i 1) = 1
  rw [nilIdem_one, map_one]

/-- The idempotent of a divided-power sequence all of whose exponents are `1` is the idempotent
of a sequence whose entries are the letters of the blocks, in their order. -/
theorem exists_dividedSeqIdem_eq_idem (w : List (I × ℕ)) (hw : ∀ p ∈ w, p.2 = 1) :
    ∃ s : Seq (divContent w), List.ofFn s.1 = w.map Prod.fst ∧ dividedSeqIdem Q w = idem Q s := by
  induction w with
  | nil =>
    obtain ⟨s⟩ := Seq.nonempty (divContent ([] : List (I × ℕ)))
    exact ⟨s, List.ofFn_zero,
      (idem_eq_one_of_forall_eq Q (fun x hx => absurd hx (Multiset.notMem_zero x)) s).symm⟩
  | cons p w ih =>
    obtain ⟨s, hs, hidem⟩ := ih fun q hq => hw q (List.mem_cons_of_mem p hq)
    obtain ⟨l, n⟩ := p
    obtain rfl : n = 1 := hw (l, n) List.mem_cons_self
    obtain ⟨t⟩ := Seq.nonempty ((1 : ℕ) • ({l} : Multiset I))
    have hmem : ∀ x ∈ (1 : ℕ) • ({l} : Multiset I), x = l := fun x hx => by
      rw [one_smul] at hx
      exact Multiset.mem_singleton.1 hx
    have ht : idem Q t = 1 :=
      idem_eq_one_of_forall_eq Q (fun x hx y hy => (hmem x hx).trans (hmem y hy).symm) t
    have key : ∃ s' : Seq ((1 : ℕ) • ({l} : Multiset I) + divContent w),
        List.ofFn s'.1 = l :: w.map Prod.fst ∧
        juxt Q _ _ (nilIdem Q l 1 ⊗ₜ[k] dividedSeqIdem Q w) = idem Q s' := by
      refine ⟨t.append s, ?_, ?_⟩
      · have happ : List.ofFn (t.append s).1 = List.ofFn t.1 ++ List.ofFn s.1 := by
          rw [← List.ofFn_fin_append]
          exact (List.ofFn_congr (Multiset.card_add _ _) _).trans rfl
        rw [happ, hs]
        have h1 : Multiset.card ((1 : ℕ) • ({l} : Multiset I)) = 1 := by simp
        have h2 : (List.ofFn t.1).length = 1 := by rw [List.length_ofFn, h1]
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h2
        have h3 : x ∈ List.ofFn t.1 := by rw [hx]; exact List.mem_singleton_self x
        obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 h3
        rw [hx, hmem _ (t.mem a)]
        rfl
      · rw [nilIdem_one, hidem, ← ht, juxt_idem_tmul_idem]
    exact key

/-- If every exponent of a divided-power sequence is `1`, its idempotent is the idempotent
`1_s` of the sequence `s` of its letters. -/
theorem dividedSeqIdem_eq_idem_of_forall_eq_one (w : List (I × ℕ)) (hw : ∀ p ∈ w, p.2 = 1)
    (s : Seq (divContent w))
    (hs : ∀ a : Fin (Multiset.card (divContent w)), (w.map Prod.fst)[(a : ℕ)]? = some (s a)) :
    dividedSeqIdem Q w = idem Q s := by
  obtain ⟨s', hs', h⟩ := exists_dividedSeqIdem_eq_idem Q w hw
  have : s = s' := Seq.ext fun a => by
    have h1 := hs a
    rw [← hs', List.getElem?_ofFn] at h1
    simp only [a.2, ↓reduceDIte, Option.some.injEq] at h1
    exact h1.symm
  rw [this, h]

/-- Over a nonzero ring the idempotent of the sequence `i^(2)` is not zero. -/
theorem dividedSeqIdem_two_ne_zero [Nontrivial k] (i : I) : dividedSeqIdem Q [(i, 2)] ≠ 0 := by
  rw [dividedSeqIdem_singleton]
  change congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm (nilIdem Q i 2) ≠ 0
  exact fun h => (nilIdem_two_ne Q i).1
    ((congr Q (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm).injective
      (h.trans (map_zero _).symm))

/-- The idempotent of the sequence `i^(2)` is annihilated on the right by its flip:
`1_i ψ(1_i) = x_1 τ τ x_1 = 0`. -/
theorem dividedSeqIdem_two_mul_psi (i : I) :
    dividedSeqIdem Q [(i, 2)] * psi Q (divContent [(i, 2)]) (dividedSeqIdem Q [(i, 2)]) = 0 := by
  have hμ : (2 : ℕ) • ({i} : Multiset I) = divContent [(i, 2)] :=
    (add_zero ((2 : ℕ) • ({i} : Multiset I))).symm
  have hcard : 0 < Multiset.card (divContent [(i, 2)]) - 1 := by
    rw [← hμ]
    simp
  have hall : ∀ x ∈ divContent [(i, 2)], ∀ y ∈ divContent [(i, 2)], x = y := by
    rw [← hμ]
    intro x hx y hy
    rw [Multiset.mem_nsmul] at hx hy
    rw [Multiset.mem_singleton.1 hx.2, Multiset.mem_singleton.1 hy.2]
  rw [dividedSeqIdem_singleton]
  change congr Q hμ (nilIdem Q i 2) * psi Q (divContent [(i, 2)]) (congr Q hμ (nilIdem Q i 2)) = 0
  rw [psi_congr_nilIdem_two Q i hμ ⟨0, hcard⟩, congr_nilIdem_two Q i hμ ⟨0, hcard⟩,
    mul_assoc, ← mul_assoc (crossSum Q _), crossSum_sq_of_forall_eq Q hall, zero_mul, mul_zero]

/-- Over a nonzero ring the flip of the idempotent of the sequence `i^(2)` is not zero. -/
theorem psi_dividedSeqIdem_two_ne_zero [Nontrivial k] (i : I) :
    psi Q (divContent [(i, 2)]) (dividedSeqIdem Q [(i, 2)]) ≠ 0 := fun h =>
  dividedSeqIdem_two_ne_zero Q i (by
    rw [← psi_psi Q (dividedSeqIdem Q [(i, 2)]), h, map_zero])

/-- With rational coefficients the idempotent of a sequence with one block `i^(n)` is not
zero. -/
theorem dividedSeqIdem_single_ne_zero {I : Type*} (Q : I → I → MvPolynomial (Fin 2) ℚ) (i : I)
    (n : ℕ) : dividedSeqIdem Q [(i, n)] ≠ 0 := by
  rw [dividedSeqIdem_singleton]
  change congr Q (add_zero (n • ({i} : Multiset I))).symm (nilIdem Q i n) ≠ 0
  exact fun h => nilIdem_ne_zero Q i n
    ((congr Q (add_zero (n • ({i} : Multiset I))).symm).injective (h.trans (map_zero _).symm))

/-- With rational coefficients the flip of the idempotent of a sequence with one block
`i^(n)` is not zero. -/
theorem psi_dividedSeqIdem_single_ne_zero {I : Type*} (Q : I → I → MvPolynomial (Fin 2) ℚ)
    (i : I) (n : ℕ) : psi Q (divContent [(i, n)]) (dividedSeqIdem Q [(i, n)]) ≠ 0 := fun h =>
  dividedSeqIdem_single_ne_zero Q i n (by
    rw [← psi_psi Q (dividedSeqIdem Q [(i, n)]), h, map_zero])

end KLRAlgebra
