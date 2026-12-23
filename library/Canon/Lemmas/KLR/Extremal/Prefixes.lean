import Canon.Lemmas.KLR.Extremal.LineCorner
import Canon.Lemmas.KLR.Extremal.Weights
import Canon.Lemmas.KLR.ModuleExamples

/-!
# The divided powers of a reduced word

Along a reduced word the divided powers of its extremal sequence at a dominant weight `λ` are put
side by side. At each step the quotient of the quiver Hecke algebra by the cyclotomic ideal of `λ`
is not zero, and there is a line between two copies of the idempotent.

## Main results

* `KLR.Extremal.exists_isExtremalIdem`: the idempotent of a reduced word.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster QuantumGroup KLR.CupCap FloerLinks.Webster
open FurtherTheory.Webster (IsExtremalIdem)

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {n : I → ℕ}

omit hQ in
/-- Without strands there is only one diagram. -/
theorem isLine_zero : IsLine (cycIdeal Q n 0) 1 := fun x => by
  obtain ⟨r, rfl⟩ := (algebraMap_zero_bijective Q).surjective x
  refine ⟨r, ?_⟩
  rw [one_mul, mul_one, ← Algebra.algebraMap_eq_smul_one, sub_self]
  exact zero_mem _

omit hQ in
/-- It does not vanish. -/
theorem one_notMem_cycIdeal_zero : (1 : KLRAlgebra Q 0) ∉ cycIdeal Q n 0 := fun h => by
  have := nontrivial_zero Q
  refine one_ne_zero (α := KLRAlgebra Q (0 : Multiset I)) (cycIdeal_induction (p := fun x => x = 0)
    (fun a b => ?_) rfl (fun x y hx hy => by rw [hx, hy, add_zero]) h)
  rw [firstDots_eq_zero rfl, mul_zero, zero_mul]

omit hQ in
/-- The sum of the sequences that end in `i` is in an ideal if they are. -/
theorem tailIdem_mem {ν : Multiset I} {i : I} {m : ℕ} {J : Ideal (KLRAlgebra Q ν)}
    (h : ∀ s, EndsIn i m s → idem Q s ∈ J) : tailIdem Q ν i m ∈ J := by
  classical
  rw [tailIdem]
  exact Submodule.sum_mem _ fun s hs => h s (Finset.mem_filter.1 hs).2

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {w : List I}
include hQ hC

/-- **No diagram ends in a label that lengthens the word**, up to the cyclotomic ideal. -/
theorem tailIdem_one_mem_cycIdeal {i : I} (hw : C.IsReducedWord (w ++ [i])) {ν : Multiset I}
    (hν : (letters (extremalSequence C w fun j => (n j : ℤ)) : Multiset I) = ν) :
    tailIdem Q ν i 1 ∈ cycIdeal Q n ν := by
  refine tailIdem_mem fun s ⟨h1, h2⟩ => ?_
  have hlen : (List.ofFn s.1).length = Multiset.card ν := List.length_ofFn
  rcases List.eq_nil_or_concat' (List.ofFn s.1) with h3 | ⟨L, j, hL⟩
  · rw [h3, List.length_nil] at hlen
    omega
  · rw [hL, List.length_append, List.length_singleton] at hlen
    obtain rfl : j = i := by
      have h3 : (List.ofFn s.1)[L.length]'(by rw [List.length_ofFn]; omega) = j := by
        simp [hL]
      rw [← h3, List.getElem_ofFn]
      exact h2 _ (by simp; omega)
    obtain ⟨ℓ, hℓ⟩ := exists_functional_wordIdem C (le_refl (cycIdeal Q n ν))
    rw [← KacMoody.wordIdem_ofFn, ← hℓ, hL, monomialVector_concat_eq_zero n hC hw, map_zero]
    rw [← hL]
    exact Multiset.coe_eq_coe.1 (s.coe_ofFn.trans hν.symm)

/-- **The idempotent of a reduced word**: its cyclotomic quotient is not zero, and there is a line
between two copies of it. -/
theorem exists_isExtremalIdem (hw : C.IsReducedWord w) {ν : Multiset I}
    (hν : (letters (extremalSequence C w fun j => (n j : ℤ)) : Multiset I) = ν) :
    ∃ e : KLRAlgebra Q ν, IsExtremalIdem C n w e ∧ IsLine (cycIdeal Q n ν) e ∧
      (1 : KLRAlgebra Q ν) ∉ cycIdeal Q n ν := by
  induction w using List.reverseRecOn generalizing ν with
  | nil =>
    obtain rfl : (0 : Multiset I) = ν := hν
    exact ⟨1, ⟨one_mul 1, one_mem_grading _ Q _, hasSplitting_dividedSeqIdem C.pairing Q C.symm []⟩,
      isLine_zero, one_notMem_cycIdeal_zero⟩
  | append_singleton w i ih =>
    have hw' := CartanDatum.IsReducedWord.of_append_left C hw
    obtain ⟨e, he, hline, hne⟩ := ih hw' rfl
    have htail := tailIdem_one_mem_cycIdeal (Q := Q) (n := n) hC hw rfl
    obtain ⟨m, hm⟩ : ∃ m, m = (C.weightWord w.reverse (fun j => (n j : ℤ)) i).toNat := ⟨_, rfl⟩
    have hmc := weightCoords_mul_pairing C n
      (letters (extremalSequence C w fun j => (n j : ℤ))) i
    rw [weightCoords_letters n hC hw', ← Int.toNat_of_nonneg (weightWord_nonneg n hC hw),
      ← hm] at hmc
    have hL : extremalSequence C (w ++ [i]) (fun j => (n j : ℤ)) =
        extremalSequence C w (fun j => (n j : ℤ)) ++ [(i, m)] := by
      rw [extremalSequence_concat, hm]
    rw [hL] at hν
    have hm' : letters [(i, m)] = List.replicate m i := List.append_nil _
    obtain rfl :
        (letters (extremalSequence C w fun j => (n j : ℤ)) : Multiset I) + m • {i} = ν := by
      rw [← hν, letters_append, ← Multiset.coe_add, Multiset.nsmul_singleton, hm',
        Multiset.coe_replicate]
    refine ⟨juxt Q _ _ (e ⊗ₜ nilIdem Q i m), ⟨?_, ?_, ?_⟩,
      isLine_juxt_nilIdem he.1 he.2.1 hline htail hmc.symm, fun h1 => ?_⟩
    · rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, he.1, nilIdem_mul_self]
    · have h1 := juxt_mem_grading Q C.pairing he.2.1 (nilIdem_mem_grading Q C.pairing i m)
      rwa [add_zero] at h1
    · obtain ⟨s, hs, hsplit⟩ := he.2.2
      obtain ⟨t⟩ := Seq.nonempty (m • ({i} : Multiset I))
      have ht : idem Q t = 1 := idem_eq_one_of_forall_eq Q (forall_eq_nsmul_singleton i m) t
      rw [hL]
      refine ⟨s.append t, ?_, ?_⟩
      · rw [Seq.ofFn_append, hs, letters_append, hm']
        exact congrArg _ (List.eq_replicate_iff.2 ⟨by simp, fun x hx => by
          obtain ⟨b, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          exact Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 (t.mem b)).2⟩)
      · refine (hsplit.map₂ (juxtHom Q _ _) (fun y y' z z' => ?_)
          (fun d d' y z hy hz => juxt_mem_grading Q C.pairing hy hz)
          ((hasSplitting_nilIdem C.pairing Q C.symm i m).congr ht.symm rfl rfl)).congr
            (juxt_idem_tmul_idem Q s t) rfl ?_
        · show juxt Q _ _ ((y * y') ⊗ₜ[k] (z * z')) = _
          rw [← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
          rfl
        · rw [← map_mul]
          exact congrArg _ (by simp [dividedFactor])
    · exact tailIdem_notMem_cycIdeal (C := C) hne htail hmc.symm le_rfl rfl
        (mul_one (tailIdem Q _ i m) ▸ Ideal.mul_mem_left _ _ h1)

end KLR.Extremal
