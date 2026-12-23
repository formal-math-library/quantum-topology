import Canon.Lemmas.KLR.Extremal.Longest

/-!
# Dots on the last strand

For a longest word, as many dots on the last strand as the dual weight tells are zero in the
cyclotomic quotient of the quiver Hecke algebra.

## Main definitions

* `KLR.Extremal.besideDots`: the diagrams that vanish beside a strand with dots.

## Main results

* `KLR.Extremal.dotAt_last_pow_mul_idem_mem`: the dots on the last strand.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster QuantumGroup KLR.CupCap FloerLinks.Webster
open FoamCat.Webster (natCast_dualWeight dualWeight_eq_of_isLongestWord content_eq_divContent
  content_eq_of_isLongestWord)
open KacMoody (wordIdem)

section Beside

variable {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {n : I → ℕ}
  {ν : Multiset I} {i : I}

/-- Dots on the last strand beside vertical strands. -/
theorem dotAt_card_pow_mul_splitIdem (m : ℕ) :
    dotAt Q (ν + {i}) (Multiset.card ν) ^ m * splitIdem Q ν {i} =
      juxt Q ν {i} (1 ⊗ₜ (dotAt Q {i} 0 ^ m)) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, juxt_tmul_one_eq_juxtFirst, juxtFirst_one]
  | succ m ih =>
    rw [pow_succ, mul_assoc, ← juxtFirst_one, dotAt_card_mul_juxtFirst, juxtFirst_one, ← mul_assoc,
      ih, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]

variable (Q n ν i) in
/-- The diagrams that are in the cyclotomic ideal beside a strand with dots. -/
def besideDots (m : ℕ) : Ideal (KLRAlgebra Q ν) where
  carrier := {z | juxt Q ν {i} (z ⊗ₜ (dotAt Q {i} 0 ^ m)) ∈ cycIdeal Q n (ν + {i})}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, TensorProduct.zero_tmul, map_zero]
    exact zero_mem _
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, TensorProduct.add_tmul, map_add]
    exact add_mem hx hy
  smul_mem' a x hx := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, ← one_mul (dotAt Q {i} 0 ^ m),
      ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

instance (m : ℕ) : (besideDots Q n ν i m).IsTwoSided where
  mul_mem_of_left {x} a hx := by
    show juxt Q ν {i} ((x * a) ⊗ₜ (dotAt Q {i} 0 ^ m)) ∈ cycIdeal Q n (ν + {i})
    rw [← mul_one (dotAt Q {i} 0 ^ m), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    exact Ideal.mul_mem_right _ _ hx

end Beside

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {n : I → ℕ} {ν : Multiset I} {i : I}

/-- **The last dots of a divided power** that is added, beside an idempotent with a line. -/
theorem juxt_one_mem_besideDots {e : KLRAlgebra Q ν} (hee : e * e = e)
    (he : e ∈ grading C.pairing Q ν 0) (hline : IsLine (cycIdeal Q n ν) e)
    (h : tailIdem Q ν i 1 ∈ cycIdeal Q n ν) {b : ℕ}
    (hm : n i * C.pairing i i - 2 * (ν.map fun x => C.pairing x i).sum =
      (b + 1 : ℕ) * C.pairing i i) :
    juxt Q ν (b • ({i} : Multiset I)) (e ⊗ₜ 1) ∈
      besideDots Q n (ν + b • ({i} : Multiset I)) i (b + 1) := by
  let f : KLRAlgebra Q ((b + 1) • ({i} : Multiset I)) →ₙₐ[k]
      KLRAlgebra Q (ν + (b + 1) • ({i} : Multiset I)) ⧸ cycIdeal Q n _ :=
    (Ideal.Quotient.mkₐ k (cycIdeal Q n (ν + (b + 1) • ({i} : Multiset I))) : _ →ₙₐ[k] _).comp
      ((juxt Q ν _).comp (tmulLeftHom e hee))
  have h1 : f (dotAt Q _ b ^ (b + 1)) = 0 := FurtherTheory.Webster.map_dot_pow_eq_zero
    (isNilHecke Q (forall_eq_nsmul_singleton i (b + 1)))
    (f : KLRAlgebra Q ((b + 1) • ({i} : Multiset I)) →ₙ+*
      KLRAlgebra Q (ν + (b + 1) • ({i} : Multiset I)) ⧸ cycIdeal Q n _)
    (Ideal.Quotient.eq_zero_iff_mem.2 (juxt_dotAt_pow_mem hee he hline h hm b.succ_pos))
    (b := b) (by simp)
  have h2 : ∀ μ : Multiset I, (b + 1) • {i} = μ →
      juxt Q ν μ (e ⊗ₜ (dotAt Q μ b ^ (b + 1))) ∈ cycIdeal Q n (ν + μ) := by
    rintro _ rfl
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have h3 := h2 _ (succ_nsmul {i} b)
  have h4 := dotAt_card_pow_mul_splitIdem (Q := Q) (ν := b • ({i} : Multiset I)) (i := i) (b + 1)
  rw [splitIdem_eq_one (by rw [← succ_nsmul]; exact forall_eq_nsmul_singleton i _), mul_one,
    Multiset.card_nsmul, Multiset.card_singleton, mul_one] at h4
  rwa [h4, ← juxt_assoc, congr_mem_cycIdeal_iff] at h3

/-- What contains an idempotent beside some strands contains the sequences that split through it. -/
theorem idem_append_mem {μ : Multiset I} {J : Ideal (KLRAlgebra Q (ν + μ))} [J.IsTwoSided]
    {s : Seq ν} {t : Seq μ} {e : KLRAlgebra Q ν} {G : ℤ → Set (KLRAlgebra Q ν)} {P}
    (h : HasSplitting G (idem Q s) e P) (ht : idem Q t = 1) (he : juxt Q ν μ (e ⊗ₜ 1) ∈ J) :
    idem Q (s.append t) ∈ J := by
  obtain ⟨ι, _, _, a, c, δ, h1, -, h2, -⟩ := h
  rw [← juxt_idem_tmul_idem, ht, ← h2, TensorProduct.sum_tmul, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  have h3 : juxt Q ν μ ((a j * c j) ⊗ₜ 1) = juxt Q ν μ (a j ⊗ₜ 1) * juxt Q ν μ (e ⊗ₜ 1) *
      juxt Q ν μ (c j ⊗ₜ 1) := by
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, (h1 j).2.2.1, one_mul, one_mul]
  rw [h3]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ he)

variable [Fintype I] [DecidableEq I] {w : List I}

variable (C n) in
/-- Monomials with one letter less than the lowest weight are multiples of one of them. -/
theorem exists_eq_smul_of_concat (hw : C.IsLongestWord w) {L L₀ : List I}
    (hL : ((L ++ [i] : List I) : Multiset I) = content C w n)
    (hL₀ : ((L₀ ++ [i] : List I) : Multiset I) = content C w n) (h : monomialVector C n L₀ ≠ 0) :
    ∃ r : RatFunc ℚ, monomialVector C n L = r • monomialVector C n L₀ := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (monomialVector_mem_span_opE C n hC hw hL)
  obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 (monomialVector_mem_span_opE C n hC hw hL₀)
  have hr0 : r' ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr'
    exact h hr'.symm
  exact ⟨r * r'⁻¹, by rw [← hr, ← hr', smul_smul, inv_mul_cancel_right₀ hr0]⟩

/-- **Dots on the last strand**: their power given by the dual weight is zero in the cyclotomic
quotient for a longest word. -/
theorem dotAt_last_pow_mul_idem_mem (hw : C.IsLongestWord w)
    (hν : (letters (extremalSequence C w fun j => (n j : ℤ)) : Multiset I) = ν) {s : Seq ν}
    (hs : label s (Multiset.card ν - 1) = some i) :
    dotAt Q ν (Multiset.card ν - 1) ^ dualWeight C w n i * idem Q s ∈ cycIdeal Q n ν := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  obtain ⟨v, hv⟩ : ∃ v, C.IsLongestWord (v ++ [i]) := by
    obtain ⟨u, hu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
    exact ⟨u.reverse, by simpa using CartanDatum.IsLongestWord.reverse C hu⟩
  have hcard : 0 < Multiset.card ν := by
    by_contra h
    rw [label_of_le s (by omega)] at hs
    exact absurd hs (by simp)
  have hends : EndsIn i 1 s := endsIn_iff.2 ⟨hcard, fun p hp h => by
    rwa [show p = Multiset.card ν - 1 by omega]⟩
  rw [dualWeight_eq_of_isLongestWord C hw hv, ← tailIdem_mul_idem hends, ← mul_assoc]
  refine Ideal.mul_mem_right _ _ ?_
  rw [coe_letters, ← content_eq_divContent, content_eq_of_isLongestWord C hw hv] at hν
  have hv' := CartanDatum.IsReducedWord.of_append_left C hv.1
  have htail := tailIdem_one_mem_cycIdeal (Q := Q) (n := n) hC hv.1 rfl
  have hpos := weightWord_nonneg n hC hv.1
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
  have hdual : dualWeight C (v ++ [i]) n i = m := by
    have h1 := natCast_dualWeight C hv n i
    have h2 : C.simpleRoot i i = 2 := C.cartan_diag i
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      CartanDatum.weightWord_cons, CartanDatum.simpleReflection, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, h2, hm] at h1
    omega
  have hL : extremalSequence C (v ++ [i]) (fun j => (n j : ℤ)) =
      extremalSequence C v (fun j => (n j : ℤ)) ++ [(i, m)] := by
    rw [extremalSequence_concat, hm, Int.toNat_natCast]
  have hm' : letters [(i, m)] = List.replicate m i := List.append_nil _
  obtain rfl : (letters (extremalSequence C v fun j => (n j : ℤ)) : Multiset I) + m • {i} = ν := by
    rw [← hν, content_eq_divContent, ← coe_letters, hL, letters_append, ← Multiset.coe_add,
      Multiset.nsmul_singleton, hm', Multiset.coe_replicate]
  rw [hdual]
  obtain _ | b := m
  · rw [pow_zero, one_mul]
    exact tailIdem_one_mem_cycIdeal hC hv.1 (by rw [zero_nsmul, add_zero])
  obtain ⟨e, he, hline, -⟩ := exists_isExtremalIdem (Q := Q) (n := n) hC hv' rfl
  have hmc := weightCoords_mul_pairing C n
    (letters (extremalSequence C v fun j => (n j : ℤ))) i
  rw [weightCoords_letters n hC hv', hm] at hmc
  have h1 := juxt_one_mem_besideDots he.1 he.2.1 hline htail hmc.symm
  have h2 : 1 ∈ besideDots Q n
      ((letters (extremalSequence C v fun j => (n j : ℤ)) : Multiset I) + b • {i}) i (b + 1) := by
    obtain ⟨s₀, hs₀, hsplit⟩ := he.2.2
    obtain ⟨t⟩ := Seq.nonempty (b • ({i} : Multiset I))
    have hmem := idem_append_mem hsplit
      (idem_eq_one_of_forall_eq Q (forall_eq_nsmul_singleton i b) t) h1
    rw [← KacMoody.wordIdem_ofFn] at hmem
    have ht : List.ofFn t.1 = List.replicate b i := List.eq_replicate_iff.2
      ⟨by simp, fun x hx => by
        obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 (t.mem a)).2⟩
    have hcont : ∀ L : List I, (L : Multiset I) =
        (letters (extremalSequence C v fun j => (n j : ℤ)) : Multiset I) + b • {i} →
        ((L ++ [i] : List I) : Multiset I) = content C (v ++ [i]) n := fun L h => by
      rw [hν, ← Multiset.coe_add, h, Multiset.coe_singleton, add_assoc, ← succ_nsmul]
    refine one_mem_of_forall_eq_smul C (fun z hz => juxt_mem_cycIdeal hz _) hmem fun K hK =>
      exists_eq_smul_of_concat C n hv (hcont K hK) (hcont _ (Seq.coe_ofFn _)) fun h0 => ?_
    have h3 := monomialVector_letters_extremalSequence C n (v ++ [i])
    have h4 : letters (extremalSequence C (v ++ [i]) fun j => (n j : ℤ)) =
        List.ofFn (s₀.append t).1 ++ [i] := by
      rw [hL, letters_append, hm', List.replicate_succ', ← List.append_assoc, Seq.ofFn_append, hs₀,
        ht]
    rw [h4, monomialVector_concat, h0, map_zero] at h3
    exact smul_ne_zero (divFactorial_ne_zero C _) (IntegrableModule.RootForm.extremalVector_ne_zero
      C n hC (CartanDatum.IsReducedWord.reverse C hv.1)) h3.symm
  have h3 : ∀ μ, (letters (extremalSequence C v fun j => (n j : ℤ)) : Multiset I) + b • {i} + {i} =
      μ → dotAt Q μ (Multiset.card μ - 1) ^ (b + 1) * tailIdem Q μ i 1 ∈ cycIdeal Q n μ := by
    rintro _ rfl
    rw [Multiset.card_add _ {i}, Multiset.card_singleton, Nat.add_sub_cancel, ← juxtFirst_tailIdem,
      tailIdem_zero, juxtFirst_one, dotAt_card_pow_mul_splitIdem]
    exact h2
  exact h3 _ (by rw [add_assoc, ← succ_nsmul])

end KLR.Extremal
