/-
Central series and the pairs of classes of their action on the extra letter.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.DivergenceAdjoint
import Canon.Lemmas.GoldmanTuraev.Bridge.Necklace
import Canon.Lemmas.GoldmanTuraev.Centre.Duflo

/-!
# The centre and the adjoint action

If the class of a series is central for the necklace bracket, the derivation of a cyclic gradient
kills the pair of classes of its action on `T`.  Conversely the part with empty first word of this
pair is, up to sign, the necklace bracket.

## Main results

* `GoldmanTuraev.pairClass_tupleDer_adjointExtra_eq_zero`: central series give no pairs.
* `GoldmanTuraev.pairClass_tupleDer_adjointExtra_nil`: the part with empty first word.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The cyclic gradient gives a derivation that kills the sum of the letters. -/
theorem tupleDer_cyclicGradient_sum_gen (j : CyclicSeries K (Fin n)) :
    tupleDer (cyclicGradient j) (∑ i, Ass.gen i) = 0 := by
  simp only [map_sum, tupleDer_gen]
  exact sum_commutator_cyclicGradient j

/-- Power series of `y` give no pairs under a derivation that kills those of the powers of `y`. -/
theorem pairClass_tupleDer_adjointExtra_evalSeries {w : Fin n → Ass K (Fin n)} {y : Ass K (Fin n)}
    (hy : Ass.coeff [] y = 0)
    (h : ∀ m, pairClass (tupleDer (extendTuple w) (adjointExtra (y ^ m))) = 0)
    (p : PowerSeries K) :
    pairClass (tupleDer (extendTuple w) (adjointExtra (Ass.evalSeries p y))) = 0 := by
  funext cd
  set N := cd.1.length + cd.2.length + 2
  have hmem : Ass.evalSeries p y - ∑ m ∈ range N, PowerSeries.coeff m p • y ^ m ∈
      degreeGE (gradedPart K (Fin n)) N := by
    refine Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_
    rw [map_sub, Ass.coeff_evalSeries, map_sum, sub_eq_zero]
    simp only [map_smul, smul_eq_mul]
    refine sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
    · simp only [mem_range] at hm ⊢
      omega
    · simp only [mem_range] at hm
      rw [Ass.mem_degreeGE_iff_coeff.1 (Ass.pow_mem_degreeGE hy m) v (by omega), mul_zero]
  have e := pairClass_eq_zero_of_mem
    (tupleDer_mem_degreeGE (extendTuple w) (adjointExtra_mem_degreeGE hmem)) cd (by omega)
  simp only [map_sub, map_sum, map_smul, h, smul_zero, sum_const_zero, sub_zero] at e
  rw [e]
  rfl

/-- **Central series give no pairs.** -/
theorem pairClass_tupleDer_adjointExtra_eq_zero [CharZero K] {r : Ass K (Fin n)}
    (hr : ∀ a, necklaceBracket a (Ass.cyclicClass r) = 0) (j : CyclicSeries K (Fin n)) :
    pairClass (tupleDer (extendTuple (cyclicGradient j)) (adjointExtra r)) = 0 := by
  obtain ⟨h, h₀, hh⟩ := exists_eq_of_forall_necklaceBracket_eq_zero _ hr
  rw [pairClass_tupleDer_congr _ (isLinearExtra_adjointExtra _) (isLinearExtra_adjointExtra _)
    (pairClass_adjointExtra_congr hh)]
  simp only [map_sub, map_sum]
  rw [pairClass_tupleDer_adjointExtra_evalSeries (by simp [Ass.coeff_gen])
      (pairClass_tupleDer_adjointExtra_sum_gen_pow (tupleDer_cyclicGradient_sum_gen j)),
    sum_eq_zero fun i _ => pairClass_tupleDer_adjointExtra_evalSeries (by simp [Ass.coeff_gen])
      (pairClass_tupleDer_adjointExtra_gen_pow _ i) (h i), sub_zero]

/-- The part with empty first word of the pair of a derived action is the class of the derived
series. -/
theorem pairClass_tupleDer_adjointExtra_nil (w : Fin n → Ass K (Fin n)) (b : Ass K (Fin n))
    (d : Cycle (Fin n)) :
    pairClass (tupleDer (extendTuple w) (adjointExtra b))
        ((↑([] : List (Fin n)) : Cycle (Fin n)), d) = Ass.cyclicClass (tupleDer w b) d := by
  let H : Ass K (Fin (n + 1)) →ₗ[K] Ass K (Fin n) :=
    ofCoeff ∘ₗ LinearMap.pi fun q => Ass.coeff (Fin.last n :: q.map Fin.castSucc)
  have hH : ∀ (f : Ass K (Fin (n + 1))) (q : List (Fin n)),
      Ass.coeff q (H f) = Ass.coeff (Fin.last n :: q.map Fin.castSucc) f := fun f q => by
    simp [H, coeff_ofCoeff]
  have hb : H (adjointExtra b) = b := Ass.ext fun q => by rw [hH, coeff_extra_cons_adjointExtra]
  conv_rhs => rw [← hb]
  have hlen : ∀ {g : Ass K (Fin n)}, g ∈ degreeGE (gradedPart K (Fin n)) (d.length + 1) →
      Ass.cyclicClass g d = 0 := fun hg => by
    rw [Ass.cyclicClass_apply]
    refine sum_eq_zero fun v hv => Ass.mem_degreeGE_iff_coeff.1 hg v ?_
    rw [← Cycle.length_coe v, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hv)]
    omega
  refine (isLinearExtra_adjointExtra b).apply_eq_of_words
    (φ := LinearMap.proj ((↑([] : List (Fin n)) : Cycle (Fin n)), d) ∘ₗ pairClass ∘ₗ
      tupleDer (extendTuple w))
    (ψ := LinearMap.proj d ∘ₗ Ass.cyclicClass ∘ₗ tupleDer w ∘ₗ H) (d.length + 2)
    (fun g hg => ?_) (fun g hg => ?_) fun p q => ?_
  · exact pairClass_eq_zero_of_mem (tupleDer_mem_degreeGE _ hg)
      ((↑([] : List (Fin n)) : Cycle (Fin n)), d) (by simp)
  · refine hlen (tupleDer_mem_degreeGE _ (Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_))
    rw [hH]
    exact Ass.mem_degreeGE_iff_coeff.1 hg _ (by simp; omega)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, tupleDer_extendTuple_split, map_add,
    pairClass_split, Ass.cyclicClass_apply_nil]
  have hD : Ass.coeff [] (tupleDer w (word p)) = 0 := by
    rcases p with _ | ⟨i, p⟩
    · simp [word, tupleDer_one]
    · exact Ass.mem_degreeGE_one_iff.1 (tupleDer_mem_degreeGE w
        (Ass.degreeGE_antitone (by simp) (word_mem_degreeGE (i :: p))))
  have hHp : H (extend (word p) * extra * extend (word q)) =
      if p = [] then word q else 0 := Ass.ext fun v => by
    rw [hH, ← List.nil_append (Fin.last n :: List.map Fin.castSucc v), ← List.map_nil,
      coeff_split, Ass.coeff_prod_map_gen]
    by_cases hp : p = []
    · simp [hp]
    · rw [if_neg (Ne.symm hp), if_neg hp, zero_mul, map_zero]
  rw [hD, zero_mul, add_zero, hHp, Ass.coeff_prod_map_gen]
  by_cases hp : p = []
  · simp [hp]
  · simp [hp, Ne.symm hp]

end GoldmanTuraev

end
