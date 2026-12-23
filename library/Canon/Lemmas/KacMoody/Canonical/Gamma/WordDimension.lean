import Canon.Lemmas.KacMoody.Canonical.Gamma.Pairing

/-!
# The dimensions of `1_s R(ν)_N 1_t` for an orientation of a Dynkin graph

For an orientation of a graph of finite type and any field, the dimension of the space
`1_s R(ν)_N 1_t` is the coefficient of `q ^ N` in the value of Lusztig's form at the words of the
sequences `s` and `t`: the `E`-half of the pairing of graded dimensions of Hom spaces.

## Main results

* `KLRAlgebra.finrank_grading_eq_coeff_form_word`: the dimension as a coefficient of the form.
-/

universe u w

open scoped RatFunc

namespace KLRAlgebra

open QuantumGroup

/-- For an orientation of a graph of finite type the dimension of `1_s R(ν)_N 1_t` is the
coefficient of `q ^ N` in Lusztig's form at the words of `s` and `t`. -/
theorem finrank_grading_eq_coeff_form_word {I : Type u} [Fintype I] [DecidableEq I] (D : Digraph I)
    [Fact (D.toSimpleGraphStrict = ⊥)]
    (hfin : (graphCartanDatum D.toSimpleGraphInclusive).IsFiniteType) (k : Type w) [Field k]
    {ν : Multiset I} (s t : Seq ν) (N : ℤ) :
    ((Module.finrank k ((grading (graphForm D.toSimpleGraphInclusive)
        (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) ν N).map
      ((LinearMap.mulLeft k (idem (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) s)).comp
        (LinearMap.mulRight k
          (idem (orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩) t)))) : ℤ) : ℚ) =
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form (graphCartanDatum D.toSimpleGraphInclusive)
          (LusztigFree.word (List.ofFn s.1)) (LusztigFree.word (List.ofFn t.1)))).coeff N := by
  obtain ⟨γ, h1, h2, -, -, -⟩ := exists_gamma_orientedDatum D hfin k
  let c := graphForm D.toSimpleGraphInclusive
  let Q := orientedDatum (k := k) ⟨fun i j => PLift (D.Adj i j)⟩
  obtain ⟨B, hB⟩ := K0.exists_isGdimPairing_of_pos c Q fun i => by
    rw [(Fact.out : ∀ i, c i i = 2) i]
    norm_num
  obtain ⟨μ, s', hs, hss, es⟩ := K0.exists_seq_divClass_simpleWord c Q s.1
  obtain ⟨μ', t', ht, htt, et⟩ := K0.exists_seq_divClass_simpleWord c Q t.1
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj (Seq.sigma_eq_of_entries s.1 s s' rfl hs (fun _ => rfl) hss)
  obtain ⟨rfl, e₂⟩ := Sigma.mk.inj (Seq.sigma_eq_of_entries t.1 t t' rfl ht (fun _ => rfl) htt)
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  have key := coeff_pairing_gamma D hfin k γ h1 h2 hB
    (LusztigAlgebraB.integralWord _ (List.ofFn s.1))
    (LusztigAlgebraB.integralWord _ (List.ofFn t.1)) N
  rw [h2 _ _ (coe_integralWord_eq_prod_dividedPower _ _ (List.ofFn s.1)),
    h2 _ _ (coe_integralWord_eq_prod_dividedPower _ _ (List.ofFn t.1)), es, et,
    K0.IsGdimPairing.coeff_apply_idem c Q hB] at key
  rw [key, LusztigAlgebraB.coe_integralWord, LusztigAlgebraB.coe_integralWord,
    LusztigAlgebraB.form_mk]

end KLRAlgebra
