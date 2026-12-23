import Canon.Lemmas.GeometricCanonicalBasis.FrameClass

/-!
# The products of divided powers span the weight spaces

The members of the canonical basis of weight `d` are linearly independent, and the products of
divided powers of weight `d` span the weight space.

## Main results

* `linearIndependent_canonicalMember`: the members of the canonical basis.
* `mem_span_dividedMonomial`: the products of divided powers.
-/

universe u

open QuantumGroup LusztigAlgebraB

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type u} [Finite I] {C : CartanDatum I} {d : I → ℕ}

/-- The members of the canonical basis of one weight are linearly independent. -/
theorem linearIndependent_canonicalMember :
    LinearIndependent (RatFunc ℚ) fun b : CanonicalMember C d => b.1 :=
  (isCanonicalBasisUpToSign_canonicalBasis C).2.2.2.linearIndependent.comp
    (fun b : CanonicalMember C d => (⟨b.1, b.2.1⟩ : canonicalBasis C))
    fun _ _ h => Subtype.ext (congrArg (fun b : canonicalBasis C => b.1) h)

/-- The sequences of pairs `(i, a)` of weight `d`. -/
abbrev FlagSequence (d : I → ℕ) : Type u :=
  Σ m : ℕ, {ν : Fin m → I × ℕ // ∑ r, flagType ν r = d}

/-- The products of divided powers span the weight spaces. -/
theorem mem_span_dividedMonomial {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C (Finsupp.equivFunOnFinite.symm d)) :
    x ∈ Submodule.span (RatFunc ℚ)
      (Set.range fun ν : FlagSequence d => dividedMonomial C ν.2.1) := by
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨⟨w.length, fun r => (w.get r, 1), ?_⟩, ?_⟩
  · classical
    refine (Fin.sum_univ_fun_getElem w fun i => (Pi.single i 1 : I → ℕ)).trans ?_
    rw [← Finsupp.coe_equivFunOnFinite_symm d, ← hw]
    clear hw
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.map_cons, List.sum_cons, ih, LusztigFree.weight_cons, Finsupp.coe_add,
        Finsupp.single_eq_pi_single]
  · refine (congrArg List.prod ?_).trans (mk_word_eq_prod C w).symm
    refine Eq.trans ?_ (congrArg _ (List.ofFn_get w))
    rw [List.map_ofFn]
    exact congrArg _ (funext fun r => dividedPower_one _ _)

end ComparisonTheorems.GeometricCanonicalBasis
