/-
The Leibniz rule of the product, from the signed ends of spaces of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ProductRelations

/-!
# The Leibniz rule of the product

The discs of a symplectisation with two positive punctures give a product.  When the three sorts of
buildings are the signed ends of the spaces of such discs with one parameter, the differential of
the product of two chords is, up to signs, the sum of the products with the differential of one of
them.

## Main results

* `KnotContact.DiscKind.Count.wordDer_value_add_eq_zero`: the relation.
-/

open scoped LaurentPolynomial OnePoint

noncomputable section

namespace KnotContact.DiscKind.Count

variable {X : Type} {𝒟 : DiscKind X X} {𝒟₀ : DiscKind (X × X) X}

instance (C : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X) : Finite (LeftJoin C P a) := by
  have := C.fintype
  have := P.fintype
  refine Finite.of_injective (β := Σ (i : C.index a.1) (k : Fin (𝒟.arity (C.disc i))),
    P.index (𝒟.chord (C.disc i) k, a.2)) (fun t => ⟨t.top, t.letter, t.centre⟩) ?_
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

instance (C : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X) : Finite (RightJoin C P a) := by
  have := C.fintype
  have := P.fintype
  refine Finite.of_injective (β := Σ (i : C.index a.2) (k : Fin (𝒟.arity (C.disc i))),
    P.index (a.1, 𝒟.chord (C.disc i) k)) (fun t => ⟨t.top, t.letter, t.centre⟩) ?_
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

/-- The coefficient of the sum over the buildings with a disc on top at infinity. -/
theorem coeff_leftValue (C : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X) (w : ChordWord X) (m : ℤ) :
    ((leftValue C P a).coeff w).coeff m = ∑ᶠ t : LeftJoined C P a w m, t.1.sign := by
  classical
  have := Fintype.ofFinite (LeftJoin C P a)
  refine Eq.trans ?_
    (coeff_sum (fun t : LeftJoin C P a => t.word = w) LeftJoin.sign LeftJoin.fibre m)
  rw [leftValue, finsum_eq_sum_of_fintype, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_smul_of]

/-- The coefficient of the sum over the buildings with a disc on top at the second positive
puncture. -/
theorem coeff_rightValue (C : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X) (w : ChordWord X) (m : ℤ) :
    ((rightValue C P a).coeff w).coeff m = ∑ᶠ t : RightJoined C P a w m, t.1.sign := by
  classical
  have := Fintype.ofFinite (RightJoin C P a)
  refine Eq.trans ?_
    (coeff_sum (fun t : RightJoin C P a => t.word = w) RightJoin.sign RightJoin.fibre m)
  rw [rightValue, finsum_eq_sum_of_fintype, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_smul_of]

/-- **The Leibniz rule for the product**, when the three sorts of buildings are the signed ends of
the spaces of discs with two positive punctures. -/
theorem wordDer_value_add_eq_zero (C : 𝒟.Count) (P : 𝒟₀.Count) (second : 𝒟₀.Disc → ℝ) (deg : X → ℕ)
    (κ κ' : ℤˣ) (a : X × X)
    (hends : ∀ w m,
      Nonempty (P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) → ∃ ε : ℤˣ,
        HasSignedEnds (M := 𝒟₀.Moduli a w m)
          (Sum.elim (fun t : P.Hanging C a w m => hangingNhd t)
            (Sum.elim (fun t : LeftJoined C P a w m => leftNhd t)
              fun t : RightJoined C P a w m => rightNhd second t))
          (Sum.elim (fun t => ε * hangingSign deg t)
            (Sum.elim (fun t => ε * κ * t.1.sign) fun t => ε * κ' * t.1.sign))) :
    wordDer deg C.toDiscCount.value (P.toDiscCount.value a) + (κ : ℤ) • leftValue C P a +
      (κ' : ℤ) • rightValue C P a = 0 := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun w => LaurentPolynomial.ext fun m => ?_)
  have h1 : ((wordDer deg C.toDiscCount.value (P.toDiscCount.value a)).coeff w).coeff m =
      ∑ᶠ t : P.Hanging C a w m, hangingSign deg t := by
    rw [DiscCount.wordDer_value_eq_sum, ← coeff_hanging]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_smul_of]
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, h1,
    coeff_leftValue, coeff_rightValue]
  rcases isEmpty_or_nonempty (P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m)
    with h | h
  · rw [isEmpty_sum, isEmpty_sum] at h
    have := h.1
    have := h.2.1
    have := h.2.2
    simp [finsum_of_isEmpty]
  · obtain ⟨ε, hε⟩ := hends w m h
    have := C.fintype
    have := P.fintype
    have h3 : Finite (P.Hanging C a w m) := Subtype.finite
    have h4 : Finite (LeftJoined C P a w m) := Subtype.finite
    have h5 : Finite (RightJoined C P a w m) := Subtype.finite
    have := Fintype.ofFinite (P.Hanging C a w m)
    have := Fintype.ofFinite (LeftJoined C P a w m)
    have := Fintype.ofFinite (RightJoined C P a w m)
    have h6 := hε.finsum_eq_zero
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.mul_sum] at h6 ⊢
    refine mul_left_cancel₀ ε.ne_zero ?_
    simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero]
    linear_combination h6

end KnotContact.DiscKind.Count

end
