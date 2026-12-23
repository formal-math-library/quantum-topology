/-
The map of a cobordism and the products, from the signed ends of spaces of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.KindRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Products

/-!
# Maps of cobordisms and products

The discs with two positive punctures give products.  When the three sorts of buildings are the
signed ends of the spaces of discs of a cobordism with two positive punctures, the map of the
cobordism carries the products of the upper data to those of the lower data, up to a homotopy.

## Main results

* `KnotContact.DiscKind.Count.wordHom_value_eq_add_joinedValue`: the relation.
-/

open scoped LaurentPolynomial OnePoint

noncomputable section

namespace KnotContact.DiscKind.Count

variable {X Y : Type} {𝒟 : DiscKind X Y} {𝒟₀ : DiscKind (Y × Y) Y}

instance (F : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X) : Finite (Join F P a) := by
  have := F.fintype
  have := P.fintype
  refine Finite.of_injective (β := Σ (i : F.index a.1) (j : F.index a.2)
    (k : Fin (𝒟.arity (F.disc i))) (l : Fin (𝒟.arity (F.disc j))),
      P.index (𝒟.chord (F.disc i) k, 𝒟.chord (F.disc j) l))
    (fun t => ⟨t.left, t.right, t.leftEnd, t.rightEnd, t.centre⟩) ?_
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

/-- A coefficient of a multiple of a word. -/
theorem coeff_smul_of {R : Type} [CommRing R] [DecidableEq (ChordWord Y)] (r : R)
    (v w : ChordWord Y) : (r • MonoidAlgebra.of R _ v).coeff w = if v = w then r else 0 := by
  simp [Finsupp.single_apply]

/-- The coefficient of the sum over the buildings with three discs. -/
theorem coeff_joinedValue (F : 𝒟.Count) (P : 𝒟₀.Count) (a : X × X) (w : ChordWord Y) (m : ℤ) :
    ((joinedValue F P a).coeff w).coeff m = ∑ᶠ t : Joined F P a w m, t.1.sign := by
  classical
  have := Fintype.ofFinite (Join F P a)
  refine Eq.trans ?_ (coeff_sum (fun t : Join F P a => t.word = w) Join.sign Join.fibre m)
  rw [joinedValue, finsum_eq_sum_of_fintype, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_smul_of]

/-- **The map of a cobordism and the products**, when the three sorts of buildings are the signed
ends of the spaces of discs with two positive punctures. -/
theorem wordHom_value_eq_add_joinedValue {𝒟₁ : DiscKind (X × X) X} {𝒟' : DiscKind (X × X) Y}
    {ℰ : DiscKind Y Y} (P₁ : 𝒟₁.Count) (F : 𝒟.Count) (P₀ : 𝒟₀.Count) (G : 𝒟'.Count) (C₀ : ℰ.Count)
    (back : HalfMap → HalfMap) (second : 𝒟₀.Disc → ℝ) (deg : Y → ℕ) (κ : ℤˣ) (a : X × X)
    (hends : ∀ w m,
      Nonempty (G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m) → ∃ ε : ℤˣ,
        HasSignedEnds (M := 𝒟'.Moduli a w m)
          (Sum.elim (fun t : G.Hanging C₀ a w m => hangingNhd t)
            (Sum.elim (fun t : P₁.Covered F a w m => coveredNhd back t)
              fun t : Joined F P₀ a w m => joinedNhd second t))
          (Sum.elim (fun t => ε * hangingSign deg t)
            (Sum.elim (fun t => -(ε * coveredSign t)) fun t => ε * κ * t.1.sign))) :
    wordHom F.toDiscCount.value (P₁.toDiscCount.value a) =
      wordDer deg C₀.toDiscCount.value (G.toDiscCount.value a) + (κ : ℤ) • joinedValue F P₀ a := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun w => LaurentPolynomial.ext fun m => ?_)
  have h1 : ((wordHom F.toDiscCount.value (P₁.toDiscCount.value a)).coeff w).coeff m =
      ∑ᶠ t : P₁.Covered F a w m, coveredSign t := by
    rw [DiscCount.wordHom_value_eq_sum, ← coeff_covered]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_smul_of]
  have h2 : ((wordDer deg C₀.toDiscCount.value (G.toDiscCount.value a)).coeff w).coeff m =
      ∑ᶠ t : G.Hanging C₀ a w m, hangingSign deg t := by
    rw [DiscCount.wordDer_value_eq_sum, ← coeff_hanging]
    simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_smul_of]
  rw [h1, MonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    h2, MonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_joinedValue]
  rcases isEmpty_or_nonempty (G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m)
    with h | h
  · rw [isEmpty_sum, isEmpty_sum] at h
    have := h.1
    have := h.2.1
    have := h.2.2
    simp only [finsum_of_isEmpty, mul_zero, add_zero]
  · obtain ⟨ε, hε⟩ := hends w m h
    have := F.fintype
    have := G.fintype
    have := C₀.fintype
    have := P₁.fintype
    have h3 : Finite (G.Hanging C₀ a w m) := Subtype.finite
    have h4 : Finite (P₁.Covered F a w m) := Subtype.finite
    have h5 : Finite (Joined F P₀ a w m) := Subtype.finite
    have := Fintype.ofFinite (G.Hanging C₀ a w m)
    have := Fintype.ofFinite (P₁.Covered F a w m)
    have := Fintype.ofFinite (Joined F P₀ a w m)
    have h6 := hε.finsum_eq_zero
    simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_neg_distrib, ← Finset.mul_sum] at h6 ⊢
    refine mul_left_cancel₀ ε.ne_zero ?_
    linear_combination -h6

end KnotContact.DiscKind.Count

end
