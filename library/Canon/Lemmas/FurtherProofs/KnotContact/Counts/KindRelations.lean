/-
Differentials and chain maps from the signed ends of spaces of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Relations

/-!
# Differentials and chain maps

When the buildings of two levels are the signed ends of the spaces of discs with one parameter, the
differential that counts the rigid discs squares to zero, and the count of a cobordism is a chain
map.  This holds for every kind of discs.

## Main results

* `KnotContact.DiscKind.Count.coeff_hanging`, `KnotContact.DiscKind.Count.coeff_covered`: the
  coefficients of the sums over the two sorts of buildings.
* `KnotContact.DiscKind.Count.wordDer_value_eq_zero`: the differential squares to zero.
* `KnotContact.DiscKind.Count.wordHom_value_eq`: chain maps.
-/

open scoped LaurentPolynomial OnePoint

noncomputable section

namespace KnotContact.DiscKind.Count

/-- A coefficient of a sum of powers over the elements with a property. -/
theorem coeff_sum {S : Type*} [Fintype S] (p : S → Prop) [DecidablePred p] (a f : S → ℤ)
    (m : ℤ) : (∑ t, if p t then a t • LaurentPolynomial.T (f t) else (0 : ℤ[T;T⁻¹])).coeff m =
      ∑ᶠ t : {t : S // p t ∧ f t = m}, a t := by
  classical
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (Finset.univ.filter fun t => p t ∧ f t = m) (by simp) a, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : p t
  · rw [if_pos h, AddMonoidAlgebra.coeff_smul_apply, LaurentPolynomial.T_apply]
    simp [h]
  · simp [h]

variable {X Y : Type} {𝒟 : DiscKind X Y}

/-- The coefficient of the sum over the buildings with one disc hanging. -/
theorem coeff_hanging {𝒟₀ : DiscKind Y Y} [DecidableEq (ChordWord Y)] (F : 𝒟.Count)
    (C₀ : 𝒟₀.Count) (deg : Y → ℕ) (a : X) (w : ChordWord Y) (m : ℤ) :
    (∑ D : F.toDiscCount.disc a, ∑ j, ∑ E : C₀.toDiscCount.disc (F.toDiscCount.chord D j),
      if F.toDiscCount.wordWith D j (C₀.toDiscCount.word E) = w then
        F.toDiscCount.letterSign deg D j * F.toDiscCount.coeff D * C₀.toDiscCount.coeff E
      else 0).coeff m = ∑ᶠ t : F.Hanging C₀ a w m, hangingSign deg t := by
  let S := Σ (i : F.toDiscCount.disc a) (j : Fin (F.toDiscCount.arity i)),
    C₀.toDiscCount.disc (F.toDiscCount.chord i j)
  refine Eq.trans ?_ (coeff_sum (S := S)
    (fun t => F.toDiscCount.wordWith t.1 t.2.1 (C₀.toDiscCount.word t.2.2) = w)
    (fun t =>
      (-1) ^ (∑ i with i < t.2.1, deg (𝒟.chord (F.disc t.1) i)) * F.sign t.1 * C₀.sign t.2.2)
    (fun t => F.fibre t.1 + C₀.fibre t.2.2) m)
  simp only [S, Fintype.sum_sigma]
  refine congrArg (AddMonoidAlgebra.coeff · m) (Finset.sum_congr rfl fun D _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun E _ => if_congr Iff.rfl ?_ rfl)
  rw [LaurentPolynomial.T_add, DiscCount.letterSign]
  simp only [toDiscCount, zsmul_eq_mul]
  push_cast
  ring

/-- The coefficient of the sum over the buildings with discs at all punctures. -/
theorem coeff_covered {X' : Type} {𝒟₁ : DiscKind X' X} [DecidableEq (ChordWord Y)]
    (C₁ : 𝒟₁.Count) (F : 𝒟.Count) (a : X') (w : ChordWord Y) (m : ℤ) :
    (∑ D : C₁.toDiscCount.disc a, ∑ E : ∀ j, F.toDiscCount.disc (C₁.toDiscCount.chord D j),
      if substWord (C₁.toDiscCount.arc D) (fun j => F.toDiscCount.word (E j)) = w then
        C₁.toDiscCount.coeff D * ∏ j, F.toDiscCount.coeff (E j)
      else 0).coeff m = ∑ᶠ t : C₁.Covered F a w m, coveredSign t := by
  let S := Σ i : C₁.toDiscCount.disc a, ∀ j, F.toDiscCount.disc (C₁.toDiscCount.chord i j)
  refine Eq.trans ?_ (coeff_sum (S := S)
    (fun t => substWord (C₁.toDiscCount.arc t.1) (fun j => F.toDiscCount.word (t.2 j)) = w)
    (fun t => C₁.sign t.1 * ∏ j, (F.sign (t.2 j) : ℤ))
    (fun t => C₁.fibre t.1 + ∑ j, F.fibre (t.2 j)) m)
  simp only [S, Fintype.sum_sigma]
  refine congrArg (AddMonoidAlgebra.coeff · m) (Finset.sum_congr rfl fun D _ =>
    Finset.sum_congr rfl fun E _ => if_congr Iff.rfl ?_ rfl)
  have hT : LaurentPolynomial.T (∑ j, F.fibre (E j)) =
      ∏ j, (LaurentPolynomial.T (F.fibre (E j)) : ℤ[T;T⁻¹]) := by
    have := map_prod (AddMonoidAlgebra.of ℤ ℤ) (fun j => Multiplicative.ofAdd (F.fibre (E j)))
      Finset.univ
    rwa [← ofAdd_sum] at this
  rw [LaurentPolynomial.T_add, hT]
  simp only [toDiscCount, zsmul_eq_mul, Finset.prod_mul_distrib]
  push_cast
  ring

/-- **The differential squares to zero** when the buildings with one disc hanging are the signed
ends of the spaces of discs with one parameter. -/
theorem wordDer_value_eq_zero {𝒟 : DiscKind X X} (C : 𝒟.Count) (deg : X → ℕ)
    (hends : ∀ a w m, Nonempty (C.Hanging C a w m) → ∃ ε : ℤˣ,
      HasSignedEnds (M := 𝒟.Moduli a w m) (fun t : C.Hanging C a w m => hangingNhd t)
        fun t => ε * hangingSign deg t) (a : X) :
    wordDer deg C.toDiscCount.value (C.toDiscCount.value a) = 0 := by
  classical
  refine C.toDiscCount.wordDer_value_eq_zero deg
    (fun a w => LaurentPolynomial.ext fun m => (coeff_hanging C C deg a w m).trans ?_) a
  rcases isEmpty_or_nonempty (C.Hanging C a w m) with h | h
  · exact finsum_of_isEmpty _
  · obtain ⟨ε, hε⟩ := hends a w m h
    have := C.fintype
    have : Finite (C.Hanging C a w m) := Subtype.finite
    have h1 := hε.finsum_eq_zero
    rw [← mul_finsum] at h1
    exact (mul_eq_zero.1 h1).resolve_left ε.ne_zero

/-- **The count of a cobordism is a chain map** when the two sorts of buildings are the signed ends
of the spaces of its discs with one parameter. -/
theorem wordHom_value_eq {𝒟₁ : DiscKind X X} {𝒟₀ : DiscKind Y Y} (C₁ : 𝒟₁.Count) (F : 𝒟.Count)
    (C₀ : 𝒟₀.Count) (back : HalfMap → HalfMap) (deg : Y → ℕ)
    (hends : ∀ a w m, Nonempty (F.Hanging C₀ a w m ⊕ C₁.Covered F a w m) → ∃ ε : ℤˣ,
      HasSignedEnds (M := 𝒟.Moduli a w m)
        (Sum.elim (fun t : F.Hanging C₀ a w m => hangingNhd t)
          fun t : C₁.Covered F a w m => coveredNhd back t)
        (Sum.elim (fun t => ε * hangingSign deg t) fun t => -(ε * coveredSign t))) (a : X) :
    wordHom F.toDiscCount.value (C₁.toDiscCount.value a) =
      wordDer deg C₀.toDiscCount.value (F.toDiscCount.value a) := by
  classical
  rw [← one_smul ℤ[T;T⁻¹] (wordDer deg _ _)]
  refine C₁.toDiscCount.wordHom_value_eq C₀.toDiscCount F.toDiscCount deg (fun _ => 1)
    (fun a w => LaurentPolynomial.ext fun m => ?_) a
  rw [one_mul]
  refine (coeff_covered C₁ F a w m).trans (Eq.trans ?_ (coeff_hanging F C₀ deg a w m).symm)
  rcases isEmpty_or_nonempty (F.Hanging C₀ a w m ⊕ C₁.Covered F a w m) with h | h
  · rw [isEmpty_sum] at h
    have := h.1
    have := h.2
    rw [finsum_of_isEmpty, finsum_of_isEmpty]
  · obtain ⟨ε, hε⟩ := hends a w m h
    have := F.fintype
    have := C₀.fintype
    have := C₁.fintype
    have h1 : Finite (F.Hanging C₀ a w m) := Subtype.finite
    have h2 : Finite (C₁.Covered F a w m) := Subtype.finite
    have := Fintype.ofFinite (F.Hanging C₀ a w m)
    have := Fintype.ofFinite (C₁.Covered F a w m)
    have h3 := hε.finsum_eq_zero
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at h3
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, ← Finset.mul_sum] at h3
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact mul_left_cancel₀ ε.ne_zero (neg_add_eq_zero.1 ((add_comm _ _).trans h3))

end KnotContact.DiscKind.Count

end
