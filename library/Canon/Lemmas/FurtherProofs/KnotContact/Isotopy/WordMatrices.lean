/-
The words of discs as matrices.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LowestParts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleMatrix

/-!
# Words as matrices

Matrices for the chords, with their ends and degrees, give matrices for the words of discs: products
along the boundary.

## Main results

* `KnotContact.TripleMatrix.evalWords_value_mem`: the ends and the degree of the value of a count.
* `KnotContact.TripleMatrix.evalWords_wordDer_value`: a derivation that is zero on the letters.
* `KnotContact.TripleMatrix.evalWords_wordHom_value`: a substitution that keeps the letters.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

theorem of_alternatingWord_zero {R A : Type} [CommRing R] (β : Fin 1 → Multiplicative (ℤ × ℤ))
    (b : Fin 0 → A) : MonoidAlgebra.of R _ (alternatingWord β b) =
      MonoidAlgebra.of R _ (Monoid.Coprod.inl (β 0)) := by
  simp [alternatingWord]

theorem of_alternatingWord_succ {R A : Type} [CommRing R] {m : ℕ}
    (β : Fin (m + 2) → Multiplicative (ℤ × ℤ)) (b : Fin (m + 1) → A) :
    MonoidAlgebra.of R _ (alternatingWord β b) = MonoidAlgebra.of R _ (Monoid.Coprod.inl (β 0)) *
      (MonoidAlgebra.of R _ (chordLetter (b 0)) * MonoidAlgebra.of R _
        (alternatingWord (fun i => β i.succ) fun i => b i.succ)) := by
  rw [← map_mul, ← map_mul, alternatingWord, List.ofFn_succ, List.prod_cons, alternatingWord,
    chordLetter, mul_assoc]

variable {K : SpaceKnot} {p : Space} {s t : Prop} {k : ℕ}

theorem IsComposable.eq {β : Fin 1 → Multiplicative (ℤ × ℤ)} {b : Fin 0 → LinkChord K p}
    (h : IsComposable s t β b) : s = t :=
  congrFun h.1 0

theorem IsComposable.eq_finish {β : Fin (k + 2) → Multiplicative (ℤ × ℤ)}
    {b : Fin (k + 1) → LinkChord K p} (h : IsComposable s t β b) :
    s = ((b 0).finish ∈ unitConormal K) :=
  congrFun h.1 0

theorem IsComposable.tail {β : Fin (k + 2) → Multiplicative (ℤ × ℤ)}
    {b : Fin (k + 1) → LinkChord K p} (h : IsComposable s t β b) :
    IsComposable ((b 0).start ∈ unitConormal K) t (fun i => β i.succ) fun i => b i.succ := by
  have e (j : Fin (k + 1)) : (Fin.cons ((b 0).start ∈ unitConormal K)
      (fun i : Fin k => (b i.succ).start ∈ unitConormal K) : Fin (k + 1) → Prop) j =
      ((b j).start ∈ unitConormal K) := by
    cases j using Fin.cases <;> rfl
  refine ⟨funext fun j => (e j).trans ((congrFun h.1 j.succ).trans ?_), fun j =>
    (h.2 j.succ).imp_left fun h => (e j).symm ▸ h⟩
  cases j using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  | cast j => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

namespace TripleMatrix

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  (g : Multiplicative (ℤ × ℤ) →* R)

variable (θ : LinkChord K p → TripleMatrix R M N)

/-- The matrix of a word begins, ends and has a degree as the word. -/
theorem evalWords_mem {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin k → LinkChord K p} (h : IsComposable s t β b)
    (hθ : ∀ i, θ (b i) ∈ piece ((b i).finish ∈ unitConormal K) ((b i).start ∈ unitConormal K)
      (b i).degree) :
    evalWords (classes g) θ (MonoidAlgebra.of _ _ (alternatingWord β b)) * unitAt t ∈
      piece s t (∑ i, (b i).degree) := by
  induction k generalizing s with
  | zero =>
    rw [of_alternatingWord_zero, evalWords_inl, h.eq]
    exact classes_mul_unitAt_mem g _
  | succ k ih =>
    rw [of_alternatingWord_succ, map_mul, map_mul, evalWords_inl, evalWords_chordLetter, mul_assoc,
      mul_assoc, Fin.sum_univ_succ, h.eq_finish]
    exact classes_mul_mem g _ (mul_mem_piece (hθ 0) (ih h.tail fun i => hθ i.succ))

/-- **The Leibniz rule for the matrix of a word**: a derivation whose values on the letters of the
word have the matrix zero has such a value on the word. -/
theorem evalWords_wordDer_eq_zero {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    {b : Fin k → LinkChord K p} (h : IsComposable s t β b)
    (hθ : ∀ i, θ (b i) ∈ piece ((b i).finish ∈ unitConormal K) ((b i).start ∈ unitConormal K)
      (b i).degree) (deg : LinkChord K p → ℕ)
    {d : LinkChord K p → WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)}
    (hd : ∀ i, evalWords (classes g) θ (d (b i)) * unitAt ((b i).start ∈ unitConormal K) = 0) :
    evalWords (classes g) θ (wordDer deg d (MonoidAlgebra.of _ _ (alternatingWord β b))) *
      unitAt t = 0 := by
  induction k generalizing s with
  | zero => rw [of_alternatingWord_zero, wordDer_inl, map_zero, zero_mul]
  | succ k ih =>
    have h1 := unitAt_mul (evalWords_mem g θ h.tail fun i => hθ i.succ)
    rw [of_alternatingWord_succ, wordDer_mul, wordDer_inl, zero_mul, add_zero, wordDer_mul,
      wordDer_chordLetter, map_mul, map_add, map_mul, map_mul, mul_assoc, add_mul, mul_assoc,
      ih h.tail (fun i => hθ i.succ) fun i => hd i.succ, mul_zero, zero_add, mul_assoc, ← h1,
      ← mul_assoc (evalWords _ _ (d _)), hd, zero_mul, mul_zero]

/-- **Substitution in the matrix of a word**: the letters may be replaced by elements with the same
matrices. -/
theorem evalWords_wordHom {K' : SpaceKnot} {p' : Space} {φ : LinkChord K' p' → TripleMatrix R M N}
    {f : LinkChord K' p' → WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)}
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {b : Fin k → LinkChord K' p'}
    (h : IsComposable s t β b)
    (hφ : ∀ i, φ (b i) ∈ piece ((b i).finish ∈ unitConormal K') ((b i).start ∈ unitConormal K')
      (b i).degree)
    (hf : ∀ i, evalWords (classes g) θ (f (b i)) * unitAt ((b i).start ∈ unitConormal K') =
      φ (b i)) :
    evalWords (classes g) θ (wordHom f (MonoidAlgebra.of _ _ (alternatingWord β b))) * unitAt t =
      evalWords (classes g) φ (MonoidAlgebra.of _ _ (alternatingWord β b)) * unitAt t := by
  induction k generalizing s with
  | zero => rw [of_alternatingWord_zero, wordHom_inl, evalWords_inl, evalWords_inl]
  | succ k ih =>
    have h1 := unitAt_mul (evalWords_mem g φ h.tail fun i => hφ i.succ)
    rw [of_alternatingWord_succ, map_mul, map_mul, map_mul, map_mul, wordHom_inl,
      wordHom_chordLetter, evalWords_inl, mul_assoc, mul_assoc,
      ih h.tail (fun i => hφ i.succ) fun i => hf i.succ, map_mul, map_mul, evalWords_inl,
      evalWords_chordLetter, mul_assoc, mul_assoc, ← hf, mul_assoc (evalWords _ _ _), h1]

/-- The matrix of a word depends on those of its letters. -/
theorem evalWords_congr {θ' : LinkChord K p → TripleMatrix R M N}
    (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) {b : Fin k → LinkChord K p}
    (h : ∀ i, θ' (b i) = θ (b i)) :
    evalWords (classes g) θ' (MonoidAlgebra.of _ _ (alternatingWord β b)) =
      evalWords (classes g) θ (MonoidAlgebra.of _ _ (alternatingWord β b)) := by
  induction k with
  | zero => rw [of_alternatingWord_zero, evalWords_inl, evalWords_inl]
  | succ k ih =>
    rw [of_alternatingWord_succ, map_mul, map_mul, map_mul, map_mul, evalWords_inl, evalWords_inl,
      evalWords_chordLetter, evalWords_chordLetter, h, ih _ fun i => h i.succ]

/-- The matrix of a word lies in a subring with those of the classes and of its letters. -/
theorem evalWords_mem_subring {S : Subring (TripleMatrix R M N)} (hg : ∀ γ, classes g γ ∈ S)
    (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) {b : Fin k → LinkChord K p} (h : ∀ i, θ (b i) ∈ S) :
    evalWords (classes g) θ (MonoidAlgebra.of _ _ (alternatingWord β b)) ∈ S := by
  induction k with
  | zero => exact of_alternatingWord_zero (R := ℤ[T;T⁻¹]) β b ▸ evalWords_inl (classes g) θ _ ▸ hg _
  | succ k ih =>
    rw [of_alternatingWord_succ, map_mul, map_mul, evalWords_inl, evalWords_chordLetter]
    exact mul_mem (hg _) (mul_mem (h 0) (ih _ fun i => h i.succ))

variable {X : Type} {𝒟 : DiscKind X (LinkChord K p)} (C : 𝒟.Count)

/-- The matrix of a linear image of the value of a count. -/
theorem evalWords_value {K' : SpaceKnot} {p' : Space} {θ : LinkChord K' p' → TripleMatrix R M N}
    (ψ : WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) →ₗ[ℤ[T;T⁻¹]]
      WordAlgebra ℤ[T;T⁻¹] (LinkChord K' p')) (a : X) :
    evalWords (classes g) θ (ψ (C.toDiscCount.value a)) = ∑ i ∈ @Finset.univ _ (C.fintype a),
      (C.sign i : ℤ) • evalWords (classes g) θ (ψ (MonoidAlgebra.of _ _ (alternatingWord (C.arc i)
        (𝒟.chord (C.disc i))))) := by
  rw [DiscCount.value, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, evalWords_smul]
  congr 1
  simp [DiscKind.Count.toDiscCount]

variable {θ C} {a : X} {s t : X → Prop} {deg : X → ℕ} {n : ℕ} (hC : C.HasPathWords s t deg n)
  (hθ : ∀ x, θ x ∈ piece (x.finish ∈ unitConormal K) (x.start ∈ unitConormal K) x.degree)

include hC hθ

/-- The matrix of the value of a count begins, ends and has a degree as its words. -/
theorem evalWords_value_mem {m : ℕ} (hm : m + n = deg a) :
    evalWords (classes g) θ (C.toDiscCount.value a) * unitAt (t a) ∈ piece (s a) (t a) m := by
  have h := evalWords_value (θ := θ) g C .id a
  simp only [LinearMap.id_apply] at h
  rw [h, Finset.sum_mul]
  refine sum_mem fun i _ => ?_
  rw [smul_mul_assoc]
  obtain ⟨h1, h2, -⟩ := hC a i
  obtain rfl : ∑ j, (𝒟.chord (C.disc i) j).degree = m := by omega
  exact zsmul_mem (evalWords_mem g θ h1 fun j => hθ _) _

/-- A derivation that is zero on the letters is zero on the value of a count. -/
theorem evalWords_wordDer_value (deg' : LinkChord K p → ℕ)
    {d : LinkChord K p → WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)}
    (hd : ∀ (i : C.index a) j, evalWords (classes g) θ (d (𝒟.chord (C.disc i) j)) *
      unitAt ((𝒟.chord (C.disc i) j).start ∈ unitConormal K) = 0) :
    evalWords (classes g) θ (wordDer deg' d (C.toDiscCount.value a)) * unitAt (t a) = 0 := by
  rw [evalWords_value, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, evalWords_wordDer_eq_zero g θ (hC a i).1 (fun j => hθ _) _ (hd i), smul_zero]

/-- A substitution that keeps the matrices of the letters keeps that of the value of a count. -/
theorem evalWords_wordHom_value {K' : SpaceKnot} {p' : Space}
    {θ' : LinkChord K' p' → TripleMatrix R M N}
    {f : LinkChord K p → WordAlgebra ℤ[T;T⁻¹] (LinkChord K' p')}
    (hf : ∀ (i : C.index a) j, evalWords (classes g) θ' (f (𝒟.chord (C.disc i) j)) *
      unitAt ((𝒟.chord (C.disc i) j).start ∈ unitConormal K) = θ (𝒟.chord (C.disc i) j)) :
    evalWords (classes g) θ' (wordHom f (C.toDiscCount.value a)) * unitAt (t a) =
      evalWords (classes g) θ (C.toDiscCount.value a) * unitAt (t a) := by
  have h6 := evalWords_value (θ := θ) g C .id a
  have h7 := evalWords_value (θ := θ') g C (wordHom f).toLinearMap a
  simp only [LinearMap.id_apply, AlgHom.toLinearMap_apply] at h6 h7
  rw [h6, h7, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, evalWords_wordHom g θ' (hC a i).1 (fun j => hθ _) (hf i), smul_mul_assoc]

end TripleMatrix

end KnotContact

end
