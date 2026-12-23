/-
The augmentation polynomials through the variety in three coordinates.
-/
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Torus
import Canon.Lemmas.KnotContact.SliceGauge

/-!
# Augmentation polynomials and the variety in `(λ, μ, Q)`

For a word closing to a knot let `S` be the points `(λ, μ, Q)` with `(λ, μ, Q, 1)` augmentable.
The polynomial in four variables and the one of the slice `U = 1` are determined by the part of
dimension two of the closure of `S`, pulled back by `(λ V, μ V, U V)`, respectively by
`(λ Q, μ Q, Q)`.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial KnotContact

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The points `(λ, μ, Q)` at which the DGA with `U = Q`, `V = 1` has an augmentation. -/
def sliceAtOne (n : ℕ) (w : List (Fin (n - 1) × Bool)) : Set (Fin 3 → ℂ) :=
  {q | ![q 0, q 1, q 2, 1] ∈ augmentationSet n w}

/-- Points of the augmentation set have non-zero coordinates. -/
theorem ne_zero_of_mem_augmentationSet {p : Fin 4 → ℂ} (h : p ∈ augmentationSet n w) (i : Fin 4) :
    p i ≠ 0 := by
  obtain ⟨-, lam, μ, U, V, rfl, -⟩ := h
  fin_cases i <;> simp

/-- The augmentation set is an inverse image of its slice `V = 1`. -/
theorem mem_augmentationSet_iff_sliceAtOne (hw : IsKnotWord n w) (p : Fin 4 → ℂ) :
    p ∈ augmentationSet n w ↔
      (∀ i, p i ≠ 0) ∧ ![p 0 * p 3, p 1 * p 3, p 2 * p 3] ∈ sliceAtOne n w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.1; omega⟩
  rw [mem_augmentationSet_iff_slice w hw.2 p]
  simp [sliceAtOne]

/-- The slice `U = 1` in the coordinates of the slice `V = 1`. -/
theorem mem_augmentationSet_one_iff (hw : IsKnotWord n w) (l m Q : ℂ) :
    ![l, m, 1, Q] ∈ augmentationSet n w ↔
      (l ≠ 0 ∧ m ≠ 0 ∧ Q ≠ 0) ∧ ![l * Q, m * Q, Q] ∈ sliceAtOne n w := by
  rw [mem_augmentationSet_iff_sliceAtOne hw]
  simp [Fin.forall_fin_succ]

/-- The four coordinates over the three: the map `(λ V, μ V, U V)` and its sections at each `V`. -/
theorem pullback_four (hw : IsKnotWord n w) :
    Pullback (![X 0 * X 3, X 1 * X 3, X 2 * X 3] : Fin 3 → MvPolynomial (Fin 4) ℂ) 1 3
      (sliceAtOne n w) (augmentationSet n w) where
  mapsTo p hp := by
    convert ((mem_augmentationSet_iff_sliceAtOne hw p).1 hp).2 using 1
    funext i
    fin_cases i <;> simp
  section_ x hx := by
    refine ⟨fun q => ![q 0 / x 3, q 1 / x 3, q 2 / x 3, x 3], ?_, by simp, fun q _ => ?_,
      fun q hq => ⟨?_, by simp⟩, fun i => ?_⟩
    · funext i
      fin_cases i <;> simp [hx]
    · funext i
      fin_cases i <;> simp [hx]
    · have h0 := ne_zero_of_mem_augmentationSet (n := n) (w := w) (p := ![q 0, q 1, q 2, 1]) hq
      refine (mem_augmentationSet_iff_sliceAtOne hw _).2 ⟨fun i => ?_, ?_⟩
      · have h00 := h0 0
        have h01 := h0 1
        have h02 := h0 2
        simp at h00 h01 h02
        fin_cases i <;> simp [hx, h00, h01, h02]
      · simp [sliceAtOne, hx]
        exact hq
    · fin_cases i
      · exact ⟨C (x 3)⁻¹ * X 0, 0, fun q _ => by simp [div_eq_mul_inv, mul_comm]⟩
      · exact ⟨C (x 3)⁻¹ * X 1, 0, fun q _ => by simp [div_eq_mul_inv, mul_comm]⟩
      · exact ⟨C (x 3)⁻¹ * X 2, 0, fun q _ => by simp [div_eq_mul_inv, mul_comm]⟩
      · exact ⟨C (x 3), 0, fun q _ => by simp⟩

/-- The slice `U = 1` over the slice `V = 1`: the map `(λ Q, μ Q, Q)` and its inverse. -/
theorem pullback_sliced (hw : IsKnotWord n w) :
    Pullback (![X 0 * X 2, X 1 * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) ℂ) (X 2) 2
      (sliceAtOne n w) {p | ![p 0, p 1, 1, p 2] ∈ augmentationSet n w} where
  mapsTo p hp := by
    convert ((mem_augmentationSet_one_iff hw _ _ _).1 hp).2 using 1
    funext i
    fin_cases i <;> simp
  section_ x hx := by
    refine ⟨fun q => ![q 0 / q 2, q 1 / q 2, q 2], ?_, by simpa using hx, fun q hq => ?_,
      fun q hq => ?_, fun i => ?_⟩
    · funext i
      fin_cases i <;> simp [hx]
    · rw [aeval_X] at hq
      funext i
      fin_cases i <;> simp [hq]
    · have h0 := ne_zero_of_mem_augmentationSet (n := n) (w := w) (p := ![q 0, q 1, q 2, 1]) hq
      have h00 := h0 0
      have h01 := h0 1
      have h02 := h0 2
      simp at h00 h01 h02
      refine ⟨(mem_augmentationSet_one_iff hw _ _ _).2 ⟨?_, ?_⟩, by simpa using h02⟩
      · simp [h00, h01, h02]
      · simp [sliceAtOne, h02]
        exact hq
    · fin_cases i
      · exact ⟨X 0, 1, fun q hq => by rw [aeval_X] at hq; simp [field]⟩
      · exact ⟨X 1, 1, fun q hq => by rw [aeval_X] at hq; simp [field]⟩
      · exact ⟨X 2, 0, fun q _ => by simp⟩

/-- In the torus the components of codimension one of the augmentation set are those of its slice
`V = 1`, pulled back. -/
theorem mem_purePart_augmentationSet_iff (hw : IsKnotWord n w) {p : Fin 4 → ℂ} (hp : p 3 ≠ 0) :
    p ∈ purePart ℂ 3 (augmentationSet n w) ↔
      ![p 0 * p 3, p 1 * p 3, p 2 * p 3] ∈ purePart ℂ 2 (sliceAtOne n w) := by
  rw [(pullback_four hw).mem_purePart_iff (d := 2) (d' := 3) (by simp) (by simp) hp]
  have e : (fun i => aeval p ((![X 0 * X 3, X 1 * X 3, X 2 * X 3] :
      Fin 3 → MvPolynomial (Fin 4) ℂ) i)) = ![p 0 * p 3, p 1 * p 3, p 2 * p 3] := by
    funext i
    fin_cases i <;> simp
  rw [e]

/-- In the torus the surfaces of the slice `U = 1` are those of the slice `V = 1`, in the
coordinates `(λ Q, μ Q, Q)`. -/
theorem mem_purePart_sliced_iff (hw : IsKnotWord n w) {p : Fin 3 → ℂ} (hp : p 2 ≠ 0) :
    p ∈ purePart ℂ 2 {p | ![p 0, p 1, 1, p 2] ∈ augmentationSet n w} ↔
      ![p 0 * p 2, p 1 * p 2, p 2] ∈ purePart ℂ 2 (sliceAtOne n w) := by
  rw [(pullback_sliced hw).mem_purePart_iff (d := 2) (d' := 2) (by simp) (by simp) hp]
  have e : (fun i => aeval p ((![X 0 * X 2, X 1 * X 2, X 2] :
      Fin 3 → MvPolynomial (Fin 3) ℂ) i)) = ![p 0 * p 2, p 1 * p 2, p 2] := by
    funext i
    fin_cases i <;> simp
  rw [e]

/-- Evaluating after extending the coefficients to `ℂ` is evaluating. -/
theorem aeval_map_intCast {σ : Type*} (A : MvPolynomial σ ℤ) (p : σ → ℂ) :
    aeval p (map (Int.castRingHom ℂ) A) = aeval p A := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

/-- A point is a zero of the polynomial that generates an ideal exactly when it lies in the zero
locus of the ideal. -/
theorem mem_zeroLocus_span_singleton_iff {σ : Type*} (A : MvPolynomial σ ℤ) (p : σ → ℂ) :
    p ∈ zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) ↔ aeval p A = 0 := by
  rw [← aeval_map_intCast]
  refine ⟨fun hp => hp _ (Ideal.mem_span_singleton_self _), fun hp g hg => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hg
  rw [map_mul]
  exact mul_eq_zero_of_left hp _

/-- The augmentation polynomial in four variables is the reduced polynomial whose zeros in the
torus are the surfaces of the closure of the slice `V = 1`, pulled back by `(λ V, μ V, U V)`. -/
theorem isAugmentationPolynomial_iff_sliceAtOne (A : MvPolynomial (Fin 4) ℤ) :
    IsAugmentationPolynomial n w A ↔
      IsKnotWord n w ∧ (∀ d : ℤ, C d ∣ A → IsUnit d) ∧
        Squarefree (map (Int.castRingHom ℂ) A) ∧ (∀ i, ¬ X i ∣ A) ∧
        ∀ p : Fin 4 → ℂ, (∀ i, p i ≠ 0) → (aeval p A = 0 ↔
          ![p 0 * p 3, p 1 * p 3, p 2 * p 3] ∈ purePart ℂ 2 (sliceAtOne n w)) := by
  constructor
  · rintro ⟨hw, hd, hs, hX, hz⟩
    refine ⟨hw, hd, hs, hX, fun p hp => ?_⟩
    rw [← mem_zeroLocus_span_singleton_iff, hz, mem_purePart_augmentationSet_iff hw (hp 3)]
  · rintro ⟨hw, hd, hs, hX, hz⟩
    refine ⟨hw, hd, hs, hX, zeroLocus_eq_purePart_of_forall_ne_zero (by simp)
      (fun i => not_X_dvd_map_of_not_X_dvd (hX i)) (fun x hx => ne_zero_of_mem_augmentationSet hx)
      fun p hp => ?_⟩
    rw [mem_purePart_augmentationSet_iff hw (hp 3), ← hz p hp, aeval_map_intCast]

/-- The sliced augmentation polynomial is the reduced polynomial whose zeros in the torus are the
surfaces of the closure of the slice `V = 1`, in the coordinates `(λ Q, μ Q, Q)`. -/
theorem isSlicedAugmentationPolynomial_iff_sliceAtOne (A : MvPolynomial (Fin 3) ℤ) :
    IsSlicedAugmentationPolynomial n w A ↔
      IsKnotWord n w ∧ (∀ d : ℤ, C d ∣ A → IsUnit d) ∧
        Squarefree (map (Int.castRingHom ℂ) A) ∧ (∀ i, ¬ X i ∣ A) ∧
        ∀ p : Fin 3 → ℂ, (∀ i, p i ≠ 0) → (aeval p A = 0 ↔
          ![p 0 * p 2, p 1 * p 2, p 2] ∈ purePart ℂ 2 (sliceAtOne n w)) := by
  constructor
  · rintro ⟨hw, hd, hs, hX, hz⟩
    refine ⟨hw, hd, hs, hX, fun p hp => ?_⟩
    rw [← mem_zeroLocus_span_singleton_iff, hz, mem_purePart_sliced_iff hw (hp 2)]
  · rintro ⟨hw, hd, hs, hX, hz⟩
    refine ⟨hw, hd, hs, hX, zeroLocus_eq_purePart_of_forall_ne_zero (by simp)
      (fun i => not_X_dvd_map_of_not_X_dvd (hX i)) (fun x hx i => ?_) fun p hp => ?_⟩
    · have h := ((mem_augmentationSet_one_iff hw _ _ _).1 hx).1
      fin_cases i
      exacts [h.1, h.2.1, h.2.2]
    rw [mem_purePart_sliced_iff hw (hp 2), ← hz p hp, aeval_map_intCast]

end FurtherTheory
