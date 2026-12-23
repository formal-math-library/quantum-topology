/-
Inertia of a symmetric matrix with a unit on the diagonal.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.LinkingInertia

/-!
# Inertia under a blow-down

A symmetric integer matrix `E` with an entry `ε = ±1` on the diagonal at `k` is congruent to the
sum of `(ε)` and of the matrix `E' = (E i j - ε E i k E k j)` on the other indices, the matrix
that surgery on the component `k` leaves.

## Main results

* `Lescop.det_of_blowDown`, `Lescop.signature_of_blowDown`,
  `Lescop.neg_one_pow_negInertia_of_blowDown`.
-/

noncomputable section

open Matrix

namespace FurtherProofs.RationalSurgery.Lescop

open FurtherProofs.RationalSurgery

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {E : Matrix ι ι ℤ} {E' : Matrix κ κ ℤ} {k : ι} {ε : ℤ} {f : κ ↪ ι}

omit [Fintype ι] in
/-- The congruence that splits off the component `k`. -/
theorem exists_submatrix_eq_congr (hE : E.IsSymm) (hf : Set.range f = {k}ᶜ)
    (hε : ε = 1 ∨ ε = -1) (hk : E k k = ε)
    (h : ∀ a b, E' a b = E (f a) (f b) - ε * E (f a) k * E k (f b)) :
    ∃ (e : κ ⊕ Unit ≃ ι) (P : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ), P.det = 1 ∧
      (E.map (Int.cast : ℤ → ℝ)).submatrix e e = Pᵀ *
        fromBlocks (E'.map (Int.cast : ℤ → ℝ)) 0 0 (diagonal fun _ : Unit => (ε : ℝ)) * P := by
  have hne : ∀ a, f a ≠ k := fun a => hf.le ⟨a, rfl⟩
  let e : κ ⊕ Unit ≃ ι := Equiv.ofBijective (Sum.elim f fun _ => k) ⟨by
      rintro (a | _) (b | _) h
      · exact congrArg Sum.inl (f.injective h)
      · exact absurd h (hne a)
      · exact absurd h.symm (hne b)
      · rfl, fun x => by
      by_cases hx : x = k
      · exact ⟨Sum.inr (), hx.symm⟩
      · obtain ⟨a, ha⟩ := hf.ge hx
        exact ⟨Sum.inl a, ha⟩⟩
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let R : Matrix Unit κ ℝ := of fun _ b => (ε : ℝ) * (E k (f b) : ℝ)
  refine ⟨e, fromBlocks 1 0 R 1, by rw [det_fromBlocks_zero₁₂]; simp, ?_⟩
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  rcases hε with rfl | rfl <;> ext (a | _) (b | _) <;>
    simp [e, R, h, hk, mul_apply, diagonal, hE.apply, Equiv.ofBijective]

variable (hE : E.IsSymm) (hE' : E'.IsSymm) (hf : Set.range f = {k}ᶜ) (hε : ε = 1 ∨ ε = -1)
  (hk : E k k = ε) (h : ∀ a b, E' a b = E (f a) (f b) - ε * E (f a) k * E k (f b))

include hE hE' hf hε hk h

/-- The numbers of positive and negative eigenvalues. -/
theorem posInertia_negInertia_of_blowDown :
    (E.map (Int.cast : ℤ → ℝ)).posInertia =
        (E'.map (Int.cast : ℤ → ℝ)).posInertia + (if ε = 1 then 1 else 0) ∧
      (E.map (Int.cast : ℤ → ℝ)).negInertia =
        (E'.map (Int.cast : ℤ → ℝ)).negInertia + (if ε = -1 then 1 else 0) := by
  obtain ⟨e, P, hP, hEP⟩ := exists_submatrix_eq_congr hE hf hε hk h
  have hB : (fromBlocks (E'.map (Int.cast : ℤ → ℝ)) 0 0
      (diagonal fun _ : Unit => (ε : ℝ))).IsHermitian :=
    IsHermitian.fromBlocks hE'.isHermitian_map_intCast (by simp) (isHermitian_diagonal _)
  rw [← posInertia_submatrix_equiv e, ← negInertia_submatrix_equiv e (E.map _), hEP,
    hB.posInertia_congr P (hP ▸ isUnit_one), hB.negInertia_congr P (hP ▸ isUnit_one),
      posInertia_fromBlocks_zero,
    negInertia_fromBlocks_zero, posInertia_diagonal, negInertia_diagonal]
  rcases hε with rfl | rfl <;> simp [Fintype.card_subtype]

/-- The signature. -/
theorem signature_of_blowDown :
    (E.map (Int.cast : ℤ → ℝ)).signature = (E'.map (Int.cast : ℤ → ℝ)).signature + ε := by
  obtain ⟨hp, hn⟩ := posInertia_negInertia_of_blowDown hE hE' hf hε hk h
  rw [Matrix.signature, Matrix.signature, hp, hn]
  rcases hε with rfl | rfl <;> simp <;> ring

/-- The parity of the number of negative eigenvalues. -/
theorem neg_one_pow_negInertia_of_blowDown :
    (-1 : ℚ) ^ (E.map (Int.cast : ℤ → ℝ)).negInertia =
      ε * (-1) ^ (E'.map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [(posInertia_negInertia_of_blowDown hE hE' hf hε hk h).2, pow_add]
  rcases hε with rfl | rfl <;> simp

omit hE' in
/-- The determinant. -/
theorem det_of_blowDown : E.det = ε * E'.det := by
  obtain ⟨e, P, hP, hEP⟩ := exists_submatrix_eq_congr hE hf hε hk h
  have := congrArg Matrix.det hEP
  rw [det_submatrix_equiv_self, det_mul, det_mul, det_transpose, hP, det_fromBlocks_zero₁₂,
    det_diagonal] at this
  refine Int.cast_injective (α := ℝ) ?_
  simpa [Int.cast_det, mul_comm] using this

end FurtherProofs.RationalSurgery.Lescop
