/-
The torsion of a local system from any bases adapted to its cochains.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.Value

/-!
# The torsion from adapted bases

The torsion of a local system is the alternating product of the determinants of bases of the spaces
of cochains that consist of coboundaries, of cocycles in given classes and of further cochains.

## Main results

* `Gauge.IsReidemeisterTorsion.value_eq_prod_abs_det_of_det_ne_zero`
* `Gauge.IsReidemeisterTorsion.exists_adapted_det_ne_zero`
-/

open Matrix

namespace Gauge.IsReidemeisterTorsion

variable {N r : ℕ} {k : ℕ → ℕ} {F : Finset (Finset (Fin N))}
  {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
  {Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ}

/-- **The torsion from any adapted bases.**  Let the `z q` be cocycles in the classes of the
harmonic cocycles `Z q`, and let the columns of `D b_q`, `z_q` and `b_{q+1}` be a basis of the
cochains of degree `q`.  The torsion is the product of the absolute values of their determinants to
the power `(-1) ^ (q + 1)`. -/
theorem value_eq_prod_abs_det_of_det_ne_zero
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hZ : ∀ q p, coboundary F g p q * Z q = 0 ∧ (coboundary F g q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0)
    {β : ℕ → ℕ} {b : ∀ q, Matrix (Face F (q - 1) × Fin r) (Fin (β q)) ℝ}
    {z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ}
    (hz : ∀ q, ∃ u : Matrix (Face F (q - 1) × Fin r) (Fin (k q)) ℝ,
      z q = Z q + coboundary F g q (q - 1) * u)
    (e : ∀ q, Face F q × Fin r ≃ (Fin (β q) ⊕ Fin (k q)) ⊕ Fin (β (q + 1)))
    (hD : ∀ q, ((fromCols (fromCols (coboundary F g q (q - 1) * b q) (z q))
      (b (q + 1))).submatrix id (e q)).det ≠ 0) :
    value F g Z = ∏ q ∈ Finset.range N,
      |((fromCols (fromCols (coboundary F g q (q - 1) * b q) (z q)) (b (q + 1))).submatrix id
        (e q)).det| ^ ((-1 : ℤ) ^ (q + 1)) := by
  have hdz : ∀ q, coboundary F g (q + 1) q * z q = 0 := fun q => by
    obtain ⟨u, hu⟩ := hz q
    rw [hu, Matrix.mul_add, (hZ q _).1, zero_add, ← Matrix.mul_assoc,
      coboundary_mul_coboundary_pred hd, Matrix.zero_mul]
  set W := fun q => fromCols (fromCols (coboundary F g q (q - 1) * b q) (z q)) (b (q + 1))
  have hV : ∀ q, ∃ V : Matrix ((Fin (β q) ⊕ Fin (k q)) ⊕ Fin (β (q + 1))) (Face F q × Fin r) ℝ,
      W q * V = 1 ∧ V * W q = 1 := fun q => by
    set N := (W q).submatrix id (e q) with hN
    have h1 : IsUnit N.det := (hD q).isUnit
    have h2 : W q = N.submatrix id (e q).symm := by simp [hN]
    refine ⟨N⁻¹.submatrix (e q).symm id, ?_, ?_⟩
    · rw [h2, submatrix_mul_equiv, mul_nonsing_inv _ h1, submatrix_id_id]
    · rw [h2, ← submatrix_mul _ _ _ _ _ Function.bijective_id, nonsing_inv_mul _ h1,
        submatrix_one_equiv]
  choose V hV1 hV2 using hV
  refine value_eq_prod_abs_det hd hZ hdet (fun q x y hxy => ?_) (fun q => ?_) hz e
  · have h1 : ∀ x, V q *ᵥ ((coboundary F g q (q - 1) * b q) *ᵥ x) = Sum.elim (Sum.elim x 0) 0 :=
      fun x => by
        have h2 : W q *ᵥ Sum.elim (Sum.elim x 0) 0 = (coboundary F g q (q - 1) * b q) *ᵥ x := by
          simp [W]
        rw [← h2, mulVec_mulVec, hV2, one_mulVec]
    have h3 := (h1 x).symm.trans ((congrArg (V q *ᵥ ·) hxy).trans (h1 y))
    exact funext fun j => congrFun h3 (Sum.inl (Sum.inl j))
  · cases q with
    | zero => exact ⟨0, by rw [Matrix.mul_zero]; exact coboundary_zero_zero.symm⟩
    | succ q =>
      have h1 : coboundary F g (q + 1) q * W q =
          fromCols (fromCols 0 0) (coboundary F g (q + 1) (q + 1 - 1) * b (q + 1)) := by
        simp only [W, mul_fromCols, hdz, ← Matrix.mul_assoc, coboundary_mul_coboundary_pred hd,
          Matrix.zero_mul]
        rfl
      refine ⟨(V q).toRows₂, ?_⟩
      have h2 := congrArg (· * V q) h1
      rw [Matrix.mul_assoc, hV1, Matrix.mul_one] at h2
      refine Eq.trans ?_ h2.symm
      conv_rhs => rw [← fromRows_toRows (V q)]
      rw [fromCols_mul_fromRows, fromCols_zero, Matrix.zero_mul, zero_add]

/-- **Adapted bases exist.**  There are cochains `b` such that the columns of `D b_q`, `z_q` and
`b_{q+1}` are a basis of the cochains of degree `q`, whatever cocycles `z q` represent the classes of
the harmonic cocycles `Z q`. -/
theorem exists_adapted_det_ne_zero
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hZ : ∀ q p, coboundary F g p q * Z q = 0 ∧ (coboundary F g q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) :
    ∃ (β : ℕ → ℕ) (b : ∀ q, Matrix (Face F (q - 1) × Fin r) (Fin (β q)) ℝ)
      (e : ∀ q, Face F q × Fin r ≃ (Fin (β q) ⊕ Fin (k q)) ⊕ Fin (β (q + 1))), β 0 = 0 ∧
      ∀ z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ,
        (∀ q, ∃ u : Matrix (Face F (q - 1) × Fin r) (Fin (k q)) ℝ,
          z q = Z q + coboundary F g q (q - 1) * u) →
        ∀ q, ((fromCols (fromCols (coboundary F g q (q - 1) * b q) (z q))
          (b (q + 1))).submatrix id (e q)).det ≠ 0 := by
  choose β b hb1 hb2 hb3 using fun q => Torsion.exists_orthonormal_columns (coboundary F g q (q - 1))
  have hdd := coboundary_mul_coboundary_pred hd
  have key := fun q => Torsion.exists_inverse_and_det_laplacian (hdd q) (hZ q _).1 (hZ q _).2
    (hdet q).1 (hdet q).2 (hb1 q) (hb2 q) (hb3 q) (hb1 (q + 1)) (hb2 (q + 1)) (hb3 (q + 1))
  choose X hX hX' using fun q => (key q).2.2.1
  refine ⟨β, b, fun q => indexEquivOfInv (hX' q) (hX q), ?_, fun z hz q => ?_⟩
  · have h1 : (b 0)ᵀ * b 0 = 0 := by
      apply Matrix.mulVec_injective
      funext x
      rw [← Matrix.mulVec_mulVec, hb3 0 _ (by rw [coboundary_zero_zero, zero_mulVec]), zero_mulVec]
    have h2 : (1 : Matrix (Fin (β 0)) (Fin (β 0)) ℝ) = 0 := (hb1 0).symm.trans h1
    by_contra hne
    have h3 := congrFun (congrFun h2 ⟨0, Nat.pos_of_ne_zero hne⟩) ⟨0, Nat.pos_of_ne_zero hne⟩
    simp at h3
  · obtain ⟨u, hu⟩ := hz q
    have h1 : coboundary F g (q + 1) q * z q = 0 := by
      rw [hu, Matrix.mul_add, (hZ q _).1, zero_add, ← Matrix.mul_assoc, hdd, Matrix.zero_mul]
    have h2 : (Z q)ᵀ * z q = (Z q)ᵀ * Z q := by
      rw [hu, Matrix.mul_add, ← Matrix.mul_assoc,
        Torsion.transpose_mul_eq_zero_comm (hZ q (q - 1)).2, Matrix.zero_mul, add_zero]
    have h3 := Torsion.sq_det_adapted (w₁ := b q) (w₂ := b (q + 1)) (hdd q) (hZ q _).1 (hZ q _).2
      (hdet q).1 (hdet q).2 (hb1 q) (hb2 q) (hb3 q) (hb1 (q + 1)) (hb2 (q + 1)) (hb3 (q + 1)) h1 h2
      (indexEquivOfInv (hX' q) (hX q))
    rw [hb1, hb1, det_one, det_one, one_pow, mul_one, mul_one] at h3
    exact fun h => mul_ne_zero (key q).1 (hdet q).2 (h3.symm.trans (by rw [h, zero_pow two_ne_zero]))

end Gauge.IsReidemeisterTorsion
