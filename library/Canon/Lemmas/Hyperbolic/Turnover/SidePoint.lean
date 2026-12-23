/-
The sides of the truncation triangles are near the centre.
-/
import Canon.Lemmas.Hyperbolic.Turnover.ModelBody

/-!
# A point on each side of a truncation triangle

In a truncated tetrahedron near the regular ideal octahedron every truncation triangle meets every
face that is not opposite to it in a side, and some point of that side is at bounded distance from
the centre.

## Main result

* `UpperHalfSpace.TruncatedTetrahedron.exists_side_point`.
-/

open Matrix Real

noncomputable section

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

variable (T : TruncatedTetrahedron) (hV : IsNearRegular T.vertexGram)
include hV

/-- **The sides**: the triangle at `i` meets the face `j` near the centre, off the edges. -/
theorem exists_side_point {o : Hyperbolic.UpperHalfSpace} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 3 / 4)
    (ho : ∀ k, T.faceCoord o k = s) {i j : Fin 4} (hij : i ≠ j) :
    ∃ X ∈ T.body, T.faceCoord X j = 0 ∧ (T.vertexGram *ᵥ T.faceCoord X) i = 0 ∧
      (∀ k, k ≠ j → 0 < T.faceCoord X k) ∧ cosh (dist o X) ≤ 1000 := by
  obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hij
  have hsum : ∀ f : Fin 4 → ℝ, ∑ k, f k = f (e 0) + f (e 1) + f (e 2) + f (e 3) := fun f => by
    rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  have ne : ∀ a b : Fin 4, a ≠ b → e a ≠ e b := fun a b h => e.injective.ne h
  set r := (T.vertexGram (e 2) (e 0) + T.vertexGram (e 2) (e 1)) / -T.vertexGram (e 2) (e 2) with hr
  obtain ⟨d2, g2⟩ := hV.diag (e 2)
  obtain ⟨f20, g20⟩ := hV.off (ne 2 0 (by decide))
  obtain ⟨f21, g21⟩ := hV.off (ne 2 1 (by decide))
  have hr1 : 9 / 5 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; linarith
  have hr2 : r ≤ 11 / 5 := by rw [hr, div_le_iff₀ (by linarith)]; linarith
  set u : Fin 4 → ℝ := fun k => if k = e 2 then r else if k = e 3 then 0 else 1 with hu
  have hu' : u (e 0) = 1 ∧ u (e 1) = 1 ∧ u (e 2) = r ∧ u (e 3) = 0 := by
    simp [hu, ne 0 2 (by decide), ne 0 3 (by decide), ne 1 2 (by decide), ne 1 3 (by decide),
      ne 3 2 (by decide)]
  have hmul : ∀ k, (T.vertexGram *ᵥ u) k =
      T.vertexGram k (e 0) + T.vertexGram k (e 1) + T.vertexGram k (e 2) * r := fun k => by
    simp [mulVec, dotProduct, hsum fun a => T.vertexGram k a * u a, hu']
  have h2 : (T.vertexGram *ᵥ u) (e 2) = 0 := by
    have : T.vertexGram (e 2) (e 2) ≠ 0 := by linarith
    rw [hmul, hr]
    field_simp
    ring
  obtain ⟨d0, -⟩ := hV.diag (e 0)
  obtain ⟨d1, -⟩ := hV.diag (e 1)
  obtain ⟨f01, -⟩ := hV.off (ne 0 1 (by decide))
  obtain ⟨f10, -⟩ := hV.off (ne 1 0 (by decide))
  obtain ⟨f02, -⟩ := hV.off (ne 0 2 (by decide))
  obtain ⟨f12, -⟩ := hV.off (ne 1 2 (by decide))
  obtain ⟨f30, -⟩ := hV.off (ne 3 0 (by decide))
  obtain ⟨f31, -⟩ := hV.off (ne 3 1 (by decide))
  obtain ⟨f32, -⟩ := hV.off (ne 3 2 (by decide))
  have h0 : 2 / 5 ≤ (T.vertexGram *ᵥ u) (e 0) := by
    rw [hmul]
    linarith [mul_le_mul f02 hr1 (by norm_num) (by linarith : 0 ≤ T.vertexGram (e 0) (e 2))]
  have h1 : 2 / 5 ≤ (T.vertexGram *ᵥ u) (e 1) := by
    rw [hmul]
    linarith [mul_le_mul f12 hr1 (by norm_num) (by linarith : 0 ≤ T.vertexGram (e 1) (e 2))]
  have h3 : 0 ≤ (T.vertexGram *ᵥ u) (e 3) := by
    rw [hmul]
    linarith [mul_nonneg (by linarith : 0 ≤ T.vertexGram (e 3) (e 2)) (by linarith : 0 ≤ r)]
  set q := u ⬝ᵥ (T.vertexGram *ᵥ u) with hq
  have hq1 : 4 / 5 ≤ q := by
    rw [hq, dotProduct, hsum, hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2, h2]
    linarith
  have hcases : ∀ k, k = e 0 ∨ k = e 1 ∨ k = e 2 ∨ k = e 3 := fun k => by
    obtain ⟨a, rfl⟩ := e.surjective k
    fin_cases a <;> simp
  have hu0 : ∀ k, 0 ≤ u k := fun k => by
    rcases hcases k with rfl | rfl | rfl | rfl <;>
      linarith [hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2]
  set t := (√q)⁻¹ with ht
  have hs' : 0 < √q := sqrt_pos.2 (by linarith)
  have ht0 : 0 < t := inv_pos.2 hs'
  have ht2 : t ≤ 2 := by
    rw [ht, inv_le_iff_one_le_mul₀ hs']
    linarith [le_sqrt_of_sq_le (by linarith : ((1 : ℝ) / 2) ^ 2 ≤ q)]
  have hnorm : (t • u) ⬝ᵥ (T.vertexGram *ᵥ (t • u)) = 1 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, ← hq, smul_eq_mul, smul_eq_mul, ht,
      ← mul_assoc, ← mul_inv, mul_self_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
  obtain ⟨X, hX⟩ := T.exists_faceCoord_eq (u := t • u)
    (fun k => mul_nonneg ht0.le (hu0 k)) hnorm
  have hVX : ∀ k, (T.vertexGram *ᵥ T.faceCoord X) k = t * (T.vertexGram *ᵥ u) k := fun k => by
    rw [hX, mulVec_smul]
    rfl
  refine ⟨X, fun k => ⟨?_, ?_⟩, ?_, ?_, fun k hk => ?_, ?_⟩
  · rw [hX]; exact mul_nonneg ht0.le (hu0 k)
  · rw [hVX]
    refine mul_nonneg ht0.le ?_
    rcases hcases k with rfl | rfl | rfl | rfl <;> linarith
  · simp [hX, hu'.2.2.2]
  · rw [hVX, h2, mul_zero]
  · rcases hcases k with rfl | rfl | rfl | rfl
    · simpa [hX, hu'.1] using ht0
    · simpa [hX, hu'.2.1] using ht0
    · simpa [hX, hu'.2.2.1] using mul_pos ht0 (by linarith : 0 < r)
    · exact absurd rfl hk
  · rw [T.cosh_dist_eq_sum ho, hsum, hX]
    have hrow : ∀ k, 0 ≤ s * ∑ l, T.vertexGram k l ∧ s * ∑ l, T.vertexGram k l ≤ 1 := fun k => by
      obtain ⟨a, b⟩ := T.row_sum_bounds hV k
      exact ⟨mul_nonneg hs0.le (by linarith), by nlinarith⟩
    have hb : ∀ k, (t • u) k * (s * ∑ l, T.vertexGram k l) ≤ 2 * u k := fun k =>
      (mul_le_of_le_one_right (mul_nonneg ht0.le (hu0 k)) (hrow k).2).trans
        (mul_le_mul_of_nonneg_right ht2 (hu0 k))
    linarith [hb (e 0), hb (e 1), hb (e 2), hb (e 3), hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2]

end UpperHalfSpace.TruncatedTetrahedron
