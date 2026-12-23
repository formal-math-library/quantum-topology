import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Knot.StereographicParallel

/-!
# Connected sums read off in the 3-sphere

Two knots of the 3-sphere follow the great circle in the plane of the first two coordinates, each
outside one of two opposite caps, and a third knot follows both of them in their caps.  Then it is a
connected sum of the two.

## Main results

* `GukovManolescu.TrefoilSum.isSphereConnectedSum_of_eq_greatCircle`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Knot.SphereTube

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- The stereographic projection keeps the sign of the first coordinate. -/
theorem exists_pos_stereoProj_zero {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ≠ spherePole) : ∃ c > 0, stereoProj x 0 = c * (x : EuclideanSpace ℝ (Fin 4)) 0 := by
  have h1 : (x : EuclideanSpace ℝ (Fin 4)) 3 ≤ 1 :=
    (le_abs_self _).trans ((PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin 4)) 3).trans_eq
      (norm_eq_of_mem_sphere x))
  exact ⟨(1 - (x : EuclideanSpace ℝ (Fin 4)) 3)⁻¹,
    inv_pos.2 (sub_pos.2 (h1.lt_of_ne (apply_three_ne_one_of_ne_spherePole hx))),
    by simp [stereoProj]⟩

/-- **A connected sum in the 3-sphere.** -/
theorem isSphereConnectedSum_of_eq_greatCircle
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {a : ℝ} (ha : 0 < a)
    (h₁ : ∀ t, -a ≤ Real.cos t → K₁ 0 t = greatCircle 0 t)
    (h₁' : ∀ t, Real.cos t < 0 → (K₁ 0 t : EuclideanSpace ℝ (Fin 4)) 0 < 0)
    (h₂ : ∀ t, Real.cos t ≤ a → K₂ 0 t = greatCircle 0 t)
    (h₂' : ∀ t, 0 < Real.cos t → 0 < (K₂ 0 t : EuclideanSpace ℝ (Fin 4)) 0)
    (h : ∀ t, 0 ≤ Real.cos t → K 0 t = K₂ 0 t) (h' : ∀ t, Real.cos t ≤ 0 → K 0 t = K₁ 0 t) :
    IsSphereConnectedSum K₁ K₂ K := by
  have hC : ∀ t, greatCircle 0 t ≠ spherePole := fun t e => by
    have := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) e
    simp [coe_greatCircle, spherePole] at this
  have hpole : (spherePole : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simp [spherePole]
  have hp₁ : ∀ i t, K₁ i t ≠ spherePole := fun i t e => by
    rw [Fin.fin_one_eq_zero i] at e
    rcases lt_or_ge (Real.cos t) 0 with ht | ht
    · exact (h₁' t ht).ne (by rw [e, hpole])
    · exact hC t (by rw [← h₁ t (by linarith), e])
  have hp₂ : ∀ i t, K₂ i t ≠ spherePole := fun i t e => by
    rw [Fin.fin_one_eq_zero i] at e
    rcases lt_or_ge 0 (Real.cos t) with ht | ht
    · exact (h₂' t ht).ne' (by rw [e, hpole])
    · exact hC t (by rw [← h₂ t (by linarith), e])
  have hp : ∀ i t, K i t ≠ spherePole := fun i t => by
    rw [Fin.fin_one_eq_zero i]
    rcases le_total 0 (Real.cos t) with ht | ht
    · exact h t ht ▸ hp₂ 0 t
    · exact h' t ht ▸ hp₁ 0 t
  have hCp : ∀ t, stereoProj (greatCircle 0 t) = !₂[Real.cos t, Real.sin t, 0] := fun t => by
    rw [coe_greatCircle]
    ext i
    fin_cases i <;> simp [stereoProj]
  obtain ⟨k₁, e₁, he₁⟩ := K₁.exists_toSphere_eq hp₁
  obtain ⟨k₂, e₂, he₂⟩ := K₂.exists_toSphere_eq hp₂
  obtain ⟨k, e, he⟩ := K.exists_toSphere_eq hp
  refine ⟨k₁, k₂, k, .of_eq e₁.symm, .of_eq e₂.symm, .of_eq e.symm, k₁, k₂, k, .refl _, .refl _,
    .refl _, ⟨-a, neg_lt_zero.2 ha, fun t ht => ?_, fun t ht => ?_⟩,
    ⟨a, ha, fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [he₁, h₁ t ht.le, hCp]
  · obtain ⟨c, hc, hx⟩ := exists_pos_stereoProj_zero (hp₁ 0 t)
    rw [he₁, hx]
    exact mul_neg_of_pos_of_neg hc (h₁' t ht)
  · rw [he₂, h₂ t ht.le, hCp]
  · obtain ⟨c, hc, hx⟩ := exists_pos_stereoProj_zero (hp₂ 0 t)
    rw [he₂, hx]
    exact mul_pos hc (h₂' t ht)
  · rw [he, he₂, h t ht]
  · rw [he, he₁, h' t ht]

end GukovManolescu.TrefoilSum

end
