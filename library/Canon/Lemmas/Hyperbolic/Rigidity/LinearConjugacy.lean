/-
Linear maps that conjugate one isometry of the upper half-space to another on the boundary.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryAction

/-!
# A linear conjugacy between isometries moving `∞` is a similarity

* `Hyperbolic.HalfSpaceModel.exists_norm_eq_mul_of_conj`: a linear bijection of `ℝⁿ` that
  conjugates the boundary action of an isometry moving `∞` to that of an isometry multiplies all
  norms by one factor.
* `Hyperbolic.HalfSpaceModel.exists_boundaryMap_eq_affine`: such maps are boundary actions.
-/

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- An affine map whose linear part multiplies all norms by one factor is the boundary action of
an isometry fixing `∞`. -/
theorem exists_boundaryMap_eq_affine (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ]
    (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, ‖A v‖ = c * ‖v‖) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, boundaryMap g OnePoint.infty = OnePoint.infty ∧
      ∀ v : EuclideanSpace ℝ (Fin n), boundaryMap g (v : OnePoint (EuclideanSpace ℝ (Fin n))) =
          ((A v + b : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) := by
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)) :=
    { A.trans (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n)) c⁻¹ (inv_ne_zero hc.ne')) with
      norm_map' := fun v => by
        change ‖c⁻¹ • A v‖ = ‖v‖
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, hA, inv_mul_cancel_left₀ hc.ne'] }
  refine ⟨similarity c hc L b, boundaryMap_similarity_infty c hc L b, fun v => ?_⟩
  rw [boundaryMap_similarity_coe]
  congr 2
  exact smul_inv_smul₀ hc.ne' (A v)

/-- A function `f` with `f (v + w) (v + w) = f v v + f w w` that is constant on lines through the
origin is constant away from the origin. -/
theorem eq_of_forall_add_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hline : ∀ (c : ℝ) (v : E), c ≠ 0 → f (c • v) = f v)
    (hadd : ∀ v w : E, v ≠ 0 → w ≠ 0 → v + w ≠ 0 → f (v + w) • (v + w) = f v • v + f w • w)
    {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) : f v = f w := by
  by_cases h : ∃ c : ℝ, w = c • v
  · obtain ⟨c, rfl⟩ := h
    exact (hline c v (fun hc => hw (by simp [hc]))).symm
  · have hvw : v + w ≠ 0 := fun he => h ⟨-1, by rw [neg_one_smul, eq_neg_of_add_eq_zero_right he]⟩
    have he : (f (v + w) - f v) • v + (f (v + w) - f w) • w = 0 := by
      linear_combination (norm := module) hadd v w hv hw hvw
    have h2 : f (v + w) - f w = 0 := by
      by_contra hne
      refine h ⟨-((f (v + w) - f w)⁻¹ * (f (v + w) - f v)), ?_⟩
      rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hne]
      linear_combination (norm := module) he
    rw [h2, zero_smul, add_zero, smul_eq_zero, or_iff_left hv] at he
    linarith

/-- A linear bijection of `ℝⁿ` that conjugates the boundary action of an isometry not fixing `∞`
to the boundary action of an isometry multiplies all norms by one factor. -/
theorem exists_norm_eq_mul_of_conj (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n)))
    {g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hg : boundaryMap g OnePoint.infty ≠ OnePoint.infty)
    (hconj : ∀ ξ, boundaryMap h (ξ.map A) = (boundaryMap g ξ).map A) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, ‖A v‖ = c * ‖v‖ := by
  obtain ⟨q, s, hs, L, b, rfl⟩ := exists_eq_inversion_of_boundaryMap_infty hg
  have hh : boundaryMap h OnePoint.infty ≠ OnePoint.infty := fun he => by
    have := hconj OnePoint.infty
    simp [he] at this
  obtain ⟨q', s', hs', L', b', rfl⟩ := exists_eq_inversion_of_boundaryMap_infty hh
  have hb : b' = A b := OnePoint.coe_injective <| by simpa using hconj OnePoint.infty
  have hq : q' = A q := by
    refine OnePoint.coe_injective ((boundaryMap_bijective
      (((horizTranslation (-q')).trans inversion).trans (similarity s' hs' L' b'))).1 ?_)
    refine Eq.trans ?_ (hconj (q : OnePoint (EuclideanSpace ℝ (Fin n)))).symm
    simp
  subst hb hq
  have key : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      (s' * (‖A v‖ ^ 2)⁻¹) • L' (A v) = (s * (‖v‖ ^ 2)⁻¹) • A (L v) := fun v hv => by
    have hAv : A v ≠ 0 := A.map_ne_zero_iff.2 hv
    have := hconj ((q + v : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n)))
    simp [boundaryMap_inversion_coe hv, boundaryMap_inversion_coe hAv, map_add, map_smul,
      ← smul_assoc] at this
    simpa [mul_comm] using this
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun v => s' * ‖v‖ ^ 2 / (s * ‖A v‖ ^ 2) with hf
  have hAL : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → L' (A (f v • v)) = A (L v) := fun v hv => by
    have h := congrArg (fun x => (‖v‖ ^ 2 / s) • x) (key v hv)
    simp only [smul_smul] at h
    have := norm_pos_iff.2 hv
    have := norm_pos_iff.2 (A.map_ne_zero_iff.2 hv)
    rw [show ‖v‖ ^ 2 / s * (s * (‖v‖ ^ 2)⁻¹) = 1 by field_simp, one_smul] at h
    rw [map_smul, map_smul, ← h]
    congr 1
    simp only [hf]
    field_simp
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnt
  · exact ⟨1, one_pos, fun v => by simp [Subsingleton.elim v 0]⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨‖A v₀‖ / ‖v₀‖, div_pos (norm_pos_iff.2 (A.map_ne_zero_iff.2 hv₀))
    (norm_pos_iff.2 hv₀), fun w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hc : f v₀ = f w := by
    refine eq_of_forall_add_smul_eq (fun c v hc => ?_) (fun v w hv hw hvw => ?_) hv₀ hw
    · rcases eq_or_ne v 0 with rfl | hv
      · simp
      · have := norm_pos_iff.2 hv
        have := norm_pos_iff.2 (A.map_ne_zero_iff.2 hv)
        simp only [hf, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        field_simp
    · apply A.injective
      apply L'.injective
      rw [hAL _ hvw, map_add L, map_add A, ← hAL v hv, ← hAL w hw, ← map_add L', ← map_add A]
  have h1 := norm_pos_iff.2 hw
  have h2 := norm_pos_iff.2 (A.map_ne_zero_iff.2 hw)
  have h3 := norm_pos_iff.2 hv₀
  have h4 := norm_pos_iff.2 (A.map_ne_zero_iff.2 hv₀)
  simp only [hf] at hc
  rw [← sq_eq_sq₀ h2.le (by positivity)]
  field_simp at hc ⊢
  nlinarith [hc, mul_pos hs hs']

end Hyperbolic.HalfSpaceModel
