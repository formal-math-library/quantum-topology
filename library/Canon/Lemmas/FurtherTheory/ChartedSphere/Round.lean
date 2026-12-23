/-
The boundary of the cube and the round sphere.
-/
import Canon.DefectTQFT.Gray.Picture

/-!
# Radial projection of the cube

Radial projection from the centre carries the boundary of the unit cube homeomorphically onto the
smallest sphere around the cube, of radius `√3 / 2`.

## Main definitions and results

* `FurtherTheory.ChartedSphere.roundSphere`
* `FurtherTheory.ChartedSphere.exists_radialProjection`
-/

noncomputable section

open Set

namespace FurtherTheory.ChartedSphere

open DefectTQFT

/-- The sphere of radius `√3 / 2` around the centre of the unit cube, the smallest that encloses
the cube. -/
def roundSphere : Set (Fin 3 → ℝ) :=
  {p | ∑ i, (p i - 1 / 2) ^ 2 = 3 / 4}

/-- The boundary of the cube is the sphere of radius `1 / 2` around its centre for the maximum
norm. -/
theorem mem_cubeBoundary_iff_norm {q : Fin 3 → ℝ} :
    q ∈ cubeBoundary ↔ ‖q - fun _ => (1 / 2 : ℝ)‖ = 1 / 2 := by
  set v : Fin 3 → ℝ := q - fun _ => 1 / 2
  have h₁ : ∀ i, q i ∈ Icc (0 : ℝ) 1 ↔ ‖v i‖ ≤ 1 / 2 := fun i => by
    rw [Real.norm_eq_abs, abs_le, mem_Icc, show v i = q i - 1 / 2 from rfl]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h₂ : ∀ i, (q i = 0 ∨ q i = 1) ↔ ‖v i‖ = 1 / 2 := fun i => by
    rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show v i = q i - 1 / 2 from rfl]
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  simp only [cubeBoundary, mem_ofPred_eq, h₁, h₂]
  constructor
  · rintro ⟨h, i, hi⟩
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 h) (hi ▸ norm_le_pi_norm _ i)
  · intro h
    refine ⟨fun i => h ▸ norm_le_pi_norm _ i, ?_⟩
    by_contra hn
    push Not at hn
    exact ((pi_norm_lt_iff (by norm_num)).2 fun i =>
      lt_of_le_of_ne (h ▸ norm_le_pi_norm _ i) (hn i)).ne h

/-- Radial projection from the centre identifies the boundary of the cube with the round sphere
around it. -/
theorem exists_radialProjection :
    ∃ h : cubeBoundary ≃ₜ roundSphere, ∀ q, ∃ t : ℝ, 1 ≤ t ∧
      ∀ i, (h q).1 i - 1 / 2 = t * (q.1 i - 1 / 2) := by
  set c : Fin 3 → ℝ := fun _ => 1 / 2
  let N : (Fin 3 → ℝ) → ℝ := fun v => √(4 / 3 * ∑ i, v i ^ 2)
  have hN : Continuous N := by fun_prop
  have hNs : ∀ {t : ℝ}, 0 ≤ t → ∀ v, N (t • v) = t * N v := fun {t} ht v => by
    simp only [N, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [mul_left_comm, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  have hNr : ∀ p, p ∈ roundSphere ↔ N (p - c) = 1 := fun p => by
    rw [Real.sqrt_eq_one]
    simp only [roundSphere, mem_ofPred_eq, Pi.sub_apply, c]
    constructor <;> intro h <;> linarith
  have hq : ∀ q : cubeBoundary, ‖q.1 - c‖ = 1 / 2 := fun q => mem_cubeBoundary_iff_norm.1 q.2
  -- the boundary of the cube lies in the ball and misses its centre
  have hpos : ∀ q : cubeBoundary, 0 < N (q.1 - c) ∧ N (q.1 - c) ≤ 1 := fun q => by
    obtain ⟨hI, i, hi⟩ := q.2
    constructor
    · refine Real.sqrt_pos.2 (mul_pos (by norm_num) (Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero ?_⟩))
      rcases hi with hi | hi <;> norm_num [c, hi]
    · refine Real.sqrt_le_one.2 ?_
      have : ∀ j, (q.1 - c) j ^ 2 ≤ 1 / 4 := fun j => by
        have := hI j
        simp only [Pi.sub_apply, c]
        nlinarith [this.1, this.2]
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => this j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      push_cast at this
      linarith
  have hp : ∀ p : roundSphere, 0 < ‖p.1 - c‖ := fun p => norm_pos_iff.2 fun h => by
    have := (hNr p.1).1 p.2
    simp [h, N] at this
  let e : cubeBoundary ≃ₜ roundSphere :=
    { toFun := fun q => ⟨c + (N (q.1 - c))⁻¹ • (q.1 - c), (hNr _).2 (by
        rw [add_sub_cancel_left, hNs (inv_nonneg.2 (hpos q).1.le), inv_mul_cancel₀ (hpos q).1.ne'])⟩
      invFun := fun p => ⟨c + (2 * ‖p.1 - c‖)⁻¹ • (p.1 - c), mem_cubeBoundary_iff_norm.2 (by
        rw [show (fun _ => (1 / 2 : ℝ)) = c from rfl, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
        field_simp [(hp p).ne'])⟩
      left_inv := fun q => Subtype.ext (by
        dsimp only
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos q).1.le), hq,
          smul_smul, show (2 * ((N (q.1 - c))⁻¹ * (1 / 2)))⁻¹ * (N (q.1 - c))⁻¹ = 1 by
            have := (hpos q).1.ne'
            field_simp]
        simp)
      right_inv := fun p => Subtype.ext (by
        dsimp only
        have h0 : 0 < (2 * ‖p.1 - c‖)⁻¹ := inv_pos.2 (mul_pos two_pos (hp p))
        rw [add_sub_cancel_left, hNs h0.le, (hNr p.1).1 p.2, mul_one, smul_smul,
          inv_mul_cancel₀ h0.ne']
        simp)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add ((Continuous.inv₀
          (hN.comp (continuous_subtype_val.sub continuous_const)) fun q => (hpos q).1.ne').smul
          (continuous_subtype_val.sub continuous_const))) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_const.add ((Continuous.inv₀
          (continuous_const.mul (continuous_subtype_val.sub continuous_const).norm)
          fun p => (mul_pos two_pos (hp p)).ne').smul
          (continuous_subtype_val.sub continuous_const))) _ }
  refine ⟨e, fun q => ⟨(N (q.1 - c))⁻¹, (one_le_inv₀ (hpos q).1).2 (hpos q).2, fun i => ?_⟩⟩
  simp [e, c]

end FurtherTheory.ChartedSphere

end
