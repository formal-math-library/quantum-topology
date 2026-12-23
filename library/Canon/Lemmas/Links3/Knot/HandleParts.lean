/-
The parts of the cap, the cup and the saddle near their critical points.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Links3.Knot.SaddleDisc

/-!
# The cap, the cup and the saddle near their critical points

On the cap the circle `x₀² + x₁² = 4 (t - 1 / 2)` is born at the time `1 / 2`.  Between the times
`2 / 5` and `27 / 50` the cap is a disc over the closed disc of radius `1 / 2`, and it has no other
points.  The cup is the same surface with the time reversed.  Between the times `7 / 16` and
`9 / 16` the saddle is a disc over the closed disc of radius `√199 / 16`, and at rest outside it.

## Main results

* `Knot.mem_capCarrier_iff_of_le`, `Knot.mem_cupCobordism_iff_of_ge`: the two surfaces near their
  critical points.
* `Knot.nonempty_homeomorph_capPart`, `Knot.nonempty_homeomorph_cupPart`: they are discs there.
* `Knot.mem_saddleCarrier_iff_of_le_norm`, `Knot.nonempty_homeomorph_saddlePart_disc`: the same for
  the saddle.
-/

open Diagram Set

noncomputable section

namespace Knot

/-- The cap up to the time `11 / 20`. -/
theorem mem_capCarrier_iff_of_le {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ≤ 11 / 20) :
    (x, t) ∈ capCarrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 4 * (t - 1 / 2) := by
  rw [← capProfile_of_le ht]
  rfl

/-- The cup from the time `9 / 20` on. -/
theorem mem_cupCobordism_iff_of_ge {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 9 / 20 ≤ t) :
    (x, t) ∈ cupCobordism.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 4 * (1 / 2 - t) := by
  have h := mem_image_capFlip_iff x t
  rw [capProfile_of_le (by linarith), show 1 - t - 1 / 2 = 1 / 2 - t by ring] at h
  exact h

/-- The square of the norm of the projection to the plane. -/
theorem norm_vertProj_sq (x : EuclideanSpace ℝ (Fin 3)) : ‖vertProj x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [vertProj]

/-- A surface of the plane `x₂ = 0` on which the time is a function of the place in a disc is a
disc. -/
theorem nonempty_homeomorph_of_graph {P : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
    {τ : EuclideanSpace ℝ (Fin 3) → ℝ} (hτ : Continuous τ)
    (hP : ∀ x t, (x, t) ∈ P ↔ x 2 = 0 ∧ ‖vertProj x‖ ≤ ρ ∧ t = τ x) :
    Nonempty (P ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hlift : Continuous fun y : EuclideanSpace ℝ (Fin 2) =>
      (!₂[ρ * y 0, ρ * y 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact continuous_const
  have hproj : ∀ y : EuclideanSpace ℝ (Fin 2),
      vertProj (!₂[ρ * y 0, ρ * y 1, 0] : EuclideanSpace ℝ (Fin 3)) = ρ • y := fun y => by
    ext i
    fin_cases i <;> simp [vertProj]
  have hfst : Continuous fun p : P => p.1.1 := continuous_fst.comp continuous_subtype_val
  refine ⟨⟨⟨fun p => ⟨ρ⁻¹ • vertProj p.1.1, ?_⟩,
    fun y => ⟨(!₂[ρ * y.1 0, ρ * y.1 1, 0], τ !₂[ρ * y.1 0, ρ * y.1 1, 0]), ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_le_iff₀ hρ, mul_one]
    exact ((hP p.1.1 p.1.2).1 p.2).2.1
  · refine (hP _ _).2 ⟨rfl, ?_, rfl⟩
    rw [hproj, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 y.2)
  · intro p
    obtain ⟨h1, -, h3⟩ := (hP p.1.1 p.1.2).1 p.2
    have hx : (!₂[ρ * (ρ⁻¹ • vertProj p.1.1) 0, ρ * (ρ⁻¹ • vertProj p.1.1) 1, 0] :
        EuclideanSpace ℝ (Fin 3)) = p.1.1 := by
      ext i
      fin_cases i
      · simp [vertProj, mul_inv_cancel_left₀ hρ.ne']
      · simp [vertProj, mul_inv_cancel_left₀ hρ.ne']
      · simp [h1]
    refine Subtype.ext (Prod.ext hx ?_)
    show τ _ = p.1.2
    rw [h3]
    exact congrArg τ hx
  · intro y
    refine Subtype.ext ?_
    show ρ⁻¹ • vertProj _ = y.1
    rw [hproj, inv_smul_smul₀ hρ.ne']
  · exact ((vertProjL.continuous.comp hfst).const_smul ρ⁻¹).subtype_mk _
  · exact ((hlift.comp continuous_subtype_val).prodMk
      (hτ.comp (hlift.comp continuous_subtype_val))).subtype_mk _

/-- Between the times `2 / 5` and `27 / 50` the cap is a disc. -/
theorem nonempty_homeomorph_capPart :
    Nonempty ({p ∈ capCarrier | p.2 ∈ Icc (2 / 5 : ℝ) (27 / 50) ∧
      vertProj p.1 ∈ Metric.closedBall 0 (1 / 2)} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine nonempty_homeomorph_of_graph (ρ := 2 / 5) (by norm_num)
    (τ := fun x => 1 / 2 + (x 0 ^ 2 + x 1 ^ 2) / 4) ?_ fun x t => ?_
  · exact continuous_const.add ((((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)).div_const 4)
  · have hn := norm_vertProj_sq x
    have h0 := norm_nonneg (vertProj x)
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      obtain ⟨h5, h6⟩ := (mem_capCarrier_iff_of_le (by linarith)).1 h1
      refine ⟨h5, ?_, by linarith⟩
      nlinarith
    · rintro ⟨h1, h2, rfl⟩
      have h3 : x 0 ^ 2 + x 1 ^ 2 ≤ 4 / 25 := by rw [← hn]; nlinarith
      have h4 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
      exact ⟨(mem_capCarrier_iff_of_le (by linarith)).2 ⟨h1, by ring⟩,
        ⟨by linarith, by linarith⟩, by linarith⟩

/-- Between the times `23 / 50` and `3 / 5` the cup is a disc. -/
theorem nonempty_homeomorph_cupPart :
    Nonempty ({p ∈ cupCobordism.carrier | p.2 ∈ Icc (23 / 50 : ℝ) (3 / 5) ∧
      vertProj p.1 ∈ Metric.closedBall 0 (1 / 2)} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine nonempty_homeomorph_of_graph (ρ := 2 / 5) (by norm_num)
    (τ := fun x => 1 / 2 - (x 0 ^ 2 + x 1 ^ 2) / 4) ?_ fun x t => ?_
  · exact continuous_const.sub ((((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)).div_const 4)
  · have hn := norm_vertProj_sq x
    have h0 := norm_nonneg (vertProj x)
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
      obtain ⟨h5, h6⟩ := (mem_cupCobordism_iff_of_ge (by linarith)).1 h1
      refine ⟨h5, ?_, by linarith⟩
      nlinarith
    · rintro ⟨h1, h2, rfl⟩
      have h3 : x 0 ^ 2 + x 1 ^ 2 ≤ 4 / 25 := by rw [← hn]; nlinarith
      have h4 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
      exact ⟨(mem_cupCobordism_iff_of_ge (by linarith)).2 ⟨h1, by ring⟩,
        ⟨by linarith, by linarith⟩, by linarith⟩

/-- The profile of the saddle is at most that of the first curve. -/
private theorem saddleProfile_le_first {q t : ℝ} (hq : q ^ 2 ≤ 1) :
    saddleProfile q t ≤ (4 - q ^ 2) / 16 := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 15)
    (saddleTime_nonneg t)) (saddleBump_nonneg q)) (sub_nonneg.2 hq)
  unfold saddleProfile
  nlinarith

/-- On the saddle the distance from the axis tells the second coordinate. -/
theorem norm_vertProj_saddle {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : (x, t) ∈ saddleCarrier) :
    (x 1 ^ 2 < 9 / 16 → ‖vertProj x‖ ^ 2 < 199 / 256) ∧
      (9 / 16 ≤ x 1 ^ 2 → ‖vertProj x‖ ^ 2 = 1 / 4 + 15 / 16 * x 1 ^ 2) := by
  have h0 : x 0 ^ 2 = saddleProfile (x 1) t := h.2
  rw [norm_vertProj_sq, h0]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · linarith [saddleProfile_le_first (t := t) (show x 1 ^ 2 ≤ 1 by linarith)]
  · rw [saddleProfile_of_le_sq h1]
    ring

/-- Outside the open disc of radius `√199 / 16` the saddle is at rest. -/
theorem mem_saddleCarrier_iff_of_le_norm {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 199 / 256 ≤ ‖vertProj x‖ ^ 2) (t : ℝ) :
    (x, t) ∈ saddleCarrier ↔ x 2 = 0 ∧ 9 / 16 ≤ x 1 ^ 2 ∧ x 0 ^ 2 = (4 - x 1 ^ 2) / 16 := by
  constructor
  · intro h
    have h1 : 9 / 16 ≤ x 1 ^ 2 :=
      not_lt.1 fun h1 => absurd ((norm_vertProj_saddle h).1 h1) hx.not_gt
    exact ⟨h.1, h1, (saddleProfile_of_le_sq h1 t) ▸ h.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (saddleProfile_of_le_sq h2 t).symm ▸ h3⟩

/-- Between the times `7 / 16` and `9 / 16` the saddle is a disc over the closed disc of radius
`√199 / 16`. -/
theorem nonempty_homeomorph_saddlePart_disc :
    Nonempty ({p ∈ saddleCarrier | p.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧
      vertProj p.1 ∈ Metric.closedBall 0 (√199 / 16)} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have h : {p : EuclideanSpace ℝ (Fin 3) × ℝ | p ∈ saddleCarrier ∧
      p.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ vertProj p.1 ∈ Metric.closedBall 0 (√199 / 16)} =
      {p | p ∈ saddleCarrier ∧ p.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ |p.1 1| ≤ 3 / 4} := by
    ext ⟨x, t⟩
    refine and_congr_right fun hx => and_congr_right fun _ => ?_
    have h2 := norm_vertProj_saddle hx
    have h3 : vertProj x ∈ Metric.closedBall 0 (√199 / 16) ↔ ‖vertProj x‖ ^ 2 ≤ 199 / 256 := by
      rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg (vertProj x)),
        ← abs_of_nonneg (show 0 ≤ √199 / 16 by positivity), ← sq_le_sq, div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have h4 : |x 1| ≤ 3 / 4 ↔ x 1 ^ 2 ≤ 9 / 16 := by
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num), ← sq_le_sq]
      norm_num
    rw [h3]
    refine Iff.trans ?_ h4.symm
    rcases lt_or_ge (x 1 ^ 2) (9 / 16) with h5 | h5
    · exact iff_of_true (h2.1 h5).le h5.le
    · rw [h2.2 h5]
      constructor <;> intro h6 <;> linarith
  rw [h]
  exact nonempty_homeomorph_saddlePart

end Knot
