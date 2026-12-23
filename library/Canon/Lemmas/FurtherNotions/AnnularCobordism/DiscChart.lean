/-
A chart of the plane around the disc bounded by a smooth Jordan curve.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve

/-!
# A chart around the disc of a smooth Jordan curve

Let `C` be a smooth Jordan curve and `Y` a closed set off its cell.  Then there is an embedding of
the plane into itself that carries exactly the unit circle into `C` and nothing into `Y`.

## Main results

* `FurtherNotions.AnnularCobordism.exists_discChart`
-/

open Set Metric Function Jordan
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- An embedding of the plane onto the open disc of radius `R > 1` that preserves the unit
circle. -/
theorem exists_shrink {R : ℝ} (hR : 1 < R) :
    ∃ σ : ℂ → ℂ, ContDiff ℝ ∞ σ ∧ Injective σ ∧ (∀ z, Bijective (fderiv ℝ σ z)) ∧
      (∀ z, ‖σ z‖ < R) ∧ (∀ z, ‖σ z‖ = 1 ↔ ‖z‖ = 1) ∧ ∀ z, ‖z‖ = 1 → σ z = z := by
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  set a : ℂ → ℝ := fun z => R ^ 2 - 1 + ‖z‖ ^ 2 with ha
  have ha0 : ∀ z, 0 < a z := fun z => add_pos_of_pos_of_nonneg hR2 (sq_nonneg _)
  have has : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_norm_sq ℝ)
  set σ : ℂ → ℂ := fun z => (R / √(a z)) • z with hσ
  have hσs : ContDiff ℝ ∞ σ := (contDiff_const.div (has.sqrt fun z => (ha0 z).ne')
    fun z => (Real.sqrt_pos.2 (ha0 z)).ne').smul contDiff_id
  have hn : ∀ z, ‖σ z‖ ^ 2 = R ^ 2 * ‖z‖ ^ 2 / a z := fun z => by
    rw [hσ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (ha0 z).le]
    ring
  set g : ℂ → ℂ := fun w => (√(R ^ 2 - 1) / √(R ^ 2 - ‖w‖ ^ 2)) • w with hg
  have hlt : ∀ z, 0 < R ^ 2 - ‖σ z‖ ^ 2 := fun z => by
    rw [hn, sub_pos, div_lt_iff₀ (ha0 z)]
    nlinarith [sq_nonneg ‖z‖]
  have hgσ : ∀ z, g (σ z) = z := fun z => by
    have h1 : R ^ 2 - ‖σ z‖ ^ 2 = R ^ 2 * (R ^ 2 - 1) / a z := by
      rw [hn, eq_div_iff (ha0 z).ne', sub_mul, div_mul_cancel₀ _ (ha0 z).ne']
      ring
    have h2 : √(R ^ 2 - ‖σ z‖ ^ 2) = R * √(R ^ 2 - 1) / √(a z) := by
      rw [h1, Real.sqrt_div' _ (ha0 z).le, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith)]
    rw [hg]
    simp only [h2]
    rw [hσ]
    simp only [smul_smul]
    have h3 : √(R ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 hR2).ne'
    have h4 : √(a z) ≠ 0 := (Real.sqrt_pos.2 (ha0 z)).ne'
    have h5 : R ≠ 0 := by linarith
    have : √(R ^ 2 - 1) / (R * √(R ^ 2 - 1) / √(a z)) * (R / √(a z)) = 1 := by field_simp
    rw [this, one_smul]
  refine ⟨σ, hσs, HasLeftInverse.injective ⟨g, hgσ⟩, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z hz => ?_⟩
  · have hgs : DifferentiableAt ℝ g (σ z) := by
      have h1 : ContDiffAt ℝ 1 (fun w : ℂ => √(R ^ 2 - ‖w‖ ^ 2)) (σ z) :=
        (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.sqrt (hlt z).ne'
      exact ((contDiffAt_const.div h1 (Real.sqrt_pos.2 (hlt z)).ne').smul
        contDiffAt_id).differentiableAt one_ne_zero
    have h1 : (fderiv ℝ g (σ z)).comp (fderiv ℝ σ z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z hgs (hσs.differentiable (by simp) z),
        show g ∘ σ = id from funext hgσ, fderiv_id]
    have hinj : Injective (fderiv ℝ σ z) :=
      HasLeftInverse.injective ⟨fderiv ℝ g (σ z), fun v => congrArg (· v) h1⟩
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ σ z).toLinearMap)).1 hinj⟩
  · exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (sub_pos.1 (hlt z))
  · have h1 : ‖σ z‖ = 1 ↔ ‖σ z‖ ^ 2 = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm
    have h2 : ‖z‖ = 1 ↔ ‖z‖ ^ 2 = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm
    rw [h1, h2, hn, div_eq_one_iff_eq (ha0 z).ne', ha]
    constructor
    · intro h
      have : (R ^ 2 - 1) * (‖z‖ ^ 2 - 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hR2.ne']
    · intro h
      show R ^ 2 * ‖z‖ ^ 2 = R ^ 2 - 1 + ‖z‖ ^ 2
      rw [h]
      ring
  · have h1 : a z = R ^ 2 := by
      show R ^ 2 - 1 + ‖z‖ ^ 2 = R ^ 2
      rw [hz]
      ring
    have h2 : R ≠ 0 := by linarith
    show (R / √(a z)) • z = z
    rw [h1, Real.sqrt_sq (by linarith), div_self h2, one_smul]

/-- **A chart around the disc of a smooth Jordan curve.** -/
theorem exists_discChart {Y C : Set ℂ} (hY : IsClosed Y) (hC : IsSmoothCircle C)
    (hd : Disjoint (cell C) Y) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ z, Bijective (fderiv ℝ φ z)) ∧
      C ⊆ range φ ∧ (∀ z, φ z ∈ C ↔ ‖z‖ = 1) ∧ ∀ z, φ z ∉ Y := by
  obtain ⟨⟨γ, hγ, hinj, rfl⟩, hs⟩ := hC
  obtain ⟨β, O, hβ, hO, hbO, hβi, hβd, hβs, -, hβc⟩ := PlaneCurve.exists_smoothDisc hγ hinj hs
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hO.inter (hY.isOpen_compl.preimage hβ.continuous)) fun z hz =>
      ⟨hbO hz, fun h => disjoint_left.1 hd (hβc ▸ mem_image_of_mem β hz) h⟩
  rw [thickening_closedBall hδ zero_le_one] at hδO
  obtain ⟨σ, hσ, hσi, hσd, hσR, hσ1, hσ2⟩ := exists_shrink (lt_add_of_pos_right 1 hδ)
  have hmem : ∀ z, σ z ∈ O ∩ β ⁻¹' Yᶜ := fun z =>
    hδO (mem_ball_zero_iff.2 ((hσR z).trans_eq (add_comm _ _)))
  refine ⟨β ∘ σ, hβ.comp hσ, fun z w h => hσi (hβi (hmem z).1 (hmem w).1 h), fun z => ?_, ?_,
    fun z => ?_, fun z => (hmem z).2⟩
  · rw [fderiv_comp z (hβ.differentiable (by simp) _) (hσ.differentiable (by simp) z)]
    have h1 := hβd _ (hmem z).1
    have h2 : Bijective (fderiv ℝ β (σ z)) :=
      ⟨h1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ β (σ z)).toLinearMap)).1 h1⟩
    exact h2.comp (hσd z)
  · rw [← hβs]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, congrArg β (hσ2 z (mem_sphere_zero_iff_norm.1 hz))⟩
  · rw [← hβs, ← hσ1]
    constructor
    · rintro ⟨w, hw, hwz⟩
      rw [← hβi (hbO (sphere_subset_closedBall hw)) (hmem z).1 hwz]
      exact mem_sphere_zero_iff_norm.1 hw
    · exact fun h => mem_image_of_mem β (mem_sphere_zero_iff_norm.2 h)

end FurtherNotions.AnnularCobordism
