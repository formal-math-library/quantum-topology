/-
A deformation is isotopic to the identity through deformations.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Segment

/-!
# The isotopy of a deformation

Scaling the coefficient of a deformation gives a path of normalised solutions from the identity to
the deformation.  Each of them conjugates the group into Möbius transformations, and at every
point the path is continuous, since solutions of nearby coefficients differ by a map of small
bound.

## Main results

* `Kleinian.Teichmueller.Deformation.exists_isotopy`: the path.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {A : Frame}

/-- **The isotopy.**  A deformation is joined to the identity by maps that conjugate the group into
Möbius transformations and move every point continuously. -/
theorem Deformation.exists_isotopy (x : Deformation A) :
    ∃ Φ : ℝ → (ℂ ≃ₜ ℂ), (∀ u, Continuous fun t => (Φ t).onePointCongr u) ∧
      Φ 0 = Homeomorph.refl ℂ ∧ Φ 1 = x.map ∧ ∀ t, ∀ a ∈ A.group, ∃ b, Conjugates (Φ t) a b := by
  obtain ⟨d, hd, hx⟩ := x.exists_bound
  obtain ⟨μ, p, hμ, hb, hp⟩ := hx.exists_coefficient
  set k := Real.tanh d
  have h₀ : 0 ≤ k := tanh_nonneg hd
  have h₁ : k < 1 := Real.tanh_lt_one d
  set s : ℝ → ℝ := fun t => max 0 (min t 1) with hs
  have hs₀ : ∀ t, 0 ≤ s t := fun t => le_max_left _ _
  have hs₁ : ∀ t, s t ≤ 1 := fun t => max_le zero_le_one (min_le_right _ _)
  set ν : ℝ → ℂ → ℂ := fun t z => (s t : ℂ) * μ z with hν
  have hνm : ∀ t, AEStronglyMeasurable (ν t) volume := fun t => hμ.const_mul _
  have hνb : ∀ t, ∀ᵐ z, ‖ν t z‖ ≤ k := fun t => hb.mono fun z hz => by
    rw [hν, norm_mul, norm_real, Real.norm_of_nonneg (hs₀ t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hs₁ t)).trans hz
  choose Φ r hΦ0 hΦ1 hr using fun t => exists_solution h₀ h₁ (hνm t) (hνb t)
  refine ⟨Φ, fun u => ?_, ?_, ?_, fun t a ha => ?_⟩
  · induction u using OnePoint.rec with
    | infty => exact continuous_const
    | coe z =>
      simp only [onePointCongr_coe]
      refine OnePoint.continuous_coe.comp (continuous_iff_continuousAt.2 fun t₀ => ?_)
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hnear⟩ := exists_bound_norm_sub_le (Φ t₀ z) (half_pos hε)
      set η := min δ (1 / 2) with hη
      have hη0 : 0 < η := lt_min hδ one_half_pos
      have hsc : Continuous s := by fun_prop
      filter_upwards [Metric.tendsto_nhds.1 (hsc.tendsto t₀) (η * (1 - k ^ 2))
        (mul_pos hη0 (by nlinarith))] with t ht
      rw [Real.dist_eq] at ht
      have hq : IsNormalisedQC η ((Φ t₀).symm.trans (Φ t)) := by
        refine isNormalisedQC_symm_trans h₀ h₁ hη0.le
          ((min_le_right _ _).trans_lt (by norm_num)) (hνm t₀) (hνb t₀) (hνm t) (hνb t) ?_
          (hΦ0 t₀) (hΦ1 t₀) (hr t₀) (hΦ0 t) (hΦ1 t) (hr t)
        filter_upwards [hb, hνb t₀, hνb t] with w hw hw₀ hwt
        have h1 : 1 - k ^ 2 ≤ ‖1 - conj (ν t₀ w) * ν t w‖ := by
          have h2 : ‖conj (ν t₀ w) * ν t w‖ ≤ k ^ 2 := by
            rw [norm_mul, norm_conj, sq]
            exact mul_le_mul hw₀ hwt (norm_nonneg _) h₀
          have h3 := norm_sub_norm_le (1 : ℂ) (conj (ν t₀ w) * ν t w)
          rw [norm_one] at h3
          linarith
        calc ‖ν t w - ν t₀ w‖ = |s t - s t₀| * ‖μ w‖ := by
              rw [hν, ← sub_mul, norm_mul, ← Complex.ofReal_sub, norm_real, Real.norm_eq_abs]
          _ ≤ |s t - s t₀| * 1 :=
              mul_le_mul_of_nonneg_left (hw.trans h₁.le) (abs_nonneg _)
          _ ≤ η * (1 - k ^ 2) := by rw [mul_one]; exact ht.le
          _ ≤ η * ‖1 - conj (ν t₀ w) * ν t w‖ := mul_le_mul_of_nonneg_left h1 hη0.le
      have := hnear _ (hq.mono (min_le_left _ _))
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at this
      rw [dist_eq_norm]
      linarith
  · exact IsNormalisedQC.eq_refl
      ⟨hΦ0 0, hΦ1 0, _, _, hνm 0, ae_of_all _ fun z => by simp [hν, hs], hr 0⟩
  · exact eq_of_coefficient h₀ h₁ hμ hb (hΦ0 1) (hΦ1 1) (hr 1)
      (ae_of_all _ fun z => by simp [hν, hs]) x.map_zero x.map_one hp (ae_of_all _ fun _ => rfl)
  · induction a using QuotientGroup.induction_on with | _ g => ?_
    obtain ⟨b, hb'⟩ := x.exists_conjugates _ ha
    refine exists_conjugates_of_invariant h₀ h₁ (hνm t) (hνb t) (hΦ0 t) (hΦ1 t) (hr t) ?_
    filter_upwards [hb'.coefficient_invariant h₀ h₁ hμ hb x.map_zero x.map_one hp] with z hz
    simp only [hν, beltramiPullback] at hz ⊢
    rw [mul_assoc, ← hz]

end Kleinian.Teichmueller
