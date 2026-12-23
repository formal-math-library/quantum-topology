/-
The operators of the constant ends of the half plane in one variable.
-/
import Canon.Lemmas.FloerAnalysis.CR.Assembly
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelFredholm
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Fredholm
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Strip

/-!
# Constant ends

In the coordinate of the strip a term of order zero whose coefficient depends on the distance from
the origin alone is a diagonal model.  So constant terms that are not integral are invertible, and
their indices differ by the number of the integers between them.

## Main definitions

* `ScaledHalfPlane.radialTerm d κ`: the term with the coefficient `κ`.

## Main results

* `ScaledHalfPlane.isInvertibleEnd_const`, `ScaledHalfPlane.endIndex_const_sub`: the constant ends.
-/

open MeasureTheory Set Filter Topology Bornology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis FloerAnalysis.CR

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {κ : ℝ → ℝ} {a b c T : ℝ}

/-- The term of order zero whose coefficient depends on the distance from the origin. -/
def radialTerm (d : ℕ) (κ : ℝ → ℝ) (z : ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  endTerm (fun _ => (κ (Real.log ‖z‖ / Real.pi) / Real.pi) • .id ℝ _) z

theorem continuousOn_radialTerm (hκ : Continuous κ) :
    ContinuousOn (radialTerm d κ) (upperHalf \ {0}) := by
  have h1 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (upperHalf \ {0}) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz.2
  exact (Complex.continuous_conj.continuousOn.inv₀ fun z hz => by simpa using hz.2).smul
    (((hκ.comp_continuousOn (h1.div_const _)).div_const _).smul continuousOn_const)

theorem norm_radialTerm {z : ℂ} (hz : z ≠ 0) :
    ‖z‖ * ‖radialTerm d κ z‖ ≤ |κ (Real.log ‖z‖ / Real.pi)| := by
  have hz' := norm_pos_iff.2 hz
  rw [radialTerm, endTerm, norm_smul, norm_inv, RCLike.norm_conj, mul_inv_cancel_left₀ hz'.ne',
    norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
  have h1 : ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 := Real.pi_gt_three
  calc |κ (Real.log ‖z‖ / Real.pi)| / Real.pi * ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖
      ≤ |κ (Real.log ‖z‖ / Real.pi)| / 1 * 1 := by gcongr; linarith
    _ = _ := by rw [div_one, mul_one]

/-- In the coordinate of the strip the coefficient depends on the second variable alone. -/
theorem exists_radialEquiv (d : ℕ) :
    ∃ (M : sections {0} (fun _ => 1) (realBoundary d) ≃L[ℝ]
          stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) 4)
      (N : Lp (Fin d → ℂ) 4 (area {0} fun _ => 1) ≃L[ℝ]
          Lp (Fin d → ℂ) 4 (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      ∀ κ a b T, HasEndValues κ a b T → ∀ ξ,
        N (operator {0} (fun _ => 1) (realBoundary d) (radialTerm d κ) ξ) =
          crOperator (diagTerm fun _ => κ) (M ξ) := by
  obtain ⟨M, N, -, h⟩ := exists_stripEquiv d
  refine ⟨M, N, fun κ a b T hκ ξ => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hκ.continuous.continuousOn
  have hC' (t : ℝ) : |κ t| ≤ max C (max |a| |b|) := by
    rcases le_total t (-T) with h1 | h1
    · exact hκ.left t h1 ▸ (le_max_left _ _).trans (le_max_right _ _)
    rcases le_total T t with h2 | h2
    · exact hκ.right t h2 ▸ (le_max_right _ _).trans (le_max_right _ _)
    · exact (hC t ⟨h1, h2⟩).trans (le_max_left _ _)
  rw [h (radialTerm d κ) (continuousOn_radialTerm hκ.continuous)
    ⟨_, fun z hz => (norm_radialTerm hz.2).trans (hC' _)⟩ ξ]
  congr 2
  ext x v k
  have h1 : ‖Complex.exp (Real.pi * (x.2 + (1 - x.1) * Complex.I))‖ = Real.exp (Real.pi * x.2) := by
    rw [Complex.norm_exp]
    simp
  have h2 := (map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero
    (Real.pi * (x.2 + (1 - x.1) * Complex.I)))
  rw [radialTerm, endTerm, h1, Real.log_exp, mul_div_cancel_left₀ _ Real.pi_ne_zero, diagTerm_apply]
  generalize Complex.exp (Real.pi * (x.2 + (1 - x.1) * Complex.I)) = z at *
  have h3 : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp
  field_simp

/-- If the end values of the coefficient are not integral, the operator is Fredholm, and its index
is the number of the integers that the coefficient crosses. -/
theorem isFredholm_index_radialTerm (hκ : HasEndValues κ (Real.pi * a) (Real.pi * b) T)
    (hκs : ContDiff ℝ ∞ κ) (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n) :
    (operator {0} (fun _ => 1) (realBoundary 1) (radialTerm 1 κ)).IsFredholm ∧
      (operator {0} (fun _ => 1) (realBoundary 1) (radialTerm 1 κ)).toLinearMap.index =
        ⌊b⌋ - ⌊a⌋ := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hne {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) (n : ℤ) : Real.pi * x ≠ n * Real.pi := fun h =>
    hx n (mul_right_cancel₀ Real.pi_ne_zero (by rw [mul_comm, h]))
  have := completeSpace_stripBoundarySpace (V := Fin 1 → ℂ) (p := 4) hp (by simp)
    (fun _ => realSubspace 1) (fun _ => realSubspace 1)
  obtain ⟨M, N, h⟩ := exists_radialEquiv 1
  obtain ⟨h1, h2⟩ := isFredholm_index_diagTerm_of_bound (p := 4) hp (by simp)
    (hasEquicontinuousReps hp (by simp) _ _)
    (exists_norm_le_crOperator_const hp (by simp)) (κ := fun _ : Fin 1 => κ) (fun _ => hκs)
    (fun _ => hκ) (fun _ => hne ha) fun _ => hne hb
  have h3 : operator {0} (fun _ => 1) (realBoundary 1) (radialTerm 1 κ) = (N.symm : _ →L[ℝ] _) ∘L
      crOperator (F₀ := fun _ => realSubspace 1) (F₁ := fun _ => realSubspace 1) (p := 4)
        (diagTerm fun _ => κ) ∘L (M : _ →L[ℝ] _) := by
    ext1 ξ
    exact (N.symm_apply_eq.2 (h κ _ _ _ hκ ξ).symm).symm
  rw [h3]
  refine (isFredholm_equiv_comp h1 M N.symm).imp_right fun h4 => h4.trans (h2.trans ?_)
  simp [Real.pi_ne_zero]

/-- An injective Fredholm operator of index zero is surjective. -/
theorem surjective_of_injective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : V →L[ℝ] W} (hu : u.IsFredholm)
    (hi : u.toLinearMap.index = 0) (h : Function.Injective u) : Function.Surjective u := by
  have := hu.finite_coker
  have h1 := LinearMap.index_of_injective (f := u.toLinearMap) h
  rw [hi, eq_comm, neg_eq_zero, Nat.cast_eq_zero, Module.finrank_zero_iff,
    Submodule.Quotient.subsingleton_iff] at h1
  exact LinearMap.range_eq_top.1 h1

/-- A constant term that is not integral is invertible. -/
theorem isInvertibleEnd_const (hc : ∀ n : ℤ, c ≠ n) :
    IsInvertibleEnd fun _ => c • .id ℝ (Fin 1 → ℂ) := by
  refine ⟨continuousOn_const, ?_⟩
  have hκ : HasEndValues (fun _ => Real.pi * c) (Real.pi * c) (Real.pi * c) 0 :=
    ⟨continuous_const, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h0 : radialTerm 1 (fun _ => Real.pi * c) = endTerm fun _ => c • .id ℝ (Fin 1 → ℂ) := by
    ext1 z
    rw [radialTerm, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  obtain ⟨h1, h2⟩ := isFredholm_index_radialTerm hκ contDiff_const hc hc
  obtain ⟨M, N, h⟩ := exists_radialEquiv 1
  obtain ⟨C, hC⟩ := exists_norm_le_crOperator_const (d := 1) (p := 4) (by norm_num) (by simp)
    (fun _ => Real.pi * c) fun _ n h =>
      hc n (mul_right_cancel₀ Real.pi_ne_zero (by rw [mul_comm, h]))
  rw [h0] at h1 h2
  have h3 : Function.Injective (operator {0} (fun _ => 1) (realBoundary 1)
      (endTerm fun _ => c • .id ℝ (Fin 1 → ℂ))) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    have h4 := h _ _ _ _ hκ ξ
    rw [h0, hξ, map_zero] at h4
    have h5 := hC (M ξ)
    rw [← h4, norm_zero, mul_zero, norm_le_zero_iff] at h5
    exact M.map_eq_zero_iff.1 h5
  exact ⟨h3, surjective_of_injective h1 (h2.trans (sub_self _)) h3⟩

/-- The limits of a coefficient with end values. -/
theorem hasLimits_radialTerm (hκ : HasEndValues κ (Real.pi * a) (Real.pi * b) T) :
    HasLimits {0} (radialTerm d κ) (fun _ _ => a • .id ℝ (Fin d → ℂ))
      (fun _ => b • .id ℝ (Fin d → ℂ)) := by
  have h0 (t : ℝ) {z : ℂ} (h : κ (Real.log ‖z‖ / Real.pi) = Real.pi * t) :
      endTerm (fun _ => t • .id ℝ (Fin d → ℂ)) z = radialTerm d κ z := by
    rw [radialTerm, h, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  refine ⟨by simpa using continuousOn_radialTerm (d := d) hκ.continuous,
    fun x hx _ => ⟨continuousOn_const, ?_⟩, continuousOn_const, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hx
    have h1 := hasEnd_endTerm 0 fun _ => a • .id ℝ (Fin d → ℂ)
    simp only [sub_zero] at h1
    refine h1.congr ?_
    have h2 : Tendsto (fun z : ℂ => Real.log ‖z‖) (𝓝[upperHalf \ {0}] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.mono_left
        (nhdsWithin_mono _ fun _ h => h.2))
    filter_upwards [h2.eventually_le_atBot (-(Real.pi * T))] with z hz
    exact h0 a (hκ.left _ (by rw [div_le_iff₀ Real.pi_pos]; linarith))
  · have h1 := hasTop_endTerm (T := fun _ => b • .id ℝ (Fin d → ℂ)) continuousOn_const (b := 0)
      (by simp)
    simp only [sub_zero] at h1
    refine h1.congr ?_
    have h2 : Tendsto (fun z : ℂ => Real.log ‖z‖) (cobounded ℂ ⊓ 𝓟 upperHalf) atTop :=
      Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
    filter_upwards [h2.eventually_ge_atTop (Real.pi * T)] with z hz
    exact h0 b (hκ.right _ (by rw [le_div_iff₀ Real.pi_pos]; linarith))

/-- The indices of the constant ends differ by the number of integers between them. -/
theorem endIndex_const_sub (ha : ∀ n : ℤ, a ≠ n) (hb : ∀ n : ℤ, b ≠ n) :
    endIndex (fun _ => b • .id ℝ (Fin 1 → ℂ)) - endIndex (fun _ => a • .id ℝ (Fin 1 → ℂ)) =
      ⌊b⌋ - ⌊a⌋ := by
  have hκ := hasEndValues_ramp (Real.pi * a) (Real.pi * b) le_rfl
  have hκs : ContDiff ℝ ∞ fun t : ℝ => Real.pi * a + Real.smoothTransition ((t + 1) / 2) *
      (Real.pi * b - Real.pi * a) := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2)).mul contDiff_const)
  have h1 := (isFredholm_index_radialTerm hκ hκs ha hb).2
  have h2 := (isFredholm_index (isMarking_singleton (by simp)) (hasLimits_radialTerm (d := 1) hκ)
    (fun _ _ _ => isInvertibleEnd_const ha) (isInvertibleEnd_const hb)).2
  rw [← h1, h2, Finset.filter_true_of_mem (by simp), Finset.sum_singleton]

end ScaledHalfPlane

end
