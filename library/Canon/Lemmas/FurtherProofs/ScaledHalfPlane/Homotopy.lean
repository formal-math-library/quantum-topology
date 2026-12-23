/-
The index of an end along a path of invertible terms.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Excision

/-!
# Homotopies of invertible ends

The operators depend continuously on their terms, so that the index of an end does not change along
a path of invertible terms.

## Main results

* `ScaledHalfPlane.norm_operator_sub_le`: operators with terms near each other.
* `ScaledHalfPlane.endIndex_eq_of_homotopy`: the index is constant along paths.
* `ScaledHalfPlane.IsInvertibleEnd.exists_near`: ends near an invertible one.
-/

open MeasureTheory Set Topology
open scoped ENNReal
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C ε : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}
  {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- Operators with terms that are near each other at the scale. -/
theorem norm_operator_sub_le (hX : IsMarking X) (hw : IsWeight X C w) (hB : IsTerm X B)
    (hB' : IsTerm X B') (hε : 0 ≤ ε) (h : ∀ z ∈ upperHalf \ X, scale X z * ‖B z - B' z‖ ≤ ε) :
    ‖operator X w F B - operator X w F B'‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun ξ => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (operator X w F B ξ) (operator X w F B' ξ),
    (ae_area_iff hX hw).2 (hB.operator_ae_eq hX hw ξ),
    (ae_area_iff hX hw).2 (hB'.operator_ae_eq hX hw ξ), ae_mem_area X w] with z h₁ h₂ h₃ hz
  have h₄ : symbol X B z (ξ.1 z) - symbol X B' z (ξ.1 z) =
      scale X z • (B z - B' z) (ξ.1 z).1 := by
    simp [symbol, smul_sub]
  rw [sub_apply, h₁, Pi.sub_apply, h₂, h₃, h₄, norm_smul, Real.norm_of_nonneg (scale_nonneg X z)]
  calc scale X z * ‖(B z - B' z) (ξ.1 z).1‖
      ≤ scale X z * (‖B z - B' z‖ * ‖(ξ.1 z).1‖) := by
        gcongr
        exacts [scale_nonneg X z, (B z - B' z).le_opNorm _]
    _ = scale X z * ‖B z - B' z‖ * ‖(ξ.1 z).1‖ := (mul_assoc _ _ _).symm
    _ ≤ ε * ‖ξ.1 z‖ := mul_le_mul (h z hz) (norm_fst_le _) (norm_nonneg _) hε

/-- The index is constant along paths of Fredholm operators. -/
theorem index_eq_of_path {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {u : ℝ → V →L[ℝ] W}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, (u s).IsFredholm) (hc : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, dist s t < δ → ‖u s - u t‖ ≤ ε) :
    (u 0).toLinearMap.index = (u 1).toLinearMap.index := by
  have h1 : Continuous fun s : Icc (0 : ℝ) 1 => u s := Metric.continuous_iff.2 fun s ε hε => by
    obtain ⟨δ, hδ, h⟩ := hc _ (half_pos hε)
    exact ⟨δ, hδ, fun t ht => ((dist_eq_norm _ _).trans_le (h t t.2 s s.2 ht)).trans_lt
      (half_lt_self hε)⟩
  have h2 : IsLocallyConstant fun s : Icc (0 : ℝ) 1 => (u s).toLinearMap.index :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      ((h1.tendsto s).eventually (eventually_isFredholm_index_eq (hu s s.2))).mono fun t ht => ht.2
  exact h2.apply_eq_of_preconnectedSpace 0 1

/-- **The index is constant along paths** of invertible terms. -/
theorem endIndex_eq_of_homotopy {T : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hT : ContinuousOn (fun x : ℝ × ℝ => T x.1 x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsInvertibleEnd (T s)) : endIndex (T 0) = endIndex (T 1) := by
  have hI : IsMarking {-Complex.I} := isMarking_singleton (by simp)
  refine index_eq_of_path (u := fun s => operator {-Complex.I} (fun _ => 1) (realBoundary d)
    fun z => Real.smoothTransition (‖z‖ - 1) • endTerm (T s) z) (fun s hs =>
      (isFredholm_index hI (hasLimits_endIndex (h s hs).1) (fun a ha ha' => ?_) (h s hs)).1)
    fun ε hε => ?_
  · rw [Finset.mem_singleton.1 ha] at ha'
    norm_num at ha'
  obtain ⟨δ, hδ, hTδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hT) (ε / 2)
    (half_pos hε)
  refine ⟨δ, hδ, fun s hs t ht hst => norm_operator_sub_le hI isWeight_one
    ((hasLimits_endIndex (h s hs).1).isTerm hI) ((hasLimits_endIndex (h t ht).1).isTerm hI)
    hε.le fun z hz => ?_⟩
  have h1 : ‖T s z.arg - T t z.arg‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    refine (hTδ (s, z.arg) ⟨hs, arg_mem_Icc hz.1⟩ (t, z.arg) ⟨ht, arg_mem_Icc hz.1⟩ ?_).le
    rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  have h2 : ‖endTerm (T s) z - endTerm (T t) z‖ = ‖z‖⁻¹ * ‖T s z.arg - T t z.arg‖ := by
    rw [endTerm, endTerm, ← smul_sub ((starRingEnd ℂ) z)⁻¹ (T s z.arg) (T t z.arg), norm_smul,
      norm_inv, RCLike.norm_conj]
  rw [← smul_sub (Real.smoothTransition (‖z‖ - 1)) (endTerm (T s) z) (endTerm (T t) z), norm_smul,
    h2, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  obtain h3 | h3 := le_or_gt ‖z‖ 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]
    exact hε.le
  · have h4 : scale {-Complex.I} z ≤ 2 * ‖z‖ := by
      have h5 := norm_sub_le z (-Complex.I)
      rw [norm_neg, Complex.norm_I] at h5
      have h6 := scale_le (Finset.mem_singleton_self (-Complex.I)) (z := z) fun h =>
        hz.2 (by simp [h])
      linarith
    calc scale {-Complex.I} z * (Real.smoothTransition (‖z‖ - 1) *
          (‖z‖⁻¹ * ‖T s z.arg - T t z.arg‖)) ≤ 2 * ‖z‖ * (1 * (‖z‖⁻¹ * (ε / 2))) := by
          gcongr
          exacts [mul_nonneg (Real.smoothTransition.nonneg _) (by positivity),
            Real.smoothTransition.le_one _]
      _ = ε := by field_simp

/-- Operators near a bijective one are bijective. -/
theorem exists_bijective_of_norm_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {u : V →L[ℝ] W}
    (hu : Function.Bijective u) :
    ∃ ε > 0, ∀ u' : V →L[ℝ] W, ‖u' - u‖ ≤ ε → Function.Bijective u' := by
  let e := ContinuousLinearEquiv.ofBijective u (LinearMap.ker_eq_bot.2 hu.1)
    (LinearMap.range_eq_top.2 hu.2)
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ContinuousLinearEquiv.nhds e)
  refine ⟨ε, hε, fun u' hu' => ?_⟩
  obtain ⟨e', rfl⟩ := h (mem_closedBall_iff_norm.2 hu')
  exact e'.bijective

variable {T : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- Ends near an invertible one are invertible and have its index. -/
theorem IsInvertibleEnd.exists_near (hT : IsInvertibleEnd T) : ∃ ε > 0,
    ∀ T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContinuousOn T' (Icc 0 Real.pi) →
      (∀ θ ∈ Icc 0 Real.pi, ‖T' θ - T θ‖ ≤ ε) → IsInvertibleEnd T' ∧ endIndex T' = endIndex T := by
  have h0 : IsMarking {0} := isMarking_singleton le_rfl
  have ht {S : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hS : ContinuousOn S (Icc 0 Real.pi)) :
      IsTerm {0} (endTerm S) := by
    simpa using (hasLimits_endTerm hS (a := 0) le_rfl).isTerm h0
  obtain ⟨ε, hε, h⟩ := exists_bijective_of_norm_sub_le hT.2
  have h1 (T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (hT' : ContinuousOn T' (Icc 0 Real.pi))
      (hd : ∀ θ ∈ Icc 0 Real.pi, ‖T' θ - T θ‖ ≤ ε) : IsInvertibleEnd T' := by
    refine ⟨hT', h _ (norm_operator_sub_le h0 isWeight_one (ht hT') (ht hT.1) hε.le fun z hz => ?_)⟩
    rw [endTerm, endTerm, ← smul_sub ((starRingEnd ℂ) z)⁻¹ (T' z.arg) (T z.arg), norm_smul,
      norm_inv, RCLike.norm_conj, ← mul_assoc]
    have h2 := scale_le (Finset.mem_singleton_self (0 : ℂ)) (z := z) fun h => hz.2 (by simp [h])
    have h3 : scale {0} z * ‖z‖⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by simpa using h2) (norm_nonneg z)
    exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans (hd _ (arg_mem_Icc hz.1))
  refine ⟨ε, hε, fun T' hT' hd => ⟨h1 T' hT' hd, ?_⟩⟩
  have h2 : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi) (Icc 0 Real.pi) := fun x hx => hx.2
  have h3 := endIndex_eq_of_homotopy (T := fun s θ => T θ + s • (T' θ - T θ))
    ((hT.1.comp continuousOn_snd h2).add (continuousOn_fst.smul
      ((hT'.comp continuousOn_snd h2).sub (hT.1.comp continuousOn_snd h2)))) fun s hs =>
    h1 _ (hT.1.add ((hT'.sub hT.1).const_smul s)) fun θ hθ => by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hd θ hθ)
  have h4 : (fun θ => T θ + (0 : ℝ) • (T' θ - T θ)) = T := funext fun θ => by
    rw [zero_smul ℝ (T' θ - T θ), add_zero]
  simpa [h4] using h3.symm

end ScaledHalfPlane

end
