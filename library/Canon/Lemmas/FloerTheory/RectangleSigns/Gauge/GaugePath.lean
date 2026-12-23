/-
The sign of a gauge along a path of gauges.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Gauged
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.PushTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ScalingContinuity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy

/-!
# Paths of gauges

Gauges that depend continuously on a parameter, uniformly in the point and with their inverses and
their derivatives against the scale, act norm continuously on the sections and the right-hand
sides.  So along such a path, if the gauged structures depend continuously on the parameter and the
scaling, a framing of one operator is carried with the sign one, and the sign of the gauge is
constant.

## Main results

* `FloerTheory.RectangleSigns.IsFieldContinuous.inverse`: continuous fields of inverses.
* `FloerTheory.RectangleSigns.IsGaugePath.continuousOn_equiv`: continuous isomorphisms.
* `FloerTheory.RectangleSigns.IsGaugePath.gaugedSign_eq`: the sign is constant.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Inverses of continuous fields with bounded inverses. -/
theorem IsFieldContinuous.inverse {Z R : Type*} [TopologicalSpace Z] [NormedRing R]
    {F : Z → ℝ × ℝ → R} {K : Set Z} (hF : IsFieldContinuous F K)
    (hu : ∀ z ∈ K, ∀ x ∈ interior strip, IsUnit (F z x))
    (hb : ∀ z ∈ K, ∃ B, ∀ x ∈ interior strip, ‖Ring.inverse (F z x)‖ ≤ B) :
    IsFieldContinuous (fun z x => Ring.inverse (F z x)) K := by
  classical
  set S : Z → ℝ × ℝ → R := fun z x => if x ∈ interior strip then F z x else 1 with hS
  have hSc : IsSupContinuous S K := fun z₀ hz₀ ε hε => by
    filter_upwards [hF z₀ hz₀ ε hε] with z hz x _
    by_cases hx : x ∈ interior strip
    · simpa [hS, hx] using hz x hx
    · simpa [hS, hx] using hε.le
  have hi := IsSupContinuous.inverse hSc (fun z hz x _ => by
    by_cases hx : x ∈ interior strip
    · simpa [hS, hx] using hu z hz x hx
    · simp [hS, hx]) fun z hz => by
    obtain ⟨B, hB⟩ := hb z hz
    refine ⟨max B ‖(1 : R)‖, fun x _ => ?_⟩
    by_cases hx : x ∈ interior strip
    · simpa [hS, hx] using (hB x hx).trans (le_max_left _ _)
    · simp [hS, hx]
  intro z₀ hz₀ ε hε
  filter_upwards [hi z₀ hz₀ ε hε] with z hz x hx
  simpa [hS, hx] using hz x (interior_subset hx)

variable {d : ℕ} {H : ℝ}

/-- A path of invertible gauges that is continuous, uniformly in the point, with the derivatives
against the scale. -/
structure IsGaugePath (H : ℝ) (Γ : ℝ → ℝ × ℝ → RealLinearMaps d) : Prop where
  invertible : ∀ σ ∈ Icc (0 : ℝ) 1, IsInvertibleGauge H (Γ σ)
  value : IsFieldContinuous Γ (Icc 0 1)
  deriv : ∀ e : ℝ × ℝ, IsFieldContinuous
    (fun σ x => Punctured.scale ({0, H} : Finset ℝ) x • fderiv ℝ (Γ σ) x e) (Icc 0 1)

/-- The values of an invertible gauge and of its inverse are bounded terms. -/
theorem IsInvertibleGauge.isPuncturedTerm {G : ℝ × ℝ → RealLinearMaps d}
    (hG : IsInvertibleGauge H G) :
    Punctured.IsPuncturedTerm G ∧ Punctured.IsPuncturedTerm fun x => Ring.inverse (G x) := by
  obtain ⟨B, hB⟩ := hG.gauge.bounded
  obtain ⟨B', hB'⟩ := hG.inverse.bounded
  exact ⟨⟨hG.gauge.contDiffOn.continuousOn.mono Punctured.interior_strip_subset, B,
      fun x hx => (hB x (Punctured.interior_strip_eq_openStrip ▸ hx)).1⟩,
    hG.inverse.contDiffOn.continuousOn.mono Punctured.interior_strip_subset, B',
      fun x hx => (hB' x (Punctured.interior_strip_eq_openStrip ▸ hx)).1⟩

/-- The right-hand sides in the frame are multiplied by the inverse field. -/
theorem coe_gaugeFields_symm (hH : 1 / 5 ≤ H) {G : ℝ × ℝ → RealLinearMaps d}
    (hG : IsInvertibleGauge H G) :
    ((gaugeFields hH hG).symm : RectangleE d H →L[ℝ] RectangleE d H) =
      multiplier H fun x => Ring.inverse (G x) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_gaugeFields hH hG ((gaugeFields hH hG).symm f),
    coeFn_multiplier hG.isPuncturedTerm.2 f, Punctured.ae_mem_interior ({0, H} : Finset ℝ)]
    with x h₁ h₂ hx
  rw [(gaugeFields hH hG).apply_symm_apply] at h₁
  rw [h₂, h₁]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _
    (hG.isUnit x (Punctured.interior_strip_eq_openStrip ▸ hx))) _).symm

variable {Γ : ℝ → ℝ × ℝ → RealLinearMaps d}

/-- **The isomorphisms of a path of gauges are norm continuous.** -/
theorem IsGaugePath.continuousOn_equiv (hΓ : IsGaugePath H Γ) (hH : 1 / 5 ≤ H)
    {P : ℝ → RectangleW d hH →L[ℝ] RectangleW d hH}
    (hP : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      P σ = (gaugeSections hH (hΓ.invertible σ hσ) : RectangleW d hH →L[ℝ] RectangleW d hH))
    {Q : ℝ → RectangleE d H →L[ℝ] RectangleE d H}
    (hQ : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      Q σ = ((gaugeFields hH (hΓ.invertible σ hσ)).symm :
        RectangleE d H →L[ℝ] RectangleE d H)) :
    ContinuousOn P (Icc 0 1) ∧ ContinuousOn Q (Icc 0 1) := by
  refine ⟨fun σ₀ hσ₀ => ?_, ?_⟩
  · refine (Metric.tendsto_nhds (α := RectangleW d hH →L[ℝ] RectangleW d hH)).2 fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin, hΓ.value σ₀ hσ₀ (ε / 4) (by positivity),
      hΓ.deriv (1, 0) σ₀ hσ₀ (ε / 4) (by positivity),
      hΓ.deriv (0, 1) σ₀ hσ₀ (ε / 4) (by positivity)] with σ hσ h0 h1 h2
    refine lt_of_le_of_lt ((dist_eq_norm (P σ) (P σ₀)).trans_le
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ ε / 2) fun η => ?_))
      (half_lt_self hε)
    show ‖((P σ η - P σ₀ η : RectangleW d hH) :
      Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))‖ ≤ _
    rw [Submodule.coe_sub]
    refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
      Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))) ?_
    rw [hP σ hσ, hP σ₀ hσ₀]
    filter_upwards [Lp.coeFn_sub (gaugeSections hH (hΓ.invertible σ hσ) η :
        Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))
        (gaugeSections hH (hΓ.invertible σ₀ hσ₀) η :
        Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))),
      coeFn_gaugeSections hH (hΓ.invertible σ hσ) η,
      coeFn_gaugeSections hH (hΓ.invertible σ₀ hσ₀) η,
      Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ hx
    refine (congrArg norm h₁).trans_le ?_
    simp only [Pi.sub_apply, h₂, h₃, Punctured.gaugeField, CR.gaugeJet_apply, Prod.mk_sub_mk]
    set q := (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) x
    have hq1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have hq2 : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
    have hq3 : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
    have hap : ∀ {L : RealLinearMaps d} {v : Fin d → ℂ}, ‖L‖ ≤ ε / 4 → ‖v‖ ≤ ‖q‖ →
        ‖L v‖ ≤ ε / 4 * ‖q‖ := fun hL hv =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hL hv (norm_nonneg _) (by positivity))
    have hsum : ε / 4 * ‖q‖ + ε / 4 * ‖q‖ = ε / 2 * ‖q‖ := by ring
    refine max_le ?_ (max_le ?_ ?_)
    · rw [← sub_apply]
      exact (hap (h0 x hx) hq1).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q))
    · rw [add_sub_add_comm, ← sub_apply, ← sub_apply]
      exact (norm_add_le _ _).trans
        ((add_le_add (hap (h0 x hx) hq2) (hap (h1 x hx) hq1)).trans_eq hsum)
    · dsimp only
      rw [add_sub_add_comm, ← sub_apply, ← sub_apply]
      exact (norm_add_le _ _).trans
        ((add_le_add (hap (h0 x hx) hq3) (hap (h2 x hx) hq1)).trans_eq hsum)
  · refine ((IsFieldContinuous.inverse hΓ.value (fun σ hσ x hx => (hΓ.invertible σ hσ).isUnit x
      (Punctured.interior_strip_eq_openStrip ▸ hx))
      fun σ hσ => (hΓ.invertible σ hσ).isPuncturedTerm.2.bounded).continuousOn_multiplier
      fun σ hσ => (hΓ.invertible σ hσ).isPuncturedTerm.2).congr fun σ hσ => ?_
    rw [hQ σ hσ, coe_gaugeFields_symm]

/-- The move without displacement keeps an operator. -/
theorem moveOperator_refl (hH : 1 / 5 ≤ H) (D : RectangleW d hH →L[ℝ] RectangleE d H) :
    moveOperator (IsHeightMove.refl H) hH hH D = D := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [moveOperator_apply, coe_moveFields, moveTarget_eq_self _ fun _ => rfl]
  refine congrArg D ((moveSections (IsHeightMove.refl H) hH hH).injective ?_)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Subtype.ext
    ((coe_moveSections _ _ _ ξ).trans (moveJets_eq_self _ (fun _ => rfl) _)).symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {J : RectangleFields S d} {hH : 1 / 5 ≤ H} {φ : Fin 4 → Fin d → ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {f : ℝ × ℝ → Fin d → ℂ}
  {s : (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ}

/-- **The sign is constant along a path of gauges.** -/
theorem IsGaugePath.gaugedSign_eq (hΓ : IsGaugePath H Γ) (hs : IsRectangleModelSign hH φ s)
    (hφ : IsGenericEnds φ)
    (hK : ∀ σ ∈ Icc (0 : ℝ) 1, Punctured.IsFramedStrip ({0, H} : Finset ℝ)
      (gaugedStructure J H Φ f (Γ σ)) (gaugedTerm J H Φ f (Γ σ)) (φ 3) (φ 0) (cornerEnds H φ))
    (hA : IsFieldContinuous (fun (z : ℝ × ℝ) x => gaugedStructure J H Φ f (Γ z.1) (z.2, x))
      (Icc 0 1 ×ˢ Icc 0 1))
    {D : RectangleW d hH →L[ℝ] RectangleE d H}
    (hD : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), gaugeOperator hH (hΓ.invertible σ hσ) D =
      rectangleFramedMap hH (gaugedStructure J H Φ f (Γ σ)) (gaugedTerm J H Φ f (Γ σ)) 1)
    {b : RectangleBorder d hH} (hb : IsRectangleFraming b D) :
    gaugedSign J hH s Φ f (hΓ.invertible 1 (right_mem_Icc.2 zero_le_one)) b =
      gaugedSign J hH s Φ f (hΓ.invertible 0 (left_mem_Icc.2 zero_le_one)) b := by
  classical
  set K := fun σ => gaugedStructure J H Φ f (Γ σ)
  set B := fun σ => gaugedTerm J H Φ f (Γ σ)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set P : ℝ → RectangleW d hH ≃L[ℝ] RectangleW d hH := fun σ =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then (gaugeSections hH (hΓ.invertible σ hσ)).symm
    else ContinuousLinearEquiv.refl ℝ _ with hPdef
  set Q : ℝ → RectangleE d H ≃L[ℝ] RectangleE d H := fun σ =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then (gaugeFields hH (hΓ.invertible σ hσ)).symm
    else ContinuousLinearEquiv.refl ℝ _ with hQdef
  have hPσ : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), P σ = (gaugeSections hH (hΓ.invertible σ hσ)).symm :=
    fun σ hσ => dif_pos hσ
  have hQσ : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), Q σ = (gaugeFields hH (hΓ.invertible σ hσ)).symm :=
    fun σ hσ => dif_pos hσ
  obtain ⟨hPc, hQc⟩ := hΓ.continuousOn_equiv hH
    (P := fun σ => ((P σ).symm : RectangleW d hH →L[ℝ] RectangleW d hH))
    (fun σ hσ => by rw [hPσ σ hσ]; rfl)
    (Q := fun σ => (Q σ : RectangleE d H →L[ℝ] RectangleE d H))
    fun σ hσ => by rw [hQσ σ hσ]
  have hconj : ∀ σ ∈ Icc (0 : ℝ) 1,
      conjOperator (P σ) (Q σ) D = rectangleFramedMap hH (K σ) (B σ) 1 := fun σ hσ => by
    rw [← hD σ hσ, hPσ σ hσ, hQσ σ hσ]
    rfl
  have hpush : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      conjBorder (P σ) (Q σ) b = gaugeBorder hH (hΓ.invertible σ hσ) b := fun σ hσ => by
    rw [hPσ σ hσ, hQσ σ hσ]
    rfl
  have hF : IsFredholm D := by
    have h := (isFredholm_index_rectangleFramedMap (hK 0 h0) hφ hH h1).1
    rw [← hconj 0 h0] at h
    have e : D = ((Q 0).symm : RectangleE d H →L[ℝ] RectangleE d H) ∘L
        conjOperator (P 0) (Q 0) D ∘L (P 0 : RectangleW d hH →L[ℝ] RectangleW d hH) := by
      refine ContinuousLinearMap.ext fun u => ?_
      simp [conjOperator]
    rw [e]
    exact (FloerAnalysis.isFredholm_equiv_comp h (P 0) (Q 0).symm).1
  have hσ : IsBanachTransport (fun σ => rectangleFramedMap hH (K σ) (B σ) 1)
      (conjBorder (P 0) (Q 0) b) (conjBorder (P 1) (Q 1) b) 1 :=
    transportSign_congr (fun σ hσ u _ => by simp only [hconj σ hσ])
      (transportSign_push_const hPc hQc hF hb)
  have hsq : ContinuousOn (fun z : ℝ × ℝ => rectangleFramedMap hH (K z.1) (B z.1) z.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine continuousOn_moved_square (H := fun _ => H) hH (fun _ _ => hH) (g := fun _ => id)
      (fun _ _ => IsHeightMove.refl H) hK ?_ hA (fun z _ _ => (moveOperator_refl hH _).symm) ?_
    · exact IsFieldContinuous.const _
    · exact (hQc.clm_comp (continuousOn_const.clm_comp hPc)).congr fun σ hσ => (hconj σ hσ).symm
  have key := rectangleFramedSign_transport hφ hs hK hsq
    (f := conjBorder (P 0) (Q 0) b) (g := conjBorder (P 1) (Q 1) b)
    ((hconj 0 h0).symm ▸ (isFraming_conjBorder (P 0) (Q 0)).2 hb)
    ((hconj 1 h1).symm ▸ (isFraming_conjBorder (P 1) (Q 1)).2 hb) hσ
  rw [one_mul, hpush 0 h0, hpush 1 h1] at key
  exact key

end FloerTheory.RectangleSigns

end
