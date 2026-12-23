/-
The linearised Seiberg-Witten equations on configurations with co-closed one-form.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Poincare
import Canon.Lemmas.SeibergWitten.Compactness.AlmostMonopoles
import Canon.Lemmas.SeibergWitten.Generic.Regularity
import Canon.Lemmas.SeibergWitten.Invariance.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity
import Canon.Lemmas.SeibergWitten.Generic.Coefficients.Core
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple

/-!
# The linearised equations on co-closed configurations

On configurations with co-closed one-form the linearised Seiberg-Witten equations at a smooth
configuration are elliptic.  So solutions of class `L²_1` are smooth, and if a functional tells the
smooth solutions apart, the linearised equations bound the configurations on which it vanishes.

## Main results

* `SeibergWitten.exists_eq_smoothJet_of_linearization_eq_zero`: solutions are smooth.
* `SeibergWitten.exists_norm_le_linearization`: the bound.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.FrameHodge Manifold.SobolevEmbedding
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} (hE : finrank ℝ E = 3)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)

include hu hf

/-- Co-closed solutions of the linearised equations at a smooth configuration are smooth. -/
theorem exists_eq_smoothJet_of_linearization_eq_zero {h : Configuration he}
    (h0 : ∀ᵐ x ∂frameVolume e, tripleToPair
      (linearizationSymbol he u x (f x).1 (f x).2 (pairJetToTriple (h.1 x))) = 0)
    (hdiv : h ∈ coclosedSlice he) :
    ∃ (w : M → C₇) (hw : ContMDiff I 𝓘(ℝ, C₇) ∞ w), h = smoothJet he hw := by
  -- together with the divergence the equations are a system of Dirac type for the pair
  set L : C₇ →L[ℝ] TripleSpace := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairToTriple
  set K : TripleSpace →L[ℝ] C₇ := tripleToPair ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  have hKL : ∀ v, K (L v) = v := fun v => by simp [K, L]
  have hDL : ∀ v, doubleFunction (L v) = L v := fun v => by simp [L, doubleFunction]
  have hH : ∀ v, halveFunction (L v) = L v := fun v => by
    rw [← hDL v, halveFunction_doubleFunction, hDL]
  set Z : M → C₇ →L[ℝ] TripleSpace := fun x => halveFunction ∘L baseAt he u x ∘L pairToTriple +
    L ∘L tripleToPair ∘L linearizationCross (direction he u x) (f x) ∘L pairToTriple
  have hZ : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] TripleSpace) ∞ Z := contMDiff_clm_of_apply fun v =>
    ((halveFunction ∘L (tripleEquiv : V₈ →L[ℝ] TripleSpace)).contMDiff.comp
      (contMDiff_linearizationSymbol_zero he hu (pairToTriple v, 0))).add
        ((L ∘L tripleToPair).contMDiff.comp (((contMDiff_linearizationCross_direction he
          hu).clm_apply hf).clm_apply contMDiff_const))
  have heq : ∀ᵐ x ∂frameVolume e, x ∈ univ →
      ∑ i, frameClifford i (L ((h.1 x).2 i)) + (Z x ∘L K) (L (h.1 x).1) = 0 := by
    filter_upwards [h0, hdiv] with x h1 h2 _
    have hfun : (linearizationSymbol he u x 0 0 (pairJetToTriple (h.1 x))).2.2 = 0 := by
      simp [linearizationSymbol, linearizationFunction, h2, spinorInner, spinorSMul]
    have hsymb : linearizationSymbol he u x 0 0 (pairJetToTriple (h.1 x)) = pairToTriple
        (tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple (h.1 x)))) :=
      Prod.ext rfl (Prod.ext rfl hfun)
    have hd : ∀ i, doubleFunction (tripleEquiv ((pairJetToTriple (h.1 x)).2 i)) =
      L ((h.1 x).2 i) := fun i => hDL _
    have h3 := congrArg halveFunction
      (linearizationSymbol_eq_add he u x 0 (pairJetToTriple (h.1 x)))
    simp only [map_add, map_sum, map_zero, _root_.zero_apply, add_zero, hd,
      halveFunction_doubleFunction] at h3
    rw [linearizationSymbol_eq_add_cross, map_add] at h1
    have h4 := congrArg L h1
    rw [map_add, map_zero, ← hH (tripleToPair _)] at h4
    rw [ContinuousLinearMap.comp_apply, hKL]
    refine (add_left_comm _ (halveFunction _) _).trans ?_
    rw [← add_assoc]
    refine (congrArg (· + _) h3.symm).trans (Eq.trans ?_ h4)
    exact congrArg (fun y => halveFunction (tripleEquiv y) + _) hsymb
  obtain ⟨v, hv, hvh⟩ := FurtherProofs.PropertyP.exists_contMDiffOn_of_isWeakFrameDeriv
    inner_frameClifford frameClifford_anticomm isOpen_univ
    (hZ.clm_comp contMDiff_const).contMDiffOn (h := fun x => L (h.1 x).1)
    (g := fun i x => L ((h.1 x).2 i))
    ((L ∘L ContinuousLinearMap.fst ℝ C₇ (Fin 3 → C₇)).comp_memLp' (Lp.memLp h.1))
    (fun i => (h.2 i).clm_comp L) heq
  have hw : ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => K (v x) :=
    K.contMDiff.comp (contMDiffOn_univ.1 hv)
  refine ⟨_, hw, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [hvh, coeFn_smoothJet he hw] with x h1 h2
  obtain ⟨h3, h4⟩ := h1 trivial
  rw [h2]
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [← h3, hKL]
  · show _ = frameDeriv e i (fun x => K (v x)) x
    rw [frameDeriv_clm_apply e i K ((contMDiffOn_univ.1 hv).mdifferentiableAt (by simp)), ← h4,
      hKL]

include hE in
/-- **The linearised equations bound co-closed configurations** on which a functional vanishes that
tells apart the smooth solutions. -/
theorem exists_norm_le_linearization {D : Configuration he →L[ℝ] Lp C₇ 2 (frameVolume e)}
    (hD : ∀ h, ⇑(D h) =ᵐ[frameVolume e] fun x => tripleToPair
      (linearizationSymbol he u x (f x).1 (f x).2 (pairJetToTriple (h.1 x))))
    {π : Configuration he →L[ℝ] ℝ}
    (h0 : ∀ (w : M → C₇) (hw : ContMDiff I 𝓘(ℝ, C₇) ∞ w), smoothJet he hw ∈ coclosedSlice he →
      D (smoothJet he hw) = 0 → π (smoothJet he hw) = 0 → w = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ coclosedSlice he, π h = 0 → ‖h‖ ≤ C * ‖D h‖ := by
  have := completeSpace_frameSobolevJets (V := C₇) he
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu.1 hu.2
  obtain ⟨CE, hCE0, hCE⟩ :=
    exists_norm_le_transportLinear he he (contMDiff_direction he u hu.1 hu.2)
  -- the part of order zero
  set A : M → C₇ →L[ℝ] C₇ := fun x =>
    tripleToPair ∘L linearizationCross (direction he u x) (f x) ∘L pairToTriple
  have hA : Continuous A := continuous_const.clm_comp
    (((continuous_linearizationCross_direction he hu.1 hu.2).clm_apply hf.continuous).clm_comp
      continuous_const)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  have hle : ∀ h : Configuration he, ‖L h‖ ≤ ‖D h‖ + |B| * ‖jetValue he C₇ h‖ := fun h => by
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right
      (Lp.norm_le_mul_norm_of_ae_le_mul ?_) _)
    filter_upwards [hD h, hL h, Lp.coeFn_sub (D h) (L h), coeFn_jetValue he h] with x h1 h2 h3 h4
    rw [h3, Pi.sub_apply, h1, h2, h4, linearizationSymbol_eq_add_cross, map_add,
      add_sub_cancel_left]
    exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hB x trivial).trans (le_abs_self B)) (norm_nonneg _))
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_forall_eq_zero (isClosed_coclosedSlice he) (T := D)
    (isCompactOperator_jetValue (V := C₇) he) (π := π) (C := CE * (1 + |B|))
    (by positivity) (fun h hh => by
      have h1 := hCE h (L h) ((hL h).trans (ae_of_all _ fun x =>
        tripleToPair_linearizationSymbol_eq_transportLinear he u x _)) hh
      refine h1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCE0
      have h2 := mul_nonneg (abs_nonneg B) (norm_nonneg (D h))
      linarith [hle h]) fun h hh hDh hπ => by
      obtain ⟨w, hw, rfl⟩ := exists_eq_smoothJet_of_linearization_eq_zero hu hf (h := h) (by
        filter_upwards [hD h, (Lp.eq_zero_iff_ae_eq_zero.1 hDh)] with x h1 h2
        rw [← h1, h2]
        rfl) hh
      obtain rfl := h0 w hw hh hDh hπ
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [coeFn_smoothJet he hw, Lp.coeFn_zero (C₇ × (Fin 3 → C₇)) 2 (frameVolume e)]
        with x h1 h2
      rw [h1, show ((0 : Configuration he).1 : M → C₇ × (Fin 3 → C₇)) x = 0 from h2]
      exact Prod.ext rfl (funext fun i => DFunLike.congr_fun mfderiv_const _)
  exact ⟨C, hC0, fun h hh hπ => by simpa [hπ] using hC h hh⟩

end SeibergWitten
