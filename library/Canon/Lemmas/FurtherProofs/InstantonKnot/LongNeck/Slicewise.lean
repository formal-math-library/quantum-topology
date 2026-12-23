/-
The linearised equation and functions of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cuttable

/-!
# Problems which only depend on the slices of an end

On an end of a four-manifold let the metric not depend on the parameter and the perturbation only
depend on the slices.  Then the linearised equation commutes with functions of the time up to their
gradients.

## Main definition

* `FurtherProofs.InstantonKnot.Problem.IsSlicewise P s`: the condition, where `s` is the time.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSlicewise.norm_cutJets_sub_le`,
  `FurtherProofs.InstantonKnot.Problem.IsSlicewise.commutesWithTime`
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {s : M → ℝ} {Λ Φ : Type*}

/-- From the time `s = 0` on the metric does not change and the term only depends on the slices. -/
structure Problem.IsSlicewise (P : Problem F.theory Λ Φ) (s : M → ℝ) : Prop where
  metric_eq_one (l : Λ) {x : M} : 0 ≤ s x → (P.metric l).toFun x = 1
  term_eq (l : Λ) {A B : M → FormSpace} {x : M} : F.IsConnection A → F.IsConnection B →
    (∀ y, max 0 (s y) = max 0 (s x) → A y = B y) → P.term l A x = P.term l B x

/-- The size of the symbol of the equation. -/
def symbolBound : ℝ := ∑ k, ‖valueSymbol ℍ[ℝ] k‖

theorem symbolBound_nonneg : 0 ≤ symbolBound := by
  unfold symbolBound
  positivity

variable [BoundarylessManifold I M] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Problem F.theory Λ Φ} {z : Λ × (M → FormSpace)} {w : M → ImaginaryForm 4} {x : M} {χ : M → ℝ}

/-- The derivative of the term in the direction of a form. -/
private theorem hasDerivAt_term (hz : F.IsConnection z.2) (hw : F.imaginaryForms.IsSmooth w)
    {v : FormSpace} (h : HasDerivAt (fun σ : ℝ => P.sliceEquation z
      (σ • ((0 : Λ), fun y => toForm (w y))) x) v 0) :
    HasDerivAt (fun σ : ℝ => P.term z.1 (z.2 + σ • fun y => toForm (w y)) x)
      (v - (F.stretch (P.metric z.1)).deformation ((P.metric z.1).components z.2)
        ((P.metric z.1).components fun y => toForm (w y)) x) 0 := by
  have hb := F.isConnection_toForm hw
  generalize (fun y => toForm (w y)) = b at h hb ⊢
  set G := P.metric z.1
  set D := (F.stretch G).deformation (G.components z.2) (G.components b) x
  set Q := (1 / 2 : ℝ) • formBracket (G.components b x) (G.components b x)
  have h1 (σ : ℝ) : P.sliceEquation z (σ • ((0 : Λ), b)) x =
      F.theory.equation G z.2 x + (σ • D + σ ^ 2 • Q) + P.term z.1 (z.2 + σ • b) x := by
    have hG : G.components (σ • b) = σ • G.components b := G.components_smul b σ
    have h2 := F.equation_add_fixing (a := σ • b) G (hz.1.isSmoothAt x)
      ((hb.1.const_smul σ).isSmoothAt x)
    have h3 : (F.stretch G).forms.IsDiffAt (G.components b) x :=
      ((F.isSmoothAt_components G).2 (hb.1.isSmoothAt x)).eventually_isDiffAt.self_of_nhds
    rw [hG, QuaternionBundle.deformation_const_smul _ _ h3] at h2
    change F.theory.equation (P.metric (z.1 + σ • 0)) (z.2 + σ • b) x +
      P.term (z.1 + σ • 0) (z.2 + σ • b) x + F.theory.fixing G z.2 (σ • b) x = _
    rw [smul_zero, add_zero, add_right_comm]
    refine congrArg (· + _) (h2.trans ?_)
    rw [Pi.smul_apply, map_smul, map_smul, smul_apply, add_assoc]
    refine congrArg (fun v => _ + (σ • D + v)) ?_
    rw [smul_smul σ σ, ← sq, smul_comm]
  have h2 : HasDerivAt (fun σ : ℝ => F.theory.equation G z.2 x + (σ • D + σ ^ 2 • Q)) D 0 := by
    have h3 := (((hasDerivAt_id (0 : ℝ)).smul_const D).add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const Q)).const_add (F.theory.equation G z.2 x)
    simpa using h3
  refine (h.sub h2).congr_of_eventuallyEq (.of_forall fun σ => ?_)
  rw [Pi.sub_apply, h1, add_sub_cancel_left]

/-- **The linearised equation at the product with a function of the time.** -/
private theorem eq_smul_add (h : P.IsSlicewise s) (hz : F.IsConnection z.2)
    (hw : F.imaginaryForms.IsSmooth w) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχs : ∀ y, max 0 (s y) = max 0 (s x) → χ y = χ x)
    (hχ0 : s x < 0 → χ =ᶠ[𝓝 x] fun _ => χ x) {u v : FormSpace}
    (hu : HasDerivAt (fun σ : ℝ => P.sliceEquation z (σ • ((0 : Λ), fun y => toForm (w y))) x) u 0)
    (hv : HasDerivAt (fun σ : ℝ => P.sliceEquation z
      (σ • ((0 : Λ), fun y => toForm (χ y • w y))) x) v 0) :
    v = χ x • u + ∑ k, frameDeriv T.frame k χ x • valueSymbol ℍ[ℝ] k (toForm (w x)) := by
  have hχw : F.imaginaryForms.IsSmooth fun y => χ y • w y := .smul hχ hw
  set G := P.metric z.1
  have h1 := hasDerivAt_term hz hw hu
  have h2 := hasDerivAt_term hz hχw hv
  have h3 : (fun σ : ℝ => P.term z.1 (z.2 + σ • fun y => toForm (χ y • w y)) x) =
      fun σ => P.term z.1 (z.2 + (σ * χ x) • fun y => toForm (w y)) x := by
    funext σ
    refine h.term_eq z.1 (hz.add ((F.isConnection_toForm hχw).const_smul σ))
      (hz.add ((F.isConnection_toForm hw).const_smul _)) fun y hy => ?_
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hχs y hy, map_smul, smul_smul]
  have h4 : HasDerivAt (fun σ : ℝ => σ * χ x) (χ x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (χ x)
  rw [h3] at h2
  have h5 := h2.unique (h1.scomp_of_eq 0 h4 (zero_mul _).symm)
  have h6 := QuaternionBundle.deformation_smul (F := F.stretch G) (G.components z.2) hχ
    (a := G.components fun y => toForm (w y))
    ((F.isSmoothAt_components G).2
      ((F.isConnection_toForm hw).1.isSmoothAt x)).eventually_isDiffAt.self_of_nhds
  have h7 : (G.components fun y => toForm (χ y • w y)) =
      fun y => χ y • G.components (fun y => toForm (w y)) y := by
    rw [← G.components_smul_fun]
    simp only [map_smul]
  have h8 (k : Fin 4) : frameDeriv (T.stretch G).frame k χ x •
      valueSymbol ℍ[ℝ] k (G.components (fun y => toForm (w y)) x) =
        frameDeriv T.frame k χ x • valueSymbol ℍ[ℝ] k (toForm (w x)) := by
    rcases le_or_gt 0 (s x) with h0 | h0
    · have h9 : G.toFun x = 1 := h.metric_eq_one z.1 h0
      rw [G.components_of_eq_one _ h9, frameDeriv_stretch, h9]
      simp [Matrix.one_apply]
    · have h9 (e : Fin 4 → (x : M) → TangentSpace I x) : frameDeriv e k χ x = 0 := by
        rw [frameDeriv, (hχ0 h0).mfderiv_eq, mfderiv_const]
        rfl
      rw [h9, h9, zero_smul, zero_smul]
  rw [h7, h6, Finset.sum_congr rfl fun k _ => h8 k, smul_sub, sub_eq_iff_eq_add] at h5
  rw [h5]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **The linearised equation commutes with functions of the time** which are constant before the
end begins, up to their gradients. -/
theorem Problem.IsSlicewise.norm_cutJets_sub_le (h : P.IsSlicewise s) (hs : Continuous s)
    (hz : F.IsConnection z.2)
    {D : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hD : P.IsLinearization z D) {δ : ℝ} {p : ℝ → ℝ}
    (hp : T.IsSharedCutoff T (.refl M) δ (p ∘ s) (p ∘ s)) (hp0 : ∀ t ≤ 0, p t = p 0)
    (J : F.imaginaryForms.jets) :
    ‖(D (0, hp.cutJets F.imaginaryForms.isIdentification_refl J)).1 - hp.cutLp _ (D (0, J)).1‖ ≤
      symbolBound * δ * ‖J‖ := by
  refine MetricBundle.jets_induction
    (P := fun J => ‖(D (0, hp.cutJets F.imaginaryForms.isIdentification_refl J)).1 -
      hp.cutLp _ (D (0, J)).1‖ ≤ symbolBound * δ * ‖J‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  have hJ' := hp.isJet_cutJets F.imaginaryForms.isIdentification_refl hJ
  generalize hp.cutJets F.imaginaryForms.isIdentification_refl J = J' at hJ' ⊢
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := symbolBound * δ)
    (g := F.imaginaryForms.jetValue J) ?_).trans (mul_le_mul_of_nonneg_left
      (WithLp.norm_fst_le _ J.1) (mul_nonneg symbolBound_nonneg hp.nonneg))
  filter_upwards [Lp.coeFn_sub (D (0, J')).1 (hp.cutLp _ (D (0, J)).1),
    hp.coeFn_cutLp (D (0, J)).1, hJ.fst_ae_eq, (hD 0 J w hJ).1, (hD 0 J' _ hJ').1]
    with x h1 h2 h3 h4 h5
  have hp1 {y : M} (hy : max 0 (s y) = max 0 (s x)) : p (s y) = p (s x) := by
    have h6 (t : ℝ) : p t = p (max 0 t) := by
      rcases le_total t 0 with h0 | h0
      · rw [max_eq_left h0, hp0 t h0]
      · rw [max_eq_right h0]
    rw [h6, hy, ← h6]
  have h6 := eq_smul_add h hz hJ.isSmooth hp.contMDiff (fun y hy => hp1 hy) (fun h0 => by
    filter_upwards [(isOpen_lt hs continuous_const).mem_nhds h0] with y hy
    exact (hp0 _ (le_of_lt hy)).trans (hp0 _ h0.le).symm) h4 h5
  have h7 : toForm ((D (0, J')).1 x - p (s x) • (D (0, J)).1 x) =
      ∑ k, frameDeriv T.frame k (p ∘ s) x • valueSymbol ℍ[ℝ] k (toForm (w x)) := by
    rw [map_sub, map_smul]
    exact sub_eq_of_eq_add' h6
  have h8 (k : Fin 4) : |frameDeriv T.frame k (p ∘ s) x| ≤ δ :=
    abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => frameDeriv T.frame i (p ∘ s) x ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans (hp.sum_sq_frameDeriv_le x)) hp.nonneg
  have h9 : F.imaginaryForms.jetValue J x = w x := h3
  rw [h1, Pi.sub_apply, h2, ← toForm.norm_map, h9, symbolBound, Finset.sum_mul, Finset.sum_mul]
  refine (congrArg norm h7).trans_le (norm_sum_le_of_le _ fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm ‖_‖ δ, mul_assoc]
  refine mul_le_mul (h8 k) ((valueSymbol ℍ[ℝ] k).le_opNorm _ |>.trans_eq ?_) (norm_nonneg _)
    hp.nonneg
  rw [toForm.norm_map]

/-- **The linearised equation commutes with functions of the time** up to their gradients. -/
theorem Problem.IsSlicewise.commutesWithTime (h : P.IsSlicewise s) (hs : Continuous s)
    (hz : F.IsConnection z.2)
    {D : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hD : P.IsLinearization z D) : CommutesWithTime s D symbolBound :=
  ⟨0, fun _ _ hp hp0 J => h.norm_cutJets_sub_le hs hz hD hp hp0 J⟩

end FurtherProofs.InstantonKnot
