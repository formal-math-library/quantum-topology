/-
The gradients of phase functions, and phase functions as expressions in smoothing operators.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Expression
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OfficialNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseFunction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SmoothingTranspose

/-!
# Gradients of phase functions

The second map of a phase function is its gradient, and takes smooth families of pairs to smooth
families.  Phase functions and their gradients are expressions in smoothing operators.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.isGradientOf`
* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_expression`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Smooth functions of smooth families are smooth families. -/
theorem IsSmoothFunctionFamily.comp_contDiff {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {φ : V → V'}
    (hφ : ContDiff ℝ ∞ φ) {u : P → Y → V} (hu : IsSmoothFunctionFamily u) :
    IsSmoothFunctionFamily fun p y => φ (u p y) :=
  hφ.contMDiff.comp hu

namespace IsPhaseFunction

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {c : L → MonopoleFloer.Field Y → ℝ} {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
include he

/-- The gradients of phase functions take smooth families to smooth families. -/
theorem isSmoothFamily [FiniteDimensional ℝ P] (hc : IsPhaseFunction e c G) (s : L)
    {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFamily fun p => G s (z p) := by
  have hz₁ : IsSmoothFunctionFamily fun p => (z p).1 := hz.1
  have hz₂ : IsSmoothFunctionFamily fun p => (z p).2 := hz.2
  induction hc with
  | const _ => exact ⟨contMDiff_const, contMDiff_const⟩
  | form hν =>
    exact ⟨((4 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      ((hν.contMDiff s).comp contMDiff_snd), contMDiff_const⟩
  | affine hA hB _ hφ hU hβ =>
    have h1 := hA.isSmoothFunctionFamily he hz₁
    have h2 := ((isSmoothFunctionFamily_const (P := P) (hU.contMDiff s)).inner hz₂).add
      (isSmoothFunctionFamily_const (hβ.contMDiff s))
    refine ⟨contMDiff_pi_space.2 fun k => ((4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp
      ((hB k).isSmoothFunctionFamily he ((h1.comp_contDiff hφ.deriv.contDiff).smul h2)),
      (h1.comp_contDiff hφ.contDiff).smul (isSmoothFunctionFamily_const (hU.contMDiff s))⟩
  | add _ _ ihc ihc' => exact ⟨ihc.1.add ihc'.1, ihc.2.add ihc'.2⟩
  | congr _ h ih => simpa only [(h s _ ⟨hz₁.contMDiff _, hz₂.contMDiff _⟩).2] using ih

theorem isSmoothField (hc : IsPhaseFunction e c G) (s : L) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : IsSmoothField (G s x) := by
  have h := hc.isSmoothFamily he s (isSmoothFamily_const (P := ℝ) hx)
  exact ⟨IsSmoothFunctionFamily.contMDiff (u := fun _ : ℝ => (G s x).1) h.1 0,
    IsSmoothFunctionFamily.contMDiff (u := fun _ : ℝ => (G s x).2) h.2 0⟩

/-- **The gradients of phase functions.** -/
theorem isGradientOf (hc : IsPhaseFunction e c G) (s : L) : IsGradientOf e (c s) (G s) := by
  intro x h hx hh
  induction hc with
  | const _ => simpa [fieldInner] using hasDerivAt_const (0 : ℝ) _
  | @form ν hν =>
    refine (hasDerivAt_integral he (f := fun p => ∑ k, (x + p.1 • h).1 p.2 k * ν s p.2 k)
      ?_ 0).congr_deriv (integral_congr_ae (ae_of_all _ fun y => ?_))
    · exact contMDiff_finsetSum fun k _ => (contMDiff_pi_space.1
        (isSmoothFamily_add_smul hx hh).1 k).mul
          ((contMDiff_pi_space.1 (hν.contMDiff s) k).comp contMDiff_snd)
    · have h1 : HasDerivAt (fun r : ℝ => ∑ k, (x.1 y k + r * h.1 y k) * ν s y k)
          (∑ k, h.1 y k * ν s y k) 0 := HasDerivAt.fun_sum fun k _ => by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (h.1 y k)).const_add (x.1 y k)).mul_const
          (ν s y k)
      refine h1.deriv.trans ?_
      simp only [Pi.zero_apply, inner_zero_left, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  | @affine A B φ U β hA hB hAB hφ hU hβ =>
    obtain ⟨g, hg⟩ : ∃ g : Y → ℝ, g = fun y => ⟪U s y, x.2 y⟫ + β s y := ⟨_, rfl⟩
    have hgs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g :=
      hg ▸ ((hU.inner (isSmoothFunctionFamily_const hx.2)).add hβ).contMDiff s
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => deriv φ (A x.1 y) * g y :=
      (hφ.deriv.contDiff.contMDiff.comp (hA.contMDiff he hx.1)).mul hgs
    have h2 : Continuous fun y => φ (A x.1 y) * ⟪U s y, h.2 y⟫ :=
      (hφ.contDiff.continuous.comp (hA.contMDiff he hx.1).continuous).mul
        ((hU.contMDiff s).continuous.inner hh.2.continuous)
    have h3 (y : Y) : HasDerivAt (fun r : ℝ => φ (A (x + r • h).1 y) * (⟪U s y, (x + r • h).2 y⟫ +
        β s y)) (A h.1 y * (deriv φ (A x.1 y) * g y) + φ (A x.1 y) * ⟪U s y, h.2 y⟫) 0 := by
      have h4 : (fun r : ℝ => φ (A (x + r • h).1 y) * (⟪U s y, (x + r • h).2 y⟫ + β s y)) =
          fun r => φ (A x.1 y + r * A h.1 y) * (g y + r * ⟪U s y, h.2 y⟫) := by
        funext r
        have h5 : A (x + r • h).1 y = A x.1 y + r * A h.1 y :=
          congrFun (hA.map_add_smul he hx.1 hh.1 r) y
        rw [h5, hg, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_right,
          inner_smul_right]
        ring
      rw [h4]
      have h5 (a b : ℝ) : HasDerivAt (fun r : ℝ => a + r * b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
      have h6 := ((hφ.contDiff.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
        (h5 (A x.1 y) (A h.1 y))).mul (h5 (g y) ⟪U s y, h.2 y⟫)
      simp only [zero_mul, add_zero, Function.comp_apply] at h6
      refine h6.congr_deriv ?_
      ring
    refine (hasDerivAt_integral he (f := fun p => φ (A (x + p.1 • h).1 p.2) *
      (⟪U s p.2, (x + p.1 • h).2 p.2⟫ + β s p.2)) ?_ 0).congr_deriv ?_
    · have h4 := isSmoothFamily_add_smul hx hh
      have h5 := hA.isSmoothFunctionFamily he (u := fun r : ℝ => (x + r • h).1) h4.1
      have h6 : IsSmoothFunctionFamily fun r : ℝ => (x + r • h).2 := h4.2
      exact (h5.comp_contDiff hφ.contDiff).smul
        (((isSmoothFunctionFamily_const (hU.contMDiff s)).inner h6).add
          (isSmoothFunctionFamily_const (hβ.contMDiff s)))
    · have h4 : Continuous fun y => ∑ k, h.1 y k * B k (fun y => deriv φ (A x.1 y) * g y) y :=
        continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hh.1.continuous).mul
          ((hB k).contMDiff he h1).continuous
      have h5 : Continuous fun y => A h.1 y * (deriv φ (A x.1 y) * g y) :=
        (hA.contMDiff he hh.1).continuous.mul h1.continuous
      simp only [(h3 _).deriv]
      rw [integral_add (integrable_frameVolume he h5) (integrable_frameVolume he h2),
        hAB _ _ hh.1 h1, ← integral_add (integrable_frameVolume he h4)
          (integrable_frameVolume he h2)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [inner_smul_left, RCLike.conj_to_real, Finset.mul_sum, hg]
      rw [add_comm]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  | add hc hc' ihc ihc' =>
    rw [fieldInner_add_left he (hc.isSmoothField he s hx) (hc'.isSmoothField he s hx) hh]
    exact ihc.add ihc'
  | congr _ h' ih =>
    rw [(h' s x hx).2]
    exact ih.congr_of_eventuallyEq (.of_forall fun r => (h' s _ (isSmoothField_add_smul hx hh r)).1)

/-- **Phase functions and their gradients are expressions** in smoothing operators. -/
theorem exists_expression [Nonempty Y] (hc : IsPhaseFunction e c G) :
    ∃ F F' : L → (ℕ → Y → FieldValue) → Y → FieldValue, IsExpression e ∅ F ∧ IsExpression e ∅ F' ∧
      ∀ s x, IsSmoothField x → c s x = ∫ y, (F s (fun _ => fieldFunction x) y).1 0 ∂frameVolume e ∧
        fieldFunction (G s x) = F' s fun _ => fieldFunction x := by
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → FieldValue, ∀ k, w k = (Pi.single k 1, 0) := ⟨_, fun _ => rfl⟩
  have hc₁ {u : L → Y → ℝ} (hu : IsSmoothFunctionFamily u) (k : Fin 3) :
      IsSmoothFunctionFamily fun s y => u s y • w k :=
    hu.smul (u := fun _ _ => w k) contMDiff_const
  induction hc with
  | @const r hr =>
    have := isOpenPosMeasure_frameVolume he
    have := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
    have h1 : (frameVolume e).real univ ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨(isOpen_univ.measure_pos _ univ_nonempty).ne', measure_ne_top _ _⟩
    refine ⟨_, _, .const (hc₁ (u := fun s _ => r s / (frameVolume e).real univ)
      ((hr.div_const _).contMDiff.comp contMDiff_fst) 0), .zero _, fun s x _ => ⟨?_, rfl⟩⟩
    simp [hw, mul_div_cancel₀ _ h1]
  | @form ν hν =>
    let B : (Fin 3 → ℝ) →ₗ[ℝ] FieldValue →ₗ[ℝ] FieldValue := LinearMap.mk₂ ℝ
      (fun ν v => (∑ k, v.1 k * ν k) • w 0)
      (fun _ _ _ => by simp [mul_add, add_smul, Finset.sum_add_distrib])
      (fun _ _ _ => by simp [smul_smul, Finset.mul_sum, mul_left_comm])
      (fun _ _ _ => by simp [add_mul, add_smul, Finset.sum_add_distrib])
      (fun _ _ _ => by simp [smul_smul, Finset.mul_sum, mul_assoc])
    refine ⟨_, _, .clm (hν.clm_comp B.toContinuousBilinearMap) .base,
      .const (hν.clm_comp ((4 : ℝ) • ContinuousLinearMap.inl ℝ (Fin 3 → ℝ) ℍ[ℝ])),
      fun s x _ => ⟨?_, funext fun y => Prod.ext rfl (smul_zero (4 : ℝ)).symm⟩⟩
    simp [B, hw, fieldFunction]
  | @affine A B φ U β hA hB hAB hφ hU hβ =>
    let D : ℍ[ℝ] →ₗ[ℝ] FieldValue →ₗ[ℝ] FieldValue := LinearMap.mk₂ ℝ
      (fun u v => ⟪u, v.2⟫ • w 0)
      (fun _ _ _ => by simp [inner_add_left, add_smul])
      (fun _ _ _ => by simp [smul_smul, inner_smul_left])
      (fun _ _ _ => by simp [inner_add_right, add_smul])
      (fun _ _ _ => by simp [smul_smul, inner_smul_right])
    have hG := (IsExpression.base (e := e).clm (hU.clm_comp D.toContinuousBilinearMap)).add
      (.const (hc₁ hβ 0))
    have hA' := hA.comp_clm (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ])
    have hE (k : Fin 3) := IsExpression.smul ((hB k).comp_clm ((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]))) (Finset.disjoint_empty_left _)
      (IsExpression.base.comp hA' hφ.deriv hG)
      (.const (v := fun (_ : L) _ => (4 : ℝ) • w k) contMDiff_const)
    simp only [Finset.union_empty] at hE
    refine ⟨_, _, IsExpression.base.comp hA' hφ hG, (((hE 0).add (hE 1)).add (hE 2)).add
      (IsExpression.base.comp hA' hφ (.const (hU.clm_comp (.inr ℝ (Fin 3 → ℝ) ℍ[ℝ])))),
      fun s x _ => ⟨?_, funext fun y => Prod.ext ?_ ?_⟩⟩
    · simp [D, hw, fieldFunction, mul_add]
    · funext k
      fin_cases k <;> simp [D, hw, fieldFunction, mul_add, mul_comm (4 : ℝ)]
    · simp [D, hw, fieldFunction]
  | @add c c' G G' hc hc' ihc ihc' =>
    obtain ⟨F₁, F₁', hF₁, hF₁', h₁⟩ := ihc
    obtain ⟨F₂, F₂', hF₂, hF₂', h₂⟩ := ihc'
    have hi {F : L → (ℕ → Y → FieldValue) → Y → FieldValue} (hF : IsExpression e ∅ F) (s : L)
        {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
        Integrable (fun y => (F s (fun _ => fieldFunction x) y).1 0) (frameVolume e) :=
      integrable_frameVolume he ((continuous_apply 0).comp (continuous_fst.comp
        ((hF.isSmoothFunctionFamily he (P := ℝ) (contDiff_const (c := s)) fun _ =>
          isSmoothFunctionFamily_const (hx.1.prodMk_space hx.2)).contMDiff 0).continuous))
    refine ⟨_, _, hF₁.add hF₂, hF₁'.add hF₂', fun s x hx => ⟨?_, ?_⟩⟩
    · exact (congrArg₂ (· + ·) (h₁ s x hx).1 (h₂ s x hx).1).trans
        (integral_add (hi hF₁ s hx) (hi hF₂ s hx)).symm
    · exact congrArg₂ (fun a b y => a y + b y) (h₁ s x hx).2 (h₂ s x hx).2
  | congr _ h' ih =>
    obtain ⟨F, F', hF, hF', h⟩ := ih
    exact ⟨F, F', hF, hF', fun s x hx => by rw [(h' s x hx).1, (h' s x hx).2]; exact h s x hx⟩

end IsPhaseFunction

end FurtherProofs.MonopoleKnot
