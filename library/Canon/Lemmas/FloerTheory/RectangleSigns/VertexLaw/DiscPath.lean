/-
The orientation of a disc with an adapted frame as an orientation along the scaling.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceInverse
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PathSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported

/-!
# The orientation of a disc along the scaling

Where the frame of a representative of a disc is that of a framed pair, the identity is a gauge,
so the scaled operators join the operator to the normal form of the potential.  The orientation of
the pair is then the sign of the normal form carried along the scaling, read on the spaces of the
strip without punctures.

## Main results

* `FloerTheory.RectangleSigns.exists_discPath`: the operators and the orientation along the scaling.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured FarFloer.Signs
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- Realised operators of the strip stay realised when they are read without punctures. -/
theorem realises_spaced {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {L : Orientation.StripW d →L[ℝ] Orientation.StripE d} (h : (realisation d).Realises D L) :
    (spacedStripRealisation two_lt_four four_ne_top).Realises D
      ((stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.comp
        (L.comp (stripEquiv (d := d) (p := 4)).toContinuousLinearMap)) where
  isLinearMap := h.isLinearMap
  mapsTo := h.mapsTo
  comm u := by
    show stripTargetEquiv (L (stripEquiv ((stripEquiv (d := d) (p := 4)).symm
      ((stripRealisation two_lt_four four_ne_top).emb u)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg _ (h.comm u)
  regular w f hw := by
    obtain ⟨u, hu⟩ := h.regular (stripEquiv w) f
      ((stripTargetEquiv (d := d) (p := 4)).injective hw)
    exact ⟨u, (congrArg (stripEquiv (d := d) (p := 4)).symm hu).trans
      (ContinuousLinearEquiv.symm_apply_apply _ w)⟩

/-- The operator of bounded continuous fields, read without punctures, has their formula. -/
theorem isLeadMap_spaced {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasBoundedDeriv A strip) (hB : HasBoundedDeriv B strip) :
    IsLeadMap A B ((stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.comp
      ((TR.linOperator A B : Orientation.StripW d →L[ℝ] Orientation.StripE d).comp
        (stripEquiv (d := d) (p := 4)).toContinuousLinearMap)) := fun η => by
  obtain ⟨a, ha⟩ := hA.2 0
  obtain ⟨b, hb⟩ := hB.2 0
  simp only [norm_iteratedFDerivWithin_zero] at ha hb
  have h := TR.linOperator_ae_eq (J := A) (A := B) hA.1.continuousOn hB.1.continuousOn
    ⟨max a b, fun x hx => ⟨(ha x hx).trans (le_max_left _ _), (hb x hx).trans (le_max_right _ _)⟩⟩
    (stripEquiv η)
  filter_upwards [coeFn_stripTargetEquiv
      ((TR.linOperator A B : Orientation.StripW d →L[ℝ] Orientation.StripE d)
      (stripEquiv η)),
    ae_empty_iff.2 h, ae_empty_iff.2 (coeFn_mainPart_empty η)] with x e₁ e₂ e₃
  rw [scale_empty, one_smul, ← e₃]
  exact e₁.trans e₂

/-- Fields that agree on the strip give one operator. -/
theorem linOperator_congr {A A' B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : HasBoundedDeriv A strip) (hA' : HasBoundedDeriv A' strip)
    (hB : HasBoundedDeriv B strip) (he : EqOn A A' strip) :
    (TR.linOperator A B : Orientation.StripW d →L[ℝ] Orientation.StripE d) =
      TR.linOperator A' B := by
  refine ContinuousLinearMap.ext fun η => (stripTargetEquiv (d := d) (p := 4)).injective ?_
  refine MeasureTheory.Lp.ext ?_
  have h₁ := isLeadMap_spaced hA hB ((stripEquiv (d := d) (p := 4)).symm η)
  have h₂ := isLeadMap_spaced hA' hB ((stripEquiv (d := d) (p := 4)).symm η)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h₁ h₂
  filter_upwards [h₁, h₂, ae_mem_puncturedStrip (∅ : Finset ℝ)] with x e₁ e₂ hx
  rw [e₁, e₂, he hx.1]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The orientation of a disc along the scaling.**  With the identity as a gauge the scaled
operators run from the normal form of the potential to the operator, and an orientation along
them starts with the sign of the normal form and ends with the orientation of the pair. -/
theorem exists_discPath (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hsgn : IsModelSigns sgn) (hid : IsGauge F r x y k fun _ => 1) :
    ∃ (L₂ : ℝ → PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ]
        MeasureTheory.Lp (Fin d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ)))
      (o₂ : ℝ → StripBorder d → ℤ),
      (∀ τ ∈ Icc (0 : ℝ) 1,
        IsLeadMap (lead r (Scaling.scaledPath (fun _ _ => τ) J)) r.potential (L₂ τ) ∧
          (spacedStripRealisation two_lt_four four_ne_top).Realises (scalingOperator r J τ)
            (L₂ τ) ∧ IsFredholm (L₂ τ)) ∧
      ContinuousOn L₂ (Icc 0 1) ∧ L₂ 0 = spacedStripMap r.potential ∧
      IsPotential (F.angle x) (shiftEnd k (F.angle y)) r.potential ∧
      IsPathSign (sectionSubmodule d) (targetSubmodule d) (stripForms d) (scalingOperator r J) o₂ ∧
      (∀ g : StripBorder d, g.IsFraming (scalingOperator r J 0)
        (sectionSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)) (targetSubmodule d) (stripForms d) →
          IsModelFraming g r.potential ∧
            o₂ 0 g = sgn (F.angle x) (shiftEnd k (F.angle y)) r.potential g) ∧
      ∀ b : StripBorder d, b.IsFraming (r.operator J) (stripSections d) (stripTargets d)
        (stripForms d) → o₂ 1 b = orientationSign sgn F x y J r b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI := hJ.complex
  obtain ⟨hD, hDc⟩ := realises_scaled_family (r := fun _ => r) (J := fun _ : ℝ => J)
    (c := fun t => t) (g := fun _ : ℝ => (0 : ℝ)) (K := Icc (0 : ℝ) 1) hF isCompact_Icc
    continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) continuousOn_const
    (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr) (isContinuousFamily_const hr)
  have hpotb : HasBoundedDeriv r.potential strip :=
    hasBoundedDeriv_of_uniform (hasUniformDerivBounds_coefficients hr hJ.1).2
  have hleadb : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasBoundedDeriv (lead r (Scaling.scaledPath (fun _ _ => τ) J)) strip := fun τ hτ =>
    hasBoundedDeriv_of_uniform (hasUniformDerivBounds_coefficients hr (hJ.scaled hτ).1).1
  set L₂ := fun τ : ℝ => (stripTargetEquiv (d := d) (p := 4)).toContinuousLinearMap.comp
    ((TR.linOperator (lead r (Scaling.scaledPath (fun _ _ => τ) J)) r.potential :
      Orientation.StripW d →L[ℝ] Orientation.StripE d).comp
      (stripEquiv (d := d) (p := 4)).toContinuousLinearMap)
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1, (spacedStripRealisation two_lt_four four_ne_top).Realises
      (scalingOperator r J τ) (L₂ τ) ∧ IsFredholm (L₂ τ) := fun τ hτ =>
    ⟨realises_spaced (hD τ hτ).1,
      (isFredholm_equiv_comp (hD τ hτ).2 (stripEquiv (d := d) (p := 4))
        (stripTargetEquiv (d := d) (p := 4))).1⟩
  have hc : ContinuousOn L₂ (Icc 0 1) :=
    continuousOn_conj_equiv (stripEquiv (d := d) (p := 4)) (stripTargetEquiv (d := d) (p := 4)) hDc
  have : CompleteSpace (PuncturedSections d (isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4) :=
    completeSpace_puncturedSections two_lt_four four_ne_top
  have h0 : scalingOperator r J 0 = r.operator (complexPath d X) := scalingOperator_zero r J
  have hpe : gaugePotential r (fun _ => 1) = r.potential := funext fun p => by
    ext v : 1
    simp [gaugePotential, Ring.inverse_one]
  have hch : ∀ g : StripBorder d,
      changeBorder (fun _ => 1) (fun p => Ring.inverse ((fun _ => 1 :
        ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) p)) g = g := fun g => by
    have e : ∀ u : ℝ × ℝ → Fin d → ℂ, fieldMul (fun _ => 1) u = u := fun u => funext fun p => by
      simp
    simp only [changeBorder, Ring.inverse_one]
    rw [show ⇑(fieldMul (d := d) fun _ => 1) = id from funext e]
    rfl
  obtain ⟨o, ho, ho₀⟩ := exists_isPathSign (R := spacedStripRealisation two_lt_four four_ne_top)
    (D := scalingOperator r J) (L := L₂) (fun τ hτ => (hR τ hτ).1) (fun τ hτ => (hR τ hτ).2) hc
    (o₀ := gaugeSign sgn F r x y k fun _ => 1)
    (fun f hf => gaugeSign_eq_one_or hI hF hr hsgn hid (by rw [← h0]; exact hf))
    (fun f g hf hg => by
      rw [h0] at hf hg ⊢
      exact gaugeSign_mul_relSign hI hF hr hsgn hid hf hg)
  refine ⟨L₂, o, fun τ hτ => ⟨isLeadMap_spaced (hleadb τ hτ) hpotb, hR τ hτ⟩, hc, ?_, ?_, ho,
    fun g hg => ⟨?_, ?_⟩, fun b hb => ?_⟩
  · have he : EqOn (lead r (Scaling.scaledPath (fun _ _ => 0) J)) (fun _ => Gauge.mulI d) strip :=
      fun p hp => ContinuousLinearMap.ext fun v => by
        rw [scaledPath_zero]
        have h := hid.map_smul_I p hp v
        simp only [one_apply_eq_self] at h
        show r.coframe p (Gauge.mulI d (r.frame p v)) = Gauge.mulI d v
        rw [Gauge.mulI_apply, ← h, Gauge.mulI_apply]
        exact DFunLike.congr_fun (hr.2.1 p hp).2 _
    simp only [L₂, spacedStripMap, fieldMap,
      linOperator_congr (hleadb 0 m0) ((hleadb 0 m0).congr he.symm) hpotb he]
  · exact hpe ▸ hid.isPotential hr
  · rw [h0] at hg
    have h := hid.isModelFraming hI hF hr hg
    rwa [hch, hpe] at h
  · rw [ho₀ g hg, gaugeSign, hch, hpe]
  · obtain ⟨f, hf⟩ := hI.exists_framing hF hr
    obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
    rw [orientationSign_eq hJ hF hr hsgn hid hf hσ, ← ho₀ f (by rw [h0]; exact hf)]
    refine ho.transport 0 m0 1 (right_mem_Icc.2 zero_le_one) f b σ (by rw [h0]; exact hf)
      (by rw [hJ.scalingOperator_one]; exact hb) (transportSign_congr (fun t _ u _ => ?_) hσ)
    simp

end FloerTheory.RectangleSigns

end
