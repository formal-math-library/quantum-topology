/-
The linearisation at a section in the frame of a gauge and the laws of its sign.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedLinearisation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedParameter
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEquationDerivative

/-!
# The linearisation in a gauge

Along a section of class `C¹` an invertible gauge turns the linearisation at a fixed height into
the operator at the parameter one of the scaling of the gauged structures and term.  So where
these form a framed strip with generic ends, the sign of the gauge is a sign of framings of the
linearisation, multiplicative under relative signs.

## Main results

* `FloerTheory.RectangleSigns.gaugeOperator_sliceLinearization`: the linearisation in the frame.
* `FloerTheory.RectangleSigns.gaugedSign_eq_one_or`, `FloerTheory.RectangleSigns.gaugedSign_mul_relSign`:
  the laws.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {J : RectangleFields S d} {H : ℝ} {hH : 1 / 5 ≤ H}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {ρ R : ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} {ξ : RectangleW d hH}
  {G : ℝ × ℝ → RealLinearMaps d} {φ : Fin 4 → Fin d → ℝ}

/-- At the parameter one the gauged structures are the structures in the frame. -/
def IsUnscaled (J : RectangleFields S d) (H : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d) (f : ℝ × ℝ → Fin d → ℂ)
    (G : ℝ × ℝ → RealLinearMaps d) : Prop :=
  ∀ x ∈ openStrip, gaugedStructure J H Φ f G (1, x) =
    Ring.inverse (G x) * GLUB.chartA Φ (fun _ => J (H, trianglePoint x)) (x, f x) * G x

/-- **The linearisation in the frame of a gauge** is the operator of the gauged fields at the
parameter one. -/
theorem gaugeOperator_sliceLinearization
    (hab : Punctured.IsPuncturedCoeff ({0, H} : Finset ℝ) U ρ R
      (rectangleLead H Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero H Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hU : (0, 0) ∈ U) (hξ : ∃ r < ρ, ∀ x, ‖Punctured.rep ξ x‖ ≤ r)
    (hf : ContDiffOn ℝ 1 (Punctured.rep ξ) openStrip) (hG : IsInvertibleGauge H G)
    (hK : Punctured.IsFramedStrip ({0, H} : Finset ℝ) (gaugedStructure J H Φ (Punctured.rep ξ) G)
      (gaugedTerm J H Φ (Punctured.rep ξ) G) (φ 3) (φ 0) (cornerEnds H φ))
    (hone : IsUnscaled J H Φ (Punctured.rep ξ) G) :
    gaugeOperator hH hG (sliceLinearization J hH Φ 0 ξ) =
      rectangleFramedMap hH (gaugedStructure J H Φ (Punctured.rep ξ) G)
        (gaugedTerm J H Φ (Punctured.rep ξ) G) 1 := by
  set f := Punctured.rep ξ with hfdef
  set K := gaugedStructure J H Φ f G
  set B := gaugedTerm J H Φ f G
  set a := triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (H, w)
  set b := triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) w => J (H, w)
  have hab' : Punctured.IsPuncturedCoeff ({0, H} : Finset ℝ)
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 0)) ℝ ⁻¹' U) ρ R a b := by
    have h1 := hab.comp_parameter (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 0)) ℝ)
    have el : (fun x (q : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ)) =>
        rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 0)) ℝ q.1, q.2)) = a :=
      funext₂ fun x q => by
        simpa using rectangleLead_zero H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x q.1 q.2
    have ez : (fun x (q : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ)) =>
        rectangleZero H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 0)) ℝ q.1, q.2)) = b :=
      funext₂ fun x q => by
        simpa using rectangleZero_zero H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x q.1 q.2
    rwa [el, ez] at h1
  have hd : DifferentiableAt ℝ
      (rectangleEquation H Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) :=
    (contDiffAt_rectangleEquation (p := 4) (by norm_num) (by norm_num) hab
      (z := ((0, 0), ξ)) ⟨hU, hξ⟩).differentiableAt (by simp)
  have hζ : (fun x => ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) x).2.2)
      =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
        Punctured.scale ({0, H} : Finset ℝ) x • fderiv ℝ f x (0, 1) :=
    (Punctured.jet_ae_eq_fderiv ξ hf).mono fun x hx => by simp [hx, hfdef]
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  have hslice : sliceLinearization J hH Φ 0 ξ (gaugeSections hH hG η) =
      (fderiv ℝ (Punctured.puncturedMap a b) ((0 : EuclideanSpace ℝ (Fin 0)), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (RectangleW d hH))
          (gaugeSections hH hG η) :=
    (fderiv_rectangleEquation_fixed hd 0 (gaugeSections hH hG η)).symm
  obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hH (right_mem_Icc.2 zero_le_one)
  filter_upwards [coeFn_gaugeFields hH hG
      (gaugeOperator hH hG (sliceLinearization J hH Φ 0 ξ) η),
    Punctured.fderiv_puncturedMap_slice_ae (z := ((0 : EuclideanSpace ℝ (Fin 0)), ξ))
      (p := 4) (by norm_num) (by norm_num) hab' ⟨hU, hξ⟩ hζ (gaugeSections hH hG η),
    coeFn_gaugeSections hH hG η, coeFn_rectangleFieldMap (hh := hH) hA hB η,
    Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  have hxo : x ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hx
  have hxr : x ∈ rectangleStrip H := openStrip_subset_rectangleStrip H hxo
  have htri : triangleStrip ∈ 𝓝 x :=
    mem_of_superset (isOpen_openStrip.mem_nhds hxo) fun y hy =>
      (mem_triangleStrip_of_rectangleStrip (openStrip_subset_rectangleStrip H hy)).1
  have hu := hG.isUnit x hxo
  rw [show gaugeFields hH hG (gaugeOperator hH hG (sliceLinearization J hH Φ 0 ξ) η) =
      sliceLinearization J hH Φ 0 ξ (gaugeSections hH hG η) from
    (gaugeFields hH hG).apply_symm_apply _, hslice] at h₁
  rw [rectangleFramedMap, h₄, scaledTerm_one hK (Punctured.interior_strip_subset hx)]
  refine ((DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu)
    (gaugeOperator hH hG (sliceLinearization J hH Φ 0 ξ) η x)).symm).trans ?_
  rw [mul_apply_eq_comp, ← h₁, h₂, h₃]
  set η' := (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ))) x
  refine Eq.trans (congrArg (fun w => Ring.inverse (G x) w) (?_ : _ =
      G x (η'.2.1 + K (1, x) η'.2.2 + Punctured.scale ({0, H} : Finset ℝ) x • B x η'.1)))
    (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) _)
  have hl : ∀ w, GLUB.chartA Φ (fun _ => J (H, trianglePoint x)) (x, f x) (G x w) =
      G x (K (1, x) w) := fun w => by
    rw [show K (1, x) = _ from hone x hxo]
    exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) _).symm
  have hB' : G x * B x = fderiv ℝ G x (1, 0) +
      GLUB.chartA Φ (fun _ => J (H, trianglePoint x)) (x, f x) * fderiv ℝ G x (0, 1) +
      ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (fderiv ℝ f x (0, 1))).comp
          (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J (H, trianglePoint x)) (x, w)) (f x)) +
        fderiv ℝ (fun w => GLUB.chartB Φ (fun _ => J (H, trianglePoint x)) (x, w)) (f x)) *
          G x := by
    show G x * stripTerm Φ (fun q => G q.1) (fun p => J (H, trianglePoint p)) f x = _
    rw [stripTerm, frameTerm, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul, sectionTerm,
      fderivWithin_of_mem_nhds htri, fderivWithin_of_mem_nhds htri]
  have ht := DFunLike.congr_fun hB' η'.1
  simp only [mul_apply_eq_comp, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at ht
  simp only [Punctured.gaugeField, CR.gaugeJet_apply, Punctured.linLead, Punctured.linZero, a, b,
    triangleLead, triangleZero, ← hfdef, map_add, map_smul, smul_apply,
    ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply, hl]
  rw [ht]
  simp only [smul_add]
  abel

variable {s : (ℝ × ℝ → RealLinearMaps d) → RectangleBorder d hH → ℤ} {f : ℝ × ℝ → Fin d → ℂ}
  {D : RectangleW d hH →L[ℝ] RectangleE d H} {b b' : RectangleBorder d hH}
  (hs : IsRectangleModelSign hH φ s) (hφ : IsGenericEnds φ)
  (hK : Punctured.IsFramedStrip ({0, H} : Finset ℝ) (gaugedStructure J H Φ f G)
    (gaugedTerm J H Φ f G) (φ 3) (φ 0) (cornerEnds H φ))
  (hG : IsInvertibleGauge H G)
  (hD : gaugeOperator hH hG D =
    rectangleFramedMap hH (gaugedStructure J H Φ f G) (gaugedTerm J H Φ f G) 1)
include hs hφ hK hD

/-- The sign of a gauge at a framing is `1` or `-1`. -/
theorem gaugedSign_eq_one_or (hb : IsRectangleFraming b D) :
    gaugedSign J hH s Φ f hG b = 1 ∨ gaugedSign J hH s Φ f hG b = -1 :=
  rectangleFramedSign_eq_one_or hφ hK hs (hD ▸ (isRectangleFraming_gaugeBorder hH hG).2 hb)

/-- **The sign of a gauge at two framings differs by their relative sign.** -/
theorem gaugedSign_mul_relSign (hb : IsRectangleFraming b D) (hb' : IsRectangleFraming b' D) :
    gaugedSign J hH s Φ f hG b' = gaugedSign J hH s Φ f hG b *
      relSign D ((⊤ : Submodule ℝ (RectangleW d hH)) : Set _)
        (⊤ : Submodule ℝ (RectangleE d H)) (boundedForms (RectangleW d hH)) b b' := by
  rw [← relSign_gaugeBorder hH hG D b b', hD]
  exact rectangleFramedSign_mul_relSign hφ hK hs
    (hD ▸ (isRectangleFraming_gaugeBorder hH hG).2 hb)
    (hD ▸ (isRectangleFraming_gaugeBorder hH hG).2 hb')

end FloerTheory.RectangleSigns

end
