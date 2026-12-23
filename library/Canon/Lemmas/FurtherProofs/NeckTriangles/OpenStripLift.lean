/-
The derivatives of the lift of the sum in the torus inside the strip.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftEnergy

/-!
# The lift of the sum inside the strip

The bounds on the derivatives of the lift of the sum in the torus along a strip use the smoothness
of the strip in its interior alone.  So they hold for the charts of a triangle, which are not smooth
at the vertices.

## Main results

* `FurtherProofs.NeckTriangles.lintegral_sq_lift_le_of_openStrip`: the bound.
-/

open Set Filter Topology Metric SymmetricProductSpace MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {π : S → AngleTorus} {v : ℝ × ℝ → SymmetricProductSpace S d} {F : ℝ × ℝ → ℂ}

/-- At an interior time with distinct points some lift of the two derivatives of the strip gives
those of the lift of the sum. -/
theorem exists_partials_lift_eq_of_openStrip (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v openStrip)
    (hF : ∀ w ∈ openStrip, AngleTorus.proj (F w) = torusSum π (v w))
    (hFc : ContinuousOn F openStrip) {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hn : (points (v z)).Nodup) :
    ∃ p a b, IsVectorLift (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z) p a b ∧
      partialS F z = ∑ k, torusDeriv π (p k) (a k) ∧
      partialT F z = ∑ k, torusDeriv π (p k) (b k) := by
  set e := Complex.equivRealProdCLM with he
  set Ω : Set ℂ := e ⁻¹' openStrip with hΩ
  have hO : IsOpen openStrip := isOpen_Ioo.prod isOpen_univ
  have hΩo : IsOpen Ω := hO.preimage e.continuous
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (v ∘ e) Ω :=
    hv.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun w hw => hw
  obtain ⟨p₀, hp₀⟩ := mk_surjective (v z)
  obtain ⟨W, P, hW, hzW, hWΩ, -, hPs, hP, -, hvl⟩ := exists_smoothLift hΩo hsm
    (z₀ := e.symm z) (by simpa [hΩ] using hz) (p₀ := p₀) (by simpa using hp₀)
    (nodup_points_mk.1 (hp₀ ▸ hn))
  set w₀ := e.symm z with hw₀
  refine ⟨P w₀, _, _, hvl w₀ hzW, ?_⟩
  have hPd : ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀ := fun k =>
    ((hPs k).contMDiffAt (hW.mem_nhds hzW)).mdifferentiableAt (by simp)
  have hL : ∀ k, HasFDerivAt (fun w => chartAt ℂ (π (P w₀ k)) (π (P (e.symm w) k)))
      (((torusDeriv π (P w₀ k)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀ : ℂ →L[ℝ] ℂ)).comp
          (e.symm : ℝ × ℝ →L[ℝ] ℂ)) z := fun k => by
    have hπd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (P w₀ k) :=
      (hπ (P w₀ k)).mdifferentiableAt (by simp)
    have h := HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp
      (u := fun y => π (P y k)) (hπd.comp w₀ (hPd k)) (L := (torusDeriv π (P w₀ k)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀ : ℂ →L[ℝ] ℂ))
      (mfderiv_comp w₀ hπd (hPd k)).symm
    exact h.comp z e.symm.hasFDerivAt
  have hPc : ContinuousAt (fun w => P (e.symm w)) z :=
    (continuousAt_pi.2 fun k => (hPd k).continuousAt).comp
      (g := P) (f := fun w => e.symm w) (e.symm.continuous.continuousAt (x := z))
  have hev : ∀ᶠ w in 𝓝 z, SymmetricProductSpace.mk (P (e.symm w)) = v w := by
    filter_upwards [e.symm.continuous.continuousAt.eventually (hW.mem_nhds hzW)] with w hw
    simpa using (hP _ hw).1
  have hd := hasFDerivAt_lift (P := fun w => P (e.symm w)) hπ.continuous (hO.mem_nhds hz) hF
    (hFc z hz) hPc hev hL
  have h1 : e.symm (1, 0) = 1 := by simp [e, Complex.equivRealProdCLM_symm_apply]
  have hI : e.symm (0, 1) = Complex.I := by simp [e, Complex.equivRealProdCLM_symm_apply]
  constructor
  · simp only [partialS, hd.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (torusDeriv π (P w₀ k))
      (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀) h1)
  · simp only [partialT, hd.fderiv, sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (torusDeriv π (P w₀ k))
      (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => P y k) w₀) hI)

/-- **The integral bounds.**  If at the interior times off a null set the points are distinct and,
for every lift of the two derivatives, a combination of the sums of their images is at most `h`,
then that combination of the two derivatives of the lift has integral at most that of `h`. -/
theorem lintegral_sq_lift_le_of_openStrip (hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v openStrip)
    (hF : ∀ w ∈ openStrip, AngleTorus.proj (F w) = torusSum π (v w))
    (hFc : ContinuousOn F openStrip) {E : Set (ℝ × ℝ)} (hE : volume E = 0)
    (hn : ∀ z ∈ openStrip, z ∉ E → (points (v z)).Nodup) {Φ : ℂ → ℂ → ℝ} {h : ℝ × ℝ → ℝ≥0∞}
    (hb : ∀ z ∈ openStrip, z ∉ E → ∀ p a b,
      IsVectorLift (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z) p a b →
      ENNReal.ofReal (Φ (∑ k, torusDeriv π (p k) (a k)) (∑ k, torusDeriv π (p k) (b k))) ≤ h z) :
    ∫⁻ z in openStrip, ENNReal.ofReal (Φ (partialS F z) (partialT F z)) ≤
      ∫⁻ z in openStrip, h z := by
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hE)] with z hz hzE
  obtain ⟨p, a, b, hl, hs, ht⟩ :=
    exists_partials_lift_eq_of_openStrip hπ hv hF hFc hz (hn z hz hzE)
  rw [hs, ht]
  exact hb z hz hzE p a b hl

end FurtherProofs.NeckTriangles

end
