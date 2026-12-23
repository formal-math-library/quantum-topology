/-
The values of the first Chern class of a spin-c structure at the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Flux
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.TraceForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.SeibergWitten.TuraevClass

/-!
# Values of the first Chern class at the ends

The product of the curvature of the determinant line of a spin-c structure with the closed one-form
of a map to the unit circle is a closed three-form, so a vector field without divergence.  Its flux
through a slice of an end is a multiple of a value of the first Chern class there.

## Main result

* `FurtherProofs.MonopoleKnot.sum_sign_mul_degree_eq_zero`: the values at the ends add up to zero.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T}

/-- The flux through a slice of an end. -/
private theorem integral_wedge (e : S.End) {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (h1 : ∀ x, ‖θ x‖ = 1) {η : e.datum.Slice → ℂ}
    (hη : ∀ p ∈ e.map.source, θ (e.map p) = η p.2) (o : Manifold.Orientation (𝓡 3) e.datum.Slice)
    (ho : ∀ y, ((e.datum.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y) {t : ℝ}
    (ht : 0 < e.sign * t) : ∫ y, wedge (gaugeForm T θ (e.map (t, y)))
        (fun i j => S.lineCurvature i j (e.map (t, y))) 0 ∂frameVolume e.datum.frame =
      -4 * π ^ 2 * IsTuraevClass.degree o e.datum.isLocalFrameOn η e.datum.field := by
  have hp (y : e.datum.Slice) : (t, y) ∈ e.map.source := (e.toMetricEnd.mem_source_map _).2 ht
  have hj := e.isIdentification_plus.toIsIdentification
  have h2 (y : e.datum.Slice) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (θ ∘ e.map) (t, y) :=
    (hθ _).comp _ (hj.contMDiffAt (hp y))
  have h3 : η = fun y => (θ ∘ e.map) (t, y) := funext fun y => (hη _ (hp y)).symm
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η := fun y =>
    h3 ▸ (h2 y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  -- the two factors
  have h5 (y : e.datum.Slice) (i : Fin 3) : gaugeForm T θ (e.map (t, y)) i.succ =
      2 * π * angularForm (𝓡 3) η y fun _ => e.datum.frame i y := by
    have h6 := hj.frameDeriv_comp (hp y) i.succ (hθ.mdifferentiableAt (by simp))
    have h7 : frameDeriv (cylinderFrame e.datum.frame) i.succ (θ ∘ e.map) (t, y) =
        frameDeriv e.datum.frame i η y := by
      rw [h3]
      exact frameDeriv_cylinderFrame_succ ((h2 y).mdifferentiableAt (by simp)) i
    have h8 : (η y)⁻¹ = starRingEnd ℂ (η y) := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, ← hη _ (hp y), h1]
      simp
    have h9 : angularForm (𝓡 3) η y (fun _ => e.datum.frame i y) =
        (2 * π)⁻¹ * (starRingEnd ℂ (η y) * frameDeriv e.datum.frame i η y).im := rfl
    rw [h9, mul_inv_cancel_left₀ (by positivity), ← h8, ← h7, ← hη _ (hp y)]
    exact congrArg (fun z => ((θ (e.map (t, y)))⁻¹ * z).im) h6.symm
  have h6 (y : e.datum.Slice) (i : Fin 3) :
      S.lineCurvature (i + 1).succ (i + 2).succ (e.map (t, y)) =
        -areaComponent e.datum.frame (direction e.datum.isLocalFrameOn e.datum.field)
          (i + 1) (i + 2) y / 2 := by
    have h7 := e.isIdentification_plus.curvatureMap_eq (hp y) (i + 1).succ (i + 2).succ
    have h8 : e.datum.spinc.lineCurvature (i + 1).succ (i + 2).succ (t, y) = _ :=
      lineCurvature_cylinderSpinors_succ e.datum.isLocalFrameOn e.datum.contMDiff_field
        e.datum.field_ne_zero i
    rw [SpincBundle.lineCurvature, ← h7, ← SpincBundle.lineCurvature, h8,
      starCurvature_eq_frameCurl_sub]
    simp [frameCurl, frameDeriv_fun_const]
  rw [IsTuraevClass.degree, integral_wedgeOne_angularForm_halfChernForm o e.datum.isLocalFrameOn
    ho h4 e.datum.isLocalFrameOn e.datum.field e.datum.contMDiff_field e.datum.field_ne_zero]
  simp only [wedge, Fin.cons_zero, h5, h6]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

variable [T2Space M] [SigmaCompactSpace M]

/-- **The values of the first Chern class at the ends** add up to zero. -/
theorem sum_sign_mul_degree_eq_zero {κ : Type*} [Fintype κ] {Φ : κ → S.End} {τ : M → ℝ}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (h1 : ∀ x, ‖θ x‖ = 1) {η : ∀ k, (Φ k).datum.Slice → ℂ}
    (hη : ∀ k, ∀ p ∈ (Φ k).map.source, θ ((Φ k).map p) = η k p.2)
    (o : ∀ k, Manifold.Orientation (𝓡 3) (Φ k).datum.Slice)
    (ho : ∀ k y, (((Φ k).datum.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (o k).toFun y) :
    ∑ k, (Φ k).sign * IsTuraevClass.degree (o k) (Φ k).datum.isLocalFrameOn (η k)
      (Φ k).datum.field = 0 := by
  borelize E M
  have h0 (x : M) : θ x ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  obtain ⟨hX, hX0⟩ := isSmooth_wedge_of_closed (isSmooth_gaugeForm (T := T) hθ h1)
    (fun i j x => extDeriv_gaugeForm (hθ x) (h0 x) i j)
    (F := fun x i j => S.lineCurvature i j x) (fun x => by
      obtain ⟨a, ha, had⟩ := S.isParallel_plus.exists_extDeriv_eventuallyEq x
      refine ⟨fun x => (-4⁻¹ : ℝ) • a x, ha.const_smul _, had.mono fun y hy i j => ?_⟩
      simp only [MetricBundle.extDeriv, MetricBundle.deriv_const_smul (ha.isDiffAt y),
        PiLp.smul_apply, smul_eq_mul] at hy ⊢
      rw [← mul_sub, hy, SpincBundle.lineCurvature]
      ring)
  have h2 := h.sum_flux_eq_zero hX hX0 fun k t ht =>
    integral_wedge (Φ k) hθ h1 (hη k) (o k) (ho k) ht
  have h3 : -4 * π ^ 2 * ∑ k, (Φ k).sign * IsTuraevClass.degree (o k)
      (Φ k).datum.isLocalFrameOn (η k) (Φ k).datum.field = 0 := by
    rw [Finset.mul_sum, ← h2]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  exact (mul_eq_zero.1 h3).resolve_left (by positivity)

end FurtherProofs.MonopoleKnot
