/-
A map of the product of the sphere and the circle to the plane that pairs with the Chern form of a
field of the class of the frame.
-/
import Canon.Lemmas.HeegaardFloer.TiltedRadialField
import Canon.Lemmas.SeibergWitten.HalfChernPairing

/-!
# Maps to the plane and the degree

The integral that gives the degree of a map to the circle and a field depends on the class of the
field only, because the angular form of a map of absolute value one is closed.  For the tilted field
of `S² × S¹`, which has the class of the frame, it vanishes for all maps to the circle.  It does not
vanish for the projection to the circle times a real function of the sphere.

## Main results

* `HeegaardFloer.SphereCircleModel.exists_degree_tiltedField_ne_zero`: the condition of absolute
  value one on the map to the circle cannot be left out.
-/

open scoped Manifold ContDiff Real
open Set Manifold Module MeasureTheory

noncomputable section

namespace HeegaardFloer.SphereCircleModel

attribute [local instance] fact_finrank chartedSpace isManifold

/-- A real factor multiplies the angular form of the projection to the circle by its square. -/
theorem angularForm_ofReal_mul_circlePow {ρ : Space → ℝ} (hρ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ρ)
    (k : Fin 3) (p : Space) :
    angularForm (𝓡 3) (fun q => (ρ q : ℂ) * circlePow 1 q) p (fun _ => frame k p) =
      ρ p ^ 2 * angularForm (𝓡 3) (circlePow 1) p (fun _ => frame k p) := by
  have h : frameDeriv frame k (fun q => (ρ q : ℂ) * circlePow 1 q) p =
      ρ p * frameDeriv frame k (circlePow 1) p + frameDeriv frame k ρ p * circlePow 1 p := by
    simpa only [Complex.real_smul] using frameDeriv_fun_smul frame k
      ((hρ p).mdifferentiableAt (by simp)) ((contMDiff_circlePow 1 p).mdifferentiableAt (by simp))
  have hc : starRingEnd ℂ (circlePow 1 p) * circlePow 1 p = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, circlePow, Circle.normSq_coe, Complex.ofReal_one]
  rw [angularForm_apply_frame, angularForm_apply_frame, h, map_mul, Complex.conj_ofReal]
  generalize circlePow 1 p = z at hc
  generalize frameDeriv frame k (circlePow 1) p = w
  generalize frameDeriv frame k ρ p = r
  have e : (ρ p : ℂ) * starRingEnd ℂ z * (ρ p * w + r * z) =
      ((ρ p ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ z * w) + ((ρ p * r : ℝ) : ℂ) := by
    push_cast
    linear_combination (ρ p : ℂ) * r * hc
  rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]
  ring

/-- **The degree needs a map to the circle.**  There is a smooth function to the plane, not of
absolute value one, for which the integral of the degree with a field of the class of the frame is
not zero. -/
theorem exists_degree_tiltedField_ne_zero : ∃ θ : Space → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧
    SeibergWitten.IsTuraevClass.degree orientation isLocalFrameOn_frame θ (tiltedField 0) ≠ 0 := by
  borelize Space
  have := isOpenPosMeasure_frameVolume isLocalFrameOn_frame
  have := isLocallyFiniteMeasure_frameVolume isLocalFrameOn_frame
  have : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Space
  have hu := contMDiff_tiltedField 0
  have hu0 := tiltedField_ne_zero 0
  -- the height over the sphere and the function made of it
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p => sphereCoords p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contMDiff contMDiff_coe_fst
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun p => sphereCoords p 0 + 2 := hs.add contMDiff_const
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      fun p => ((sphereCoords p 0 + 2 : ℝ) : ℂ) * circlePow 1 p :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) (Complex.ofRealCLM.contDiff.comp_contMDiff hρ)
      (contMDiff_circlePow 1)
  refine ⟨_, hθ, fun h => ?_⟩
  -- the density of the integral for the projection to the circle
  let A : Space → ℝ := fun p =>
    ∑ k : Fin 3, angularForm (𝓡 3) (circlePow 1) p (fun _ => frame k p) *
      SeibergWitten.areaComponent frame
        (SeibergWitten.direction isLocalFrameOn_frame (tiltedField 0)) (k + 1) (k + 2) p
  have hA : Continuous A := continuous_finsetSum _ fun k _ =>
    (contMDiff_angularForm_frame isLocalFrameOn_frame (contMDiff_circlePow 1) k).continuous.mul
      (SeibergWitten.contMDiff_areaComponent isLocalFrameOn_frame
        (SeibergWitten.contMDiff_direction isLocalFrameOn_frame _ hu hu0) _ _).continuous
  have hA' : ∀ p, ∃ r : ℝ, 0 < r ∧ A p = r * (sphereCoords p 0 + 1 / 2) := fun p => by
    choose r hr hrp using fun k : Fin 3 => SeibergWitten.exists_pos_areaComponent_direction
      isLocalFrameOn_frame hu (hu0 p) frame (k + 1) (k + 2)
    simp only [coeff_tiltedField] at hrp
    have h1 := sum_sq_sphereCoords p
    refine ⟨(64 * π)⁻¹ * ∑ k, r k * sphereCoords p k ^ 2, ?_, ?_⟩
    · refine mul_pos (by positivity) ?_
      by_contra hle
      have h0 : ∀ k, r k * sphereCoords p k ^ 2 = 0 := fun k =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hr k).le (sq_nonneg _)).1
          (le_antisymm (not_lt.1 hle)
            (Finset.sum_nonneg fun k _ => mul_nonneg (hr k).le (sq_nonneg _))) k (Finset.mem_univ k)
      simp only [mul_eq_zero, (hr _).ne', false_or] at h0
      simp [h0] at h1
    · simp only [A, hrp, areaComponent_tiltedCoords, angularForm_circlePow, Fin.sum_univ_three,
        tilt]
      simp
      field_simp
      ring
  have hint : ∀ F : Space → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F →
      SeibergWitten.IsTuraevClass.degree orientation isLocalFrameOn_frame F (tiltedField 0) =
        (4 * π)⁻¹ * ∫ p, ∑ k : Fin 3, angularForm (𝓡 3) F p (fun _ => frame k p) *
          SeibergWitten.areaComponent frame
            (SeibergWitten.direction isLocalFrameOn_frame (tiltedField 0)) (k + 1) (k + 2) p
          ∂frameVolume frame := fun F hF =>
    SeibergWitten.integral_wedgeOne_angularForm_halfChernForm orientation isLocalFrameOn_frame
      (fun _ => rfl) hF isLocalFrameOn_frame _ hu hu0
  -- the projection to the circle gives zero
  have h1 : ∫ p, A p ∂frameVolume frame = 0 := by
    have hv := SmoothEulerStructure.isRelativeVectorField_frame isLocalFrameOn_frame 0
    have h2 := SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous orientation
      isLocalFrameOn_frame (fun _ => rfl) (contMDiff_circlePow 1) (fun p => Circle.norm_coe _) hu
      hu0 (contMDiff_frame 0) hv.2.1 (Quotient.exact (mk_tiltedField 0))
    rw [SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const _
      isLocalFrameOn_frame _ _ (Pi.single 0 1) fun y => congrFun
        (SeibergWitten.direction_frame_eq isLocalFrameOn_frame 0) y] at h2
    exact (mul_eq_zero.1 ((hint _ (contMDiff_circlePow 1)).symm.trans h2)).resolve_left
      (by positivity)
  have h2 : ∫ p, (sphereCoords p 0 + 2) ^ 2 * A p ∂frameVolume frame = 0 := by
    rw [hint _ hθ] at h
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_))
      ((mul_eq_zero.1 h).resolve_left (by positivity))
    simp only [A, Finset.mul_sum, angularForm_ofReal_mul_circlePow hρ, mul_assoc]
  -- so a function that is nowhere negative has integral zero
  have hi : ∀ f : Space → ℝ, Continuous f → Integrable f (frameVolume frame) := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hB : Continuous fun p => (sphereCoords p 0 + 2) ^ 2 * A p := (hρ.continuous.pow 2).mul hA
  let C : Space → ℝ := fun p => (sphereCoords p 0 + 2) ^ 2 * A p - 9 / 4 * A p
  have hC : Continuous C := hB.sub (hA.const_mul _)
  have hC' : ∀ p, ∃ r : ℝ, 0 < r ∧ C p = r * (sphereCoords p 0 + 1 / 2) ^ 2 := fun p => by
    obtain ⟨r, hr, h⟩ := hA' p
    have hp : sphereCoords p 0 ^ 2 ≤ 1 := (sum_sq_sphereCoords p) ▸
      Finset.single_le_sum (f := fun j => sphereCoords p j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ 0)
    refine ⟨r * (sphereCoords p 0 + 7 / 2), mul_pos hr (by nlinarith), ?_⟩
    simp only [C, h]
    ring
  have h3 : ∫ p, C p ∂frameVolume frame = 0 := by
    simp only [C]
    rw [integral_sub (hi _ hB) (hi _ (hA.const_mul _)), h2, integral_const_mul, h1]
    ring
  let q : Space := (⟨EuclideanSpace.single 0 1, by simp⟩, 1)
  have hq : sphereCoords q 0 = 1 := (PiLp.single_apply ..).trans (if_pos rfl)
  refine (hC.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := q)
    (HasCompactSupport.of_compactSpace C) (fun p => ?_) ?_).ne' h3
  · obtain ⟨r, hr, h⟩ := hC' p
    rw [h]
    exact mul_nonneg hr.le (sq_nonneg _)
  · obtain ⟨r, hr, h⟩ := hC' q
    rw [h, hq]
    positivity

end HeegaardFloer.SphereCircleModel
