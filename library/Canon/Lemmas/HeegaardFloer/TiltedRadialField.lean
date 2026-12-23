/-
Fields on the product of the sphere and the circle that turn over the sphere with degree zero.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.SeibergWitten.DirectionArea

/-!
# Tilted fields on `S² × S¹`

In the global frame of `S² × S¹` the tilted field has the coordinates of a unit vector of the
plane of the first two axes plus half the point of the sphere.  Its direction runs over a cap of
the sphere and back, so the field is homologous to the first field of the frame, although the
pull-back of the area form by its direction does not vanish.

## Main results

* `HeegaardFloer.SphereCircleModel.mk_tiltedField`: the field has the class of the frame.
* `HeegaardFloer.SphereCircleModel.areaComponent_tiltedCoords`: the triple product of its
  coordinates and their derivatives.
* `HeegaardFloer.SphereCircleModel.halfChernForm_tiltedField_ne_zero`: the Chern form of the field
  is not zero.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold Module

noncomputable section

namespace HeegaardFloer.SphereCircleModel

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The unit vector with the angle `a` in the plane of the first two axes. -/
def tilt (a : ℝ) : Fin 3 → ℝ := ![Real.cos a, Real.sin a, 0]

/-- The sum of the unit vector with the angle `a` and of half the point of the sphere. -/
def tiltedCoords (a : ℝ) (p : Space) : Fin 3 → ℝ := fun i => tilt a i + sphereCoords p i / 2

/-- The field with these coordinates in the frame. -/
def tiltedField (a : ℝ) (p : Space) : TangentSpace (𝓡 3) p := ∑ j, tiltedCoords a p j • frame j p

/-- The coordinates of the field in the frame. -/
theorem coeff_tiltedField (a : ℝ) (p : Space) (i : Fin 3) :
    isLocalFrameOn_frame.coeff i p (tiltedField a p) = tiltedCoords a p i :=
  isLocalFrameOn_frame.coeff_sum_smul (mem_univ p) (tiltedCoords a p) i

/-- The coordinates are smooth. -/
theorem contMDiff_tiltedCoords (a : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (tiltedCoords a) :=
  contMDiff_pi_space.2 fun i => contMDiff_const.add
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contMDiff contMDiff_coe_fst).div_const 2)

/-- The field is smooth. -/
theorem contMDiff_tiltedField (a : ℝ) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => (⟨p, tiltedField a p⟩ : TangentBundle (𝓡 3) Space)) :=
  ContMDiff.sum_section fun j _ =>
    ContMDiff.smul_section (contMDiff_pi_space.1 (contMDiff_tiltedCoords a) j) (contMDiff_frame j)

/-- A unit vector plus at most half a unit vector is not zero. -/
theorem tilt_add_ne_zero (a : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : Space) :
    (fun i => tilt a i + t * (sphereCoords p i / 2)) ≠ 0 := fun h => by
  have h0 : tilt a 0 = -(t * (sphereCoords p 0 / 2)) := eq_neg_of_add_eq_zero_left (congrFun h 0)
  have h1 : tilt a 1 = -(t * (sphereCoords p 1 / 2)) := eq_neg_of_add_eq_zero_left (congrFun h 1)
  have hs := sum_sq_sphereCoords p
  have ha : tilt a 0 ^ 2 + tilt a 1 ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  rw [Fin.sum_univ_three] at hs
  rw [h0, h1] at ha
  nlinarith [ht.1, ht.2, sq_nonneg (sphereCoords p 2), mul_le_mul ht.2 ht.2 ht.1 zero_le_one,
    mul_nonneg ht.1 ht.1, sq_nonneg (sphereCoords p 0), sq_nonneg (sphereCoords p 1)]

/-- A combination of the fields of the frame whose coordinates do not all vanish is not zero. -/
theorem sum_smul_frame_ne_zero {p : Space} {c : Fin 3 → ℝ} (hc : c ≠ 0) :
    ∑ j, c j • frame j p ≠ 0 := fun h => hc <| funext fun i => by
  rw [← isLocalFrameOn_frame.coeff_sum_smul (mem_univ p) c i, h, map_zero, Pi.zero_apply]

/-- Fields whose coordinates in the frame are joined by a homotopy without zeros are
homologous. -/
theorem homologous_sum_smul_frame (c : ℝ → Space → Fin 3 → ℝ)
    (hc : Continuous fun a : ℝ × Space => c a.1 a.2) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, c t p ≠ 0) :
    SmoothEulerStructure.Homologous (𝓡 3) (fun p => ∑ j, c 0 p j • frame j p)
      fun p => ∑ j, c 1 p j • frame j p := fun _ =>
  ⟨fun t p => ∑ j, c t p j • frame j p, by
    have h := FloerAnalysis.SpinClass.continuousOn_frameVector isLocalFrameOn_frame
      (S := (univ : Set (ℝ × Space))) (f := Prod.snd)
      (p := fun a => (c a.1 a.2 0, (⟨c a.1 a.2 1, c a.1 a.2 2⟩ : ℂ))) continuousOn_snd
      (((continuous_apply 0).comp hc).prodMk (Complex.equivRealProdCLM.symm.continuous.comp
        (((continuous_apply 1).comp hc).prodMk ((continuous_apply 2).comp hc)))).continuousOn
    refine (h.mono (subset_univ _)).congr fun a _ => congrArg (Bundle.TotalSpace.mk a.2) ?_
    simp [FloerAnalysis.SpinClass.frameVector, Fin.sum_univ_three],
  fun t ht p _ => ⟨sum_smul_frame_ne_zero (h0 t ht p), fun hp => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact absurd hp (notMem_empty p)⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The field vanishes nowhere. -/
theorem tiltedField_ne_zero (a : ℝ) (p : Space) : tiltedField a p ≠ 0 :=
  sum_smul_frame_ne_zero (by
    have h := tilt_add_ne_zero a (t := 1) ⟨zero_le_one, le_rfl⟩ p
    simp only [one_mul] at h
    exact h)

/-- The field is a relative vector field. -/
theorem isRelativeVectorField_tiltedField (a : ℝ) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (tiltedField a) :=
  ⟨(contMDiff_tiltedField a).continuous, tiltedField_ne_zero a, fun p hp => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact absurd hp (notMem_empty p)⟩

/-- The field has the class of the frame. -/
theorem mk_tiltedField (a : ℝ) :
    Manifold.VectorFieldClass.mk (tiltedField a) (isRelativeVectorField_tiltedField a) =
      frameClass := by
  have h := homologous_sum_smul_frame
    (fun t p i => tilt (t * a) i + t * (sphereCoords p i / 2))
    (continuous_pi fun i => by
      have h1 : Continuous fun x : ℝ × Space => tilt (x.1 * a) i := by
        fin_cases i <;> simp only [tilt] <;> fun_prop
      have h2 : Continuous fun x : ℝ × Space => sphereCoords x.2 i := by
        have := contMDiff_coe_fst.continuous
        fun_prop
      fun_prop) fun t ht p => tilt_add_ne_zero _ ht p
  have h0 : (fun p => ∑ j, (tilt (0 * a) j + 0 * (sphereCoords p j / 2)) • frame j p) =
      frame 0 := funext fun p => by simp [tilt, Fin.sum_univ_three]
  have h1 : (fun p => ∑ j, (tilt (1 * a) j + 1 * (sphereCoords p j / 2)) • frame j p) =
      tiltedField a := funext fun p => by simp only [tiltedField, tiltedCoords, one_mul]
  rw [h0, h1] at h
  exact Quotient.sound h.symm

/-- The derivative of the coordinates along the `k`-th field. -/
theorem frameDeriv_tiltedCoords (a : ℝ) (k : Fin 3) (p : Space) :
    frameDeriv frame k (tiltedCoords a) p = fun i =>
      ((if i = k then 1 else 0) - sphereCoords p k * sphereCoords p i) / 4 := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) sphereCoords p :=
    ((contDiff_pi.2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp_contMDiff
      contMDiff_coe_fst p).mdifferentiableAt (n := ∞) (by simp)
  have ht : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (tiltedCoords a) p :=
    (contMDiff_tiltedCoords a p).mdifferentiableAt (by simp)
  have h1 := hasDerivAt_pi.1 (hasDerivAt_comp_flow k p hd)
  refine (hasDerivAt_comp_flow k p ht).unique (hasDerivAt_pi.2 fun i => ?_)
  refine (((h1 i).div_const 2).const_add (tilt a i)).congr_deriv ?_
  rw [frameDeriv_sphereCoords]
  ring

/-- The triple product of the coordinates and their derivatives along two fields. -/
theorem areaComponent_tiltedCoords (a : ℝ) (k : Fin 3) (p : Space) :
    SeibergWitten.areaComponent frame (tiltedCoords a) (k + 1) (k + 2) p =
      sphereCoords p k * (∑ i, tilt a i * sphereCoords p i + 1 / 2) / 16 := by
  unfold SeibergWitten.areaComponent
  rw [frameDeriv_tiltedCoords, frameDeriv_tiltedCoords]
  have hs := sum_sq_sphereCoords p
  rw [Fin.sum_univ_three] at hs
  fin_cases k <;> simp [crossProduct, dotProduct, Fin.sum_univ_three, tiltedCoords]
  · linear_combination -(tilt a 0 / 16) * hs
  · linear_combination -(tilt a 1 / 16) * hs
  · linear_combination -(tilt a 2 / 16) * hs

/-- The half Chern form of the field is not zero. -/
theorem halfChernForm_tiltedField_ne_zero :
    SeibergWitten.IsHalfChernClass.halfChernForm isLocalFrameOn_frame (tiltedField 0) ≠ 0 :=
  fun h => by
  let p : Space := (⟨EuclideanSpace.single 0 1, by simp⟩, 1)
  obtain ⟨r, hr, hrp⟩ := SeibergWitten.exists_pos_areaComponent_direction isLocalFrameOn_frame
    (contMDiff_tiltedField 0) (tiltedField_ne_zero 0 p) frame (0 + 1) (0 + 2)
  have h1 := SeibergWitten.halfChernForm_apply_frame_eq isLocalFrameOn_frame (tiltedField 0) p
    ((SeibergWitten.contMDiff_direction isLocalFrameOn_frame _ (contMDiff_tiltedField 0)
      (tiltedField_ne_zero 0) p).mdifferentiableAt (by simp)) frame (0 + 1) (0 + 2)
  simp only [coeff_tiltedField] at hrp
  rw [h, hrp, areaComponent_tiltedCoords] at h1
  have h2 : sphereCoords p 0 = 1 := (PiLp.single_apply ..).trans (if_pos rfl)
  have h3 : ∑ i, tilt 0 i * sphereCoords p i = 1 := by simp [tilt, h2, Fin.sum_univ_three]
  rw [h2, h3] at h1
  exact absurd h1 (ne_of_lt (by positivity))

end HeegaardFloer.SphereCircleModel
