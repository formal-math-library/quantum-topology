/-
A class of `S² × S¹` for which the standard diagram is weakly admissible.
-/
import Canon.Lemmas.HeegaardFloer.SphereCirclePairing
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.ExpFrame
import Mathlib.Tactic.FinCases

/-!
# A field of non-zero degree on `S² × S¹`

In the global frame the field with the coordinates of the point of the sphere has the direction
`(x, z) ↦ x`, so with the `m`-th power of the projection to the circle its degree is `m` times a
positive number.  So the multiples of the annulus of the standard diagram pair to zero with its
class only when they are zero, and the diagram is weakly admissible for it.

## Main results

* `HeegaardFloer.SphereCircleModel.exists_pos_degree_radialField`: the degrees are linear in the
  power, with a positive factor.
* `HeegaardFloer.SphereCircleModel.pos_of_hasChernPairing_annulus_radialClass`: the sign of the
  value on the sphere of the annulus.
* `HeegaardFloer.SphereCircleModel.eq_zero_of_hasChernPairing_radialClass`: a periodic domain of
  the diagram with pairing zero vanishes.
* `HeegaardFloer.SphereCircleModel.isWeaklyAdmissible_radialClass`: weak admissibility.
-/

open scoped Manifold ContDiff Topology Real Matrix
open Set Metric Filter Module MeasureTheory Manifold Manifold3.SphereCircle

noncomputable section

namespace HeegaardFloer

namespace SphereCircleModel

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The coordinates of the point of the sphere. -/
abbrev sphereCoords (p : Space) : Fin 3 → ℝ := fun i => (p.1 : EuclideanSpace ℝ (Fin 3)) i

/-- The field whose coordinates in the frame are those of the point of the sphere. -/
def radialField (p : Space) : TangentSpace (𝓡 3) p := ∑ j, sphereCoords p j • frame j p

/-- The squares of the coordinates add to one. -/
theorem sum_sq_sphereCoords (p : Space) : ∑ j, sphereCoords p j ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  exact Manifold3.sphere_fin_three_sq p.1

/-- The coordinates of the field in the frame. -/
theorem coeff_radialField (p : Space) (i : Fin 3) :
    isLocalFrameOn_frame.coeff i p (radialField p) = sphereCoords p i :=
  isLocalFrameOn_frame.coeff_sum_smul (mem_univ p) (sphereCoords p) i

/-- The field is smooth. -/
theorem contMDiff_radialField :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p => (⟨p, radialField p⟩ : TangentBundle (𝓡 3) Space)) :=
  ContMDiff.sum_section fun j _ => ContMDiff.smul_section
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contMDiff contMDiff_coe_fst)
    (contMDiff_frame j)

/-- The field vanishes nowhere. -/
theorem radialField_ne_zero (p : Space) : radialField p ≠ 0 := fun h => by
  have h0 : ∀ i, sphereCoords p i = 0 := fun i => by rw [← coeff_radialField, h, map_zero]
  simpa [h0] using sum_sq_sphereCoords p

/-- The class of the field. -/
abbrev radialClass : Manifold.VectorFieldClass (𝓡 3) Space :=
  Manifold.VectorFieldClass.mk radialField ⟨contMDiff_radialField.continuous,
    radialField_ne_zero, fun p hp => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
      exact absurd hp (notMem_empty p)⟩

/-- The direction of the field is the point of the sphere. -/
theorem direction_radialField :
    SeibergWitten.direction isLocalFrameOn_frame radialField = sphereCoords := by
  funext p
  unfold SeibergWitten.direction
  simp only [coeff_radialField, sum_sq_sphereCoords, Real.sqrt_one, inv_one, one_smul]

/-- The derivative along the `k`-th field is the derivative along its curve. -/
theorem hasDerivAt_comp_flow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space → V} (k : Fin 3) (p : Space) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f p) :
    HasDerivAt (fun s : ℝ => f (flow k (p, s))) (frameDeriv frame k f p) 0 := by
  have hfl : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun s : ℝ => flow k (p, s)) (0 : ℝ)
      ((mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) (flow k) (p, (0 : ℝ))).comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ))) :=
    ((contMDiff_flow k _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      ((hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ)))
  have hf' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, V) f (flow k (p, 0)) (mfderiv (𝓡 3) 𝓘(ℝ, V) f p) := by
    rw [flow_zero]
    exact hf.hasMFDerivAt
  have h : HasFDerivAt (fun s : ℝ => f (flow k (p, s)))
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] V from mfderiv (𝓡 3) 𝓘(ℝ, V) f p).comp
        ((show EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) (flow k) (p, (0 : ℝ))).comp
            ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ)))) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hf'.comp (0 : ℝ) hfl)
  exact h.hasDerivAt

/-- The distance to the origin along the curve of the `k`-th field grows at half the `k`-th
coordinate. -/
theorem hasDerivAt_norm_moved (k : Fin 3) (p : Space) :
    HasDerivAt (fun s : ℝ => ‖moved k (p, s)‖) (sphereCoords p k / 2) 0 := by
  have hm : HasDerivAt (fun s : ℝ => moved k (p, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)) 0 := by
    have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add (p.1 : EuclideanSpace ℝ (Fin 3))
    simpa [moved] using this
  have h0 : moved k (p, 0) = (p.1 : EuclideanSpace ℝ (Fin 3)) := by simp [moved]
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  have h := hm.norm_sq.sqrt (by simp [h0, h1])
  simp only [Real.sqrt_sq (norm_nonneg _), h0, h1] at h
  refine h.congr_deriv ?_
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp [sphereCoords]

/-- The derivative of a coordinate of the point of the sphere along the `k`-th field. -/
theorem frameDeriv_sphereCoords (k : Fin 3) (p : Space) :
    frameDeriv frame k sphereCoords p = fun i =>
      ((if i = k then 1 else 0) - sphereCoords p k * sphereCoords p i) / 2 := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) sphereCoords p :=
    ((contDiff_pi.2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp_contMDiff
      contMDiff_coe_fst p).mdifferentiableAt (n := ∞) (by simp)
  refine (hasDerivAt_comp_flow k p hd).unique (hasDerivAt_pi.2 fun i => ?_)
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  have h0 : moved k (p, 0) = (p.1 : EuclideanSpace ℝ (Fin 3)) := by simp [moved]
  have hsin : HasDerivAt (fun s : ℝ => Real.sin s / 2) (1 / 2) 0 := by
    simpa using (Real.hasDerivAt_sin 0).div_const 2
  have hnum := (hsin.mul_const (if i = k then (1 : ℝ) else 0)).const_add (sphereCoords p i)
  have h := ((hasDerivAt_norm_moved k p).inv (by simp [h0, h1])).mul hnum
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · by_cases hik : i = k <;>
      simp [sphereCoords, flow, moved, hik, mul_add]
  · by_cases hik : i = k <;> simp [h0, h1, sphereCoords, hik] <;> ring

/-- The `m`-th power of the projection to the circle. -/
abbrev circlePow (m : ℤ) (p : Space) : ℂ := ((p.2 ^ m : Circle) : ℂ)

/-- The powers are smooth. -/
theorem contMDiff_circlePow (m : ℤ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (circlePow m) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · refine ((contDiff_id.pow n).comp_contMDiff contMDiff_coe_snd).congr fun p => ?_
    simp [circlePow]
  · refine (((Complex.conjCLE.contDiff).pow n).comp_contMDiff contMDiff_coe_snd).congr
      fun p => ?_
    simp [circlePow, zpow_neg, ← Circle.coe_inv_eq_conj]

/-- The angular form of a power on the `k`-th field. -/
theorem angularForm_circlePow (m : ℤ) (k : Fin 3) (p : Space) :
    angularForm (𝓡 3) (circlePow m) p (fun _ => frame k p) =
      m * sphereCoords p k / (4 * π) := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (circlePow m) p :=
    (contMDiff_circlePow m p).mdifferentiableAt (by simp)
  have hcomp := hasDerivAt_comp_flow k p hd
  have hn0 : moved k (p, 0) = (p.1 : EuclideanSpace ℝ (Fin 3)) := by simp [moved]
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  have hlog : HasDerivAt (fun s : ℝ => ((m * Real.log ‖moved k (p, s)‖ : ℝ) : ℂ) * Complex.I)
      (((m * (sphereCoords p k / 2) : ℝ) : ℂ) * Complex.I) 0 := by
    have := ((hasDerivAt_norm_moved k p).log (by simp [hn0, h1])).const_mul (m : ℝ)
    simp only [hn0, h1, div_one] at this
    exact this.ofReal_comp.mul_const Complex.I
  have hexp := hlog.cexp.const_mul (circlePow m p)
  have heq : frameDeriv frame k (circlePow m) p =
      circlePow m p * (((m * (sphereCoords p k / 2) : ℝ) : ℂ) * Complex.I) := by
    refine hcomp.unique ((hexp.congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)).congr_deriv ?_)
    · simp only [circlePow, flow, mul_zpow, Circle.coe_mul]
      rw [← Circle.exp_zsmul, zsmul_eq_mul, Circle.coe_exp]
    · simp [hn0, h1]
  have hc : starRingEnd ℂ (circlePow m p) * circlePow m p = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  rw [angularForm_apply_frame, heq, ← mul_assoc, hc, one_mul, Complex.mul_I_im,
    Complex.ofReal_re]
  field_simp
  ring

/-- The value of the pull-back of the area form on two fields of the frame. -/
theorem areaComponent_sphereCoords (k : Fin 3) (p : Space) :
    SeibergWitten.areaComponent frame sphereCoords (k + 1) (k + 2) p = sphereCoords p k / 4 := by
  unfold SeibergWitten.areaComponent
  rw [frameDeriv_sphereCoords, frameDeriv_sphereCoords]
  fin_cases k <;> simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

/-- The degree of the field with the powers of the projection is linear in the power, with a
positive factor. -/
theorem exists_pos_degree_radialField : ∃ c : ℝ, 0 < c ∧ ∀ m : ℤ,
    SeibergWitten.IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow m)
      radialField = m * c := by
  borelize Space
  have := isOpenPosMeasure_frameVolume isLocalFrameOn_frame
  have := isLocallyFiniteMeasure_frameVolume isLocalFrameOn_frame
  have hpos : 0 < (frameVolume frame).real (univ : Set Space) :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨basepoint, trivial⟩).ne'
      isCompact_univ.measure_lt_top.ne
  refine ⟨(4 * π)⁻¹ * ((16 * π)⁻¹ * (frameVolume frame).real (univ : Set Space)),
    by positivity, fun m => ?_⟩
  unfold SeibergWitten.IsTuraevClass.degree
  rw [SeibergWitten.integral_wedgeOne_angularForm_halfChernForm orientation isLocalFrameOn_frame
    (fun _ => rfl) (contMDiff_circlePow m) isLocalFrameOn_frame radialField contMDiff_radialField
    radialField_ne_zero, direction_radialField]
  have hint : ∀ p, ∑ k : Fin 3, angularForm (𝓡 3) (circlePow m) p (fun _ => frame k p) *
      SeibergWitten.areaComponent frame sphereCoords (k + 1) (k + 2) p = m * (16 * π)⁻¹ := by
    intro p
    simp only [angularForm_circlePow, areaComponent_sphereCoords]
    rw [show (∑ k : Fin 3, (m : ℝ) * sphereCoords p k / (4 * π) * (sphereCoords p k / 4)) =
      m * (16 * π)⁻¹ * ∑ k : Fin 3, sphereCoords p k ^ 2 from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by field_simp; ring, sum_sq_sphereCoords, mul_one]
  simp only [hint, integral_const, smul_eq_mul]
  ring

/-- A periodic domain of the diagram is a multiple of the annulus. -/
theorem exists_eq_annulus_mul {φ : Space → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircles)
      (Manifold3.circleSet upperCircles) {basepoint} φ) :
    ∃ m : ℤ, ∀ y ∈ (lower ∩ upper) \
      (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles),
      φ y = m * annulus y := by
  obtain ⟨hconst, hbase, -⟩ := hφ
  let S := (lower ∩ upper) \
    (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles)
  -- the part over an open half circle is connected
  have hpre : ∀ a : ℝ, (a = 0 ∨ a = -π) → ∀ y ∈ S, (∃ t ∈ Ioo a (a + π), y.2 = Circle.exp t) →
      φ y = φ (equator (Circle.exp (a + π / 2)) 1) := by
    intro a ha y hy ⟨t, ht, hyt⟩
    let Q := (fun q : ℝ × Circle => equator (Circle.exp q.1) q.2) '' (Ioo a (a + π) ×ˢ univ)
    have hQ : IsPreconnected Q := (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (continuous_equator.comp
        ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd)).continuousOn
    have hQS : Q ⊆ S := by
      rintro _ ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
      have him : ((Circle.exp r : Circle) : ℂ).im ≠ 0 := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        rcases ha with rfl | rfl
        · exact (Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2])).ne'
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hr.2]) hr.1).ne
      refine ⟨equator_mem _ _, ?_⟩
      rintro (hm | hm) <;> obtain ⟨_, v, hv⟩ := Manifold3.mem_circleSet.1 hm
      · have h2 : (1 : Circle) = Circle.exp r := congrArg Prod.snd hv
        exact him (by rw [← h2]; simp)
      · have h2 : Circle.exp π = Circle.exp r := congrArg Prod.snd hv
        exact him (by rw [← h2]; simp)
    have hmem : equator (Circle.exp (a + π / 2)) 1 ∈ Q :=
      ⟨(a + π / 2, 1), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩, rfl⟩
    have hyQ : y ∈ Q := ⟨(t, angle y), ⟨ht, trivial⟩, by
      show equator (Circle.exp t) (angle y) = y
      rw [← hyt]
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [coe_equator_fst, coe_angle hy.1]
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact (le_antisymm hy.1.1 hy.1.2).symm⟩
    exact hconst _ (hQS hmem) _ (hQ.subset_connectedComponentIn hmem hQS hyQ)
  refine ⟨φ (equator (Circle.exp (-(π / 2))) 1), fun y hy => ?_⟩
  obtain him | him := (im_ne_zero_of_mem hy).lt_or_gt
  · rw [hpre (-π) (Or.inr rfl) y hy ⟨Complex.arg (y.2 : ℂ),
      ⟨Complex.neg_pi_lt_arg _, by linarith [Complex.arg_neg_iff.2 him]⟩,
      (Circle.exp_arg y.2).symm⟩]
    simp only [annulus, if_pos him, mul_one]
    congr 3
    ring
  · have hnn : 0 < Complex.arg (y.2 : ℂ) := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => him.ne' ?_
      exact (Complex.arg_eq_zero_iff.1 h.symm).2
    have hlt : Complex.arg (y.2 : ℂ) < 0 + π := by
      rw [zero_add]
      exact lt_of_le_of_ne (Complex.arg_le_pi _) fun h => him.ne' (Complex.arg_eq_pi_iff.1 h).2
    rw [hpre 0 (Or.inl rfl) y hy ⟨_, ⟨hnn, hlt⟩, (Circle.exp_arg y.2).symm⟩, zero_add,
      hbase _ rfl]
    simp only [annulus, if_neg him.not_gt, mul_zero]

/-- A periodic domain `m` times the annulus pairs with the class of the field to `m` times one
positive number. -/
theorem exists_pos_hasChernPairing_radialClass : ∃ c : ℝ, 0 < c ∧ ∀ (φ : Space → ℤ) (m k : ℤ),
    (∀ y ∈ (lower ∩ upper) \ (Manifold3.circleSet lowerCircles ∪
      Manifold3.circleSet upperCircles), φ y = m * annulus y) →
    HasChernPairing orientation lower upper lowerCircles upperCircles φ radialClass k →
    (k : ℝ) = m * c := by
  obtain ⟨c, hc, hdeg⟩ := exists_pos_degree_radialField
  refine ⟨2 * c, by positivity, fun φ m k hm hk => ?_⟩
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, ej⟩ := isDual_annulus
  have hd : HasChernPairing.IsDual lower upper lowerCircles upperCircles φ (circlePow m) := by
    have hexp : ∀ (p : Space) (a : ℝ), (p.2 : ℂ) = (Circle.exp (2 * π * a) : ℂ) →
        circlePow m p = (Circle.exp (2 * π * (m * a)) : ℂ) := fun p a h => by
      rw [circlePow, Circle.ext h, ← Circle.exp_zsmul, zsmul_eq_mul]
      congr 2
      ring
    refine ⟨F₁, F₂, fun y => m * f₁ y, fun y => m * f₂ y, hF₁, hF₂, continuousOn_const.mul hc₁,
      continuousOn_const.mul hc₂, fun y hy => hexp y _ (e₁ y hy), fun y hy => hexp y _ (e₂ y hy),
      fun y hy => ?_⟩
    rw [← mul_sub, ej y hy, hm y hy, Int.cast_mul]
  obtain ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, hdual, hk⟩ := hk
  have hp1 : ∀ p, ‖circlePow m p‖ = 1 := fun p => Circle.norm_coe _
  obtain ⟨f, hf, hfθ⟩ := exists_lift_of_isDual hθ.continuous (contMDiff_circlePow m).continuous
    hθ1 hp1 hdual hd
  have : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize Space
  have e1 : SeibergWitten.IsTuraevClass.degree orientation he (circlePow m) u =
      SeibergWitten.IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow m)
        radialField :=
    (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous orientation he ho
      (contMDiff_circlePow m) hp1 hus hu.2.1 contMDiff_radialField radialField_ne_zero
      (Quotient.exact hs)).trans
      (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames orientation he ho
        isLocalFrameOn_frame (fun _ => rfl) (contMDiff_circlePow m) hp1 contMDiff_radialField
        radialField_ne_zero)
  rw [SeibergWitten.degree_eq_of_lift orientation he ho hθ (contMDiff_circlePow m) hp1 hf hfθ
    hus hu.2.1, e1, hdeg] at hk
  linarith

/-- A periodic domain with pairing zero for the class of the field vanishes on the surface off
the circles. -/
theorem eq_zero_of_hasChernPairing_radialClass {φ : Space → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircles)
      (Manifold3.circleSet upperCircles) {basepoint} φ)
    (hk : HasChernPairing orientation lower upper lowerCircles upperCircles φ radialClass 0)
    {y : Space} (hy : y ∈ (lower ∩ upper) \
      (Manifold3.circleSet lowerCircles ∪ Manifold3.circleSet upperCircles)) : φ y = 0 := by
  obtain ⟨m, hm⟩ := exists_eq_annulus_mul hφ
  obtain ⟨c, hc, hck⟩ := exists_pos_hasChernPairing_radialClass
  have h := hck φ m 0 hm hk
  rw [Int.cast_zero] at h
  have : m = 0 := by exact_mod_cast (mul_eq_zero.1 h.symm).resolve_right hc.ne'
  rw [hm y hy, this, zero_mul]

/-- The sphere made of the annulus and the two discs has a positive value of the first Chern
class of the field, with the orientation of the annulus from the surface. -/
theorem pos_of_hasChernPairing_annulus_radialClass {k : ℤ}
    (hk : HasChernPairing orientation lower upper lowerCircles upperCircles annulus radialClass
      k) : 0 < k := by
  obtain ⟨c, hc, hck⟩ := exists_pos_hasChernPairing_radialClass
  have h := hck annulus 1 k (fun y _ => (one_mul _).symm) hk
  rw [Int.cast_one, one_mul] at h
  have : (0 : ℝ) < k := h ▸ hc
  exact_mod_cast this

/-- The diagram is weakly admissible for the class of the field. -/
theorem isWeaklyAdmissible_radialClass : IsWeaklyAdmissible orientation lower upper lowerCircles
    upperCircles basepoint radialClass :=
  fun _ hφ ⟨_, hy, hne⟩ hk => absurd (eq_zero_of_hasChernPairing_radialClass hφ hk hy) hne

end SphereCircleModel

end HeegaardFloer
