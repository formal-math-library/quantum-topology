/-
Tubes of the great circle of the 3-sphere: framing and orientation read in the group.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.GreatCircleGroup
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# Tubes of the great circle

For an arbitrary tube `T` of the great circle `Knot.SphereTube.greatCircle` this file relates the
framing and the orientation of `T` to the integers of its parallel and of its meridian in the
group of the great circle.

* `Knot.SphereTube.tube_isZeroFramed_iff`: the `k` times twisted tube is zero-framed exactly for
  `k = 0`.
* `Knot.SphereTube.groupEquiv_conj_tubeLoop`: the loops on the boundary torus of the conjugate of
  the `k` times twisted tube; its meridian has integer `-1`.
* `Knot.SphereTube.groupEquiv_parallel_of_isZeroFramed`: the parallel of a zero-framed tube has
  integer `0`.
* `Knot.SphereTube.groupEquiv_meridian_of_frameDet_pos`, `…_neg`: the meridian of a tube has
  integer `1` or `-1` according to the sign of the frame determinant of the tube at the origin.
* `Knot.SphereTube.groupEquiv_meridian_of_preservesOrientation`: the meridian of a tube that
  preserves orientation has integer `1`.
-/

open scoped Manifold ContDiff
open unitInterval Metric

namespace Knot

namespace SphereTube

/-- A tube of the great circle is zero-framed exactly when its parallel has integer `0` in the
group of the great circle. -/
theorem isZeroFramed_iff (T : Tube greatCircle) :
    T.IsZeroFramed ↔ Sphere3.groupEquivOfEq (range_greatCircle 0) (T.framingBase 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) = 1 := by
  unfold Tube.IsZeroFramed Tube.parallelHomology
  rw [Fin.forall_fin_one, ← MonoidHom.mem_ker, Abelianization.ker_of,
    Sphere3.commutator_eq_bot (range_greatCircle 0), Subgroup.mem_bot, MulEquiv.map_eq_one_iff]

/-- The integer of the parallel of the `k` times twisted tube, in the complement of the
component, is `k`. -/
theorem groupEquivOfEq_parallelLoop_tube (k : ℤ) :
    Sphere3.groupEquivOfEq (range_greatCircle 0) ((tube k).framingBase 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((tube k).parallelLoop 0))) =
      Multiplicative.ofAdd k := by
  refine (Sphere3.groupEquivOfEq_eq_iff (range_greatCircle 0) _
    ⟨fun s => k * (2 * Real.pi * s), by fun_prop⟩
    (fun _ => (Real.sqrt 2)⁻¹) (fun _ => by positivity) (fun s => ?_) (fun s => ?_) k).2 ?_
  · show tubeFun k (2 * Real.pi * s, 1) 2 = _
    have h := tubeFun_exp_apply_two k (2 * Real.pi * s) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, add_zero] at h
    rw [h]
    rfl
  · show tubeFun k (2 * Real.pi * s, 1) 3 = _
    have h := tubeFun_exp_apply_three k (2 * Real.pi * s) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, add_zero] at h
    rw [h]
    rfl
  · show (k : ℝ) * (2 * Real.pi * ((1 : I) : ℝ)) = k * (2 * Real.pi * ((0 : I) : ℝ)) +
      k * (2 * Real.pi)
    simp

/-- The `k` times twisted tube of the great circle is zero-framed exactly for `k = 0`. -/
theorem tube_isZeroFramed_iff (k : ℤ) : (tube k).IsZeroFramed ↔ k = 0 := by
  rw [isZeroFramed_iff, groupEquivOfEq_parallelLoop_tube]
  exact ⟨fun h => by simpa using congrArg Multiplicative.toAdd h, fun h => by rw [h]; rfl⟩

/-- Two tubes of the great circle with the same parallel are zero-framed together. -/
theorem isZeroFramed_congr (T T' : Tube greatCircle) (h : ∀ t : ℝ, T 0 (t, 1) = T' 0 (t, 1)) :
    T.IsZeroFramed ↔ T'.IsZeroFramed := by
  rw [isZeroFramed_iff, isZeroFramed_iff,
    Sphere3.groupEquivOfEq_congr (range_greatCircle 0) (range_greatCircle 0) (T.parallelLoop 0)
      (T'.parallelLoop 0) fun s => h _]

/-- The conjugate of the `k` times twisted tube of the great circle, the tube
`(t, w) ↦ tube k (t, conj w)`, is zero-framed exactly for `k = 0`. -/
theorem conj_tube_isZeroFramed_iff (k : ℤ) : (tube k).conj.IsZeroFramed ↔ k = 0 :=
  (isZeroFramed_congr _ _ fun t => by simp).trans (tube_isZeroFramed_iff k)

/-- A loop in the complement of the great circle that runs along the curve
`s ↦ (tube k).conj (2π q s, e^{2π i p s})` on the boundary torus of the conjugate of the `k`
times twisted tube has integer `-p + k q`: the meridian of the conjugate tube runs the other
way. -/
theorem groupEquiv_conj_tubeLoop (k p q : ℤ) {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      (tube k).conj 0
        (q * (2 * Real.pi * s), Complex.exp (p * (2 * Real.pi * s) * Complex.I))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-p + k * q) := by
  refine groupEquiv_tubeLoop k (-p) q γ fun s => ?_
  rw [hγ s, Tube.conj_apply, ← Complex.exp_conj]
  show tubeMap k _ = tubeMap k _
  congr 3
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  push_cast
  ring

/-- For a zero-framed tube of the great circle, a loop of the complement that runs once along
the parallel `s ↦ T 0 (2π s, 1)` has integer `0`. -/
theorem groupEquiv_parallel_of_isZeroFramed (T : Tube greatCircle) (hT : T.IsZeroFramed)
    {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * s, 1)) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  rw [← (isZeroFramed_iff T).1 hT]
  exact Sphere3.groupEquivOfEq_congr carrier_greatCircle (range_greatCircle 0) γ
    (T.parallelLoop 0) hγ

/-- The last two coordinates of a point of `ℝ⁴`, read as a complex number: a continuous linear
map. -/
noncomputable def lastCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4)))

theorem lastCoords_apply (y : EuclideanSpace ℝ (Fin 4)) : lastCoords y = ⟨y 2, y 3⟩ := rfl

/-- The value and the derivative along the core of the parametrization of a tube of the great
circle at the origin: the point `(1, 0, 0, 0)` and the vector `(0, 1, 0, 0)`. -/
theorem coe_zero_and_fderiv (T : Tube greatCircle) :
    (T 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) = !₂[1, 0, 0, 0] ∧
      fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) (1, 0) = !₂[0, 1, 0, 0] := by
  set f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))
    with hfdef
  have hcore : ∀ t : ℝ, f (t, 0) = !₂[Real.cos t, Real.sin t, 0, 0] := fun t => by
    show ((T 0 (t, 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
    rw [T.core, coe_greatCircle]
  refine ⟨by simpa using hcore 0, ?_⟩
  have hf : HasFDerivAt f (fderiv ℝ f (0, 0)) ((0 : ℝ), (0 : ℂ)) :=
    (((T.contDiff_coe 0).differentiable (by simp)) _).hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => (t, (0 : ℂ))) ((1 : ℝ), (0 : ℂ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  have hd : HasDerivAt (f ∘ fun t : ℝ => (t, (0 : ℂ))) (fderiv ℝ f (0, 0) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℂ))) (0 : ℝ) hf hcurve
  have hj : ∀ j : Fin 4, HasDerivAt (fun t : ℝ => (f (t, 0)) j)
      ((fderiv ℝ f (0, 0) (1, 0)) j) 0 := fun j => by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y j)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        ((f ∘ fun t : ℝ => (t, (0 : ℂ))) 0) :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    exact hp.comp_hasDerivAt (0 : ℝ) hd
  ext j
  fin_cases j
  · have h1 : HasDerivAt (fun t : ℝ => (f (t, 0)) 0) (-Real.sin 0) 0 := by
      simp only [hcore]
      simpa using Real.hasDerivAt_cos 0
    simpa using (hj 0).unique h1
  · have h1 : HasDerivAt (fun t : ℝ => (f (t, 0)) 1) (Real.cos 0) 0 := by
      simp only [hcore]
      simpa using Real.hasDerivAt_sin 0
    simpa using (hj 1).unique h1
  · have h1 : HasDerivAt (fun t : ℝ => (f (t, 0)) 2) 0 0 := by
      simp only [hcore]
      simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    simpa using (hj 2).unique h1
  · have h1 : HasDerivAt (fun t : ℝ => (f (t, 0)) 3) 0 0 := by
      simp only [hcore]
      simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    simpa using (hj 3).unique h1

/-- The frame determinant of a tube of the great circle at the origin is the determinant of the
last two coordinates of the derivatives in the two disc directions. -/
theorem frameDet_zero (T : Tube greatCircle) :
    Tube.frameDet (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) =
      (fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) (0, 1)) 2 *
          (fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) (0, Complex.I)) 3 -
        (fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) (0, 1)) 3 *
          (fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) (0, Complex.I)) 2 := by
  obtain ⟨h0, h1⟩ := coe_zero_and_fderiv T
  unfold Tube.frameDet
  beta_reduce
  rw [h0, h1, Tube.det_rows]
  simp

/-- The data for the index lemma attached to a tube `T` of the great circle: the last two
coordinates of the disc `w ↦ T 0 (0, w)` form a continuous map of the plane that vanishes only
at the origin and is differentiable there. -/
theorem disc_hasFDerivAt (T : Tube greatCircle) :
    Continuous (fun w : ℂ => lastCoords (T 0 (0, w) : EuclideanSpace ℝ (Fin 4))) ∧
      lastCoords (T 0 (0, 0) : EuclideanSpace ℝ (Fin 4)) = 0 ∧
      (∀ w : ℂ, w ≠ 0 → lastCoords (T 0 (0, w) : EuclideanSpace ℝ (Fin 4)) ≠ 0) ∧
      HasFDerivAt (fun w : ℂ => lastCoords (T 0 (0, w) : EuclideanSpace ℝ (Fin 4)))
        (lastCoords.comp ((fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℂ))) 0 := by
  set f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))
    with hfdef
  have hf : HasFDerivAt f (fderiv ℝ f (0, 0)) ((0 : ℝ), (0 : ℂ)) :=
    (((T.contDiff_coe 0).differentiable (by simp)) _).hasFDerivAt
  refine ⟨lastCoords.continuous.comp ((T.contDiff_coe 0).continuous.comp (by fun_prop)),
    ?_, ?_, ?_⟩
  · rw [(coe_zero_and_fderiv T).1, lastCoords_apply]
    simp
    rfl
  · intro w hw h
    have hmem : T 0 (0, w) ∈ greatCircle.complement := T.mem_complement 0 0 hw
    have hmem' : T 0 (0, w) ∈ greatCircle.carrierᶜ := hmem
    rw [carrier_greatCircle] at hmem'
    rw [lastCoords_apply] at h
    exact hmem' ⟨congrArg Complex.re h, congrArg Complex.im h⟩
  · exact lastCoords.hasFDerivAt.comp (0 : ℂ)
      (hf.comp (0 : ℂ) (hasFDerivAt_prodMk_right (0 : ℝ) (0 : ℂ)))

/-- For a tube of the great circle whose frame determinant at the origin is positive, a loop of
the complement that runs once around the meridian `s ↦ T 0 (0, e^{2π i s})` has integer `1`. -/
theorem groupEquiv_meridian_of_frameDet_pos (T : Tube greatCircle)
    (hT : 0 < Tube.frameDet (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0))
    {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 := by
  obtain ⟨hc, h0, hne, hD⟩ := disc_hasFDerivAt T
  rw [frameDet_zero] at hT
  refine Sphere3.groupEquivOfEq_of_hasFDerivAt_pos carrier_greatCircle hc h0
    (fun w hw _ => hne w hw) hD hT γ fun s => ?_
  rw [lastCoords_apply]
  show _ = (⟨(T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))).1 2,
    (T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))).1 3⟩ : ℂ)
  rw [← hγ s]
  rfl

/-- For a tube of the great circle whose frame determinant at the origin is negative, a loop of
the complement that runs once around the meridian `s ↦ T 0 (0, e^{2π i s})` has integer `-1`. -/
theorem groupEquiv_meridian_of_frameDet_neg (T : Tube greatCircle)
    (hT : Tube.frameDet (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (0, 0) < 0)
    {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (-1) := by
  obtain ⟨hc, h0, hne, hD⟩ := disc_hasFDerivAt T
  rw [frameDet_zero] at hT
  refine Sphere3.groupEquivOfEq_of_hasFDerivAt_neg carrier_greatCircle hc h0
    (fun w hw _ => hne w hw) hD hT γ fun s => ?_
  rw [lastCoords_apply]
  show _ = (⟨(T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))).1 2,
    (T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))).1 3⟩ : ℂ)
  rw [← hγ s]
  rfl

/-- For a tube of the great circle that preserves orientation, the 3-sphere being oriented as
the boundary of the unit ball, a loop of the complement that runs once around the meridian
`s ↦ T 0 (0, e^{2π i s})` has integer `1`. -/
theorem groupEquiv_meridian_of_preservesOrientation (T : Tube greatCircle)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {x : greatCircle.complement} (γ : Path x x)
    (hγ : ∀ s : I, ((γ s : greatCircle.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))) :
    groupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 :=
  groupEquiv_meridian_of_frameDet_pos T ((Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0))
    γ hγ

end SphereTube

end Knot
