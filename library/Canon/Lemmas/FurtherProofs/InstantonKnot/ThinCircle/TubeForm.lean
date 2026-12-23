/-
Connections in the coordinates of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy

/-!
# Connections in the coordinates of a flat tube

In the coordinates of a flat tube a connection is a one-form on a part of Euclidean four-space with
values in the imaginary quaternions, which has the period of the tube in the first variable.  The
coordinates are conformal, so the squares of the curvature and of its self-dual part change by a
power of the scale only.

## Main definitions

* `FurtherProofs.InstantonKnot.tubePoint`: the coordinates as a point of Euclidean space.
* `FurtherProofs.InstantonKnot.FlatTube.form`: a connection as a form.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.isConnectionOn_form`: the form is smooth.
* `FurtherProofs.InstantonKnot.FlatTube.curvatureSq_form`,
  `FurtherProofs.InstantonKnot.FlatTube.selfDualSq_form`: the curvature and its self-dual part.
* `FurtherProofs.InstantonKnot.FlatTube.form_gaugeTransform`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The coordinates of a tube as a point of Euclidean space. -/
def tubePoint (x : EuclideanSpace ℝ (Fin 4)) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (x 0, WithLp.toLp 2 fun i => x i.succ)

/-- The coordinates of a tube as a linear equivalence. -/
def tubeEquiv : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).trans
    ((Fin.consEquivL ℝ fun _ : Fin 4 => ℝ).symm.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm))

theorem tubeEquiv_apply (x : EuclideanSpace ℝ (Fin 4)) : tubeEquiv x = tubePoint x := rfl

theorem tubePoint_tubeEquiv_symm (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    tubePoint (tubeEquiv.symm v) = v := tubeEquiv.apply_symm_apply v

theorem tubePoint_single (i : Fin 4) : tubePoint (EuclideanSpace.single i 1) = tubeVec i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · ext j <;> simp [tubePoint, tubeVec]
  · ext m <;> simp [tubePoint, tubeVec]

theorem tubePoint_add_single (x : EuclideanSpace ℝ (Fin 4)) (s : ℝ) :
    tubePoint (x + EuclideanSpace.single 0 s) = ((tubePoint x).1 + s, (tubePoint x).2) := by
  ext j <;> simp [tubePoint]

theorem tubeEquiv_symm_add (v : ℝ × EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    tubeEquiv.symm (v.1 + s, v.2) = tubeEquiv.symm v + EuclideanSpace.single 0 s := by
  rw [tubeEquiv.symm_apply_eq, tubeEquiv_apply, tubePoint_add_single, tubePoint_tubeEquiv_symm]

theorem isOpen_preimage_tubeDomain (σ ρ : ℝ) : IsOpen (tubePoint ⁻¹' tubeDomain σ ρ) :=
  (isOpen_tubeDomain σ ρ).preimage tubeEquiv.continuous

/-- Linear maps which agree on the coordinate vectors are equal. -/
theorem clm_ext_single {L L' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
    (h : ∀ i, L (EuclideanSpace.single i 1) = L' (EuclideanSpace.single i 1)) : L = L' :=
  ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i => by simpa using h i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ}

namespace FlatTube

/-- A connection as a form in the coordinates of a tube. -/
def form (U : FlatTube T ℓ c σ ρ) (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
  let p := U.map (tubePoint x)
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight
    (c • ∑ j, T.turn U.gauge p i j • (F.potential U.gauge j p + F.turn U.gauge p (A p j)))

variable (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {w : M → ℍ[ℝ]} {x : EuclideanSpace ℝ (Fin 4)}

theorem form_apply (hx : tubePoint x ∈ tubeDomain σ ρ) (v : EuclideanSpace ℝ (Fin 4)) :
    U.form F A x v =
      ∑ i, v i • c • F.localForm U.gauge A i ⟨U.map (tubePoint x), U.map_mem hx⟩ :=
  (_root_.sum_apply _ _ _).trans rfl

theorem form_single (hx : tubePoint x ∈ tubeDomain σ ρ) (i : Fin 4) :
    U.form F A x (EuclideanSpace.single i 1) =
      c • F.localForm U.gauge A i ⟨U.map (tubePoint x), U.map_mem hx⟩ := by
  rw [U.form_apply hx]
  simp [PiLp.single_apply]

/-- The form has the period of the tube. -/
theorem form_add_period (hx : tubePoint x ∈ tubeDomain σ ρ) :
    U.form F A (x + EuclideanSpace.single 0 ℓ) = U.form F A x := by
  have h1 := U.map_add_period hx 1
  rw [Int.cast_one, one_mul] at h1
  rw [form, form, tubePoint_add_single, h1]

/-- The coordinates are smooth. -/
theorem contMDiffAt_map_tubePoint (hx : tubePoint x ∈ tubeDomain σ ρ) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ (fun y => U.map (tubePoint y)) x :=
  (U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds hx)).comp x
    tubeEquiv.contDiff.contMDiff.contMDiffAt

/-- The derivative of the coordinates. -/
theorem mfderiv_map_tubePoint (hx : tubePoint x ∈ tubeDomain σ ρ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I (fun y => U.map (tubePoint y)) x
      (EuclideanSpace.single i 1) = c • T.gauge U.gauge i (U.map (tubePoint x)) := by
  have h0 := U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds hx)
  have h := ((h0.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    tubeEquiv.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] E => L (EuclideanSpace.single i 1))
    h).trans ?_
  rw [← U.mfderiv_map i hx, ← tubePoint_single]
  rfl

/-- **The form of a gauge transform.** -/
theorem form_gaugeTransform (hx : tubePoint x ∈ tubeDomain σ ρ)
    (hw : F.IsSmoothAt w (U.map (tubePoint x))) (h0 : w (U.map (tubePoint x)) ≠ 0) :
    U.form F (F.gaugeTransform w A) x =
      gaugeForm (fun y => F.read U.gauge w (U.map (tubePoint y))) (U.form F A) x := by
  have hr : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read U.gauge w) (U.map (tubePoint x)) :=
    (MetricBundle.isDiffAt_iff (U.map_mem hx)).1 hw.isDiffAt
  refine clm_ext_single fun i => ?_
  have h1 : fderiv ℝ (fun y => F.read U.gauge w (U.map (tubePoint y))) x
      (EuclideanSpace.single i 1) = c • frameDeriv (T.gaugeFrame U.gauge) i
        (fun y => F.read U.gauge w y) ⟨U.map (tubePoint x), U.map_mem hx⟩ := by
    have h2 := (hr.hasMFDerivAt.comp x
      ((U.contMDiffAt_map_tubePoint hx).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at h2
    refine (DFunLike.congr_fun h2 (EuclideanSpace.single i 1)).trans ((congrArg
      (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read U.gauge w) (U.map (tubePoint x)))
        (U.mfderiv_map_tubePoint hx i)).trans ((map_smul _ _ _).trans (congrArg (c • ·) ?_)))
    exact (map_sum _ _ _).trans ((Finset.sum_congr rfl fun j _ => map_smul _ _ _).trans
      (T.frameDeriv_gaugeFrame U.gauge (x := ⟨_, U.map_mem hx⟩) hr i).symm)
  rw [U.form_single hx, QuaternionBundle.localForm_gaugeTransform hw.isDiffAt h0,
    gaugeForm_apply, h1, U.form_single hx, PropertyP.gaugeTransform]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc]

variable [FiniteDimensional ℝ E]

/-- **The form is smooth**, with imaginary values. -/
theorem isConnectionOn_form (hA : F.IsConnection A) :
    IsConnectionOn (U.form F A) (tubePoint ⁻¹' tubeDomain σ ρ) := by
  refine ⟨fun x hx => (ContDiffAt.sum fun i _ => ?_).contDiffWithinAt, fun x v hx => ?_⟩
  · have h1 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p => ∑ j, T.turn U.gauge p i j •
        (F.potential U.gauge j p + F.turn U.gauge p (A p j))) (T.source U.gauge) := by
      refine ((F.contMDiffOn_potential U.gauge i).add ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i :
        (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ]).contMDiff.comp_contMDiffOn
          (hA.1 U.gauge))).congr fun p _ => ?_
      simp only [smul_add, Finset.sum_add_distrib]
      rfl
    have h2 := (h1.contMDiffAt ((T.isOpen_source _).mem_nhds (U.map_mem hx))).comp x
      (U.contMDiffAt_map_tubePoint hx)
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 4)) ℍ[ℝ]
      (EuclideanSpace.proj i)).contDiff.contDiffAt.comp x (h2.contDiffAt.const_smul c)
  · rw [U.form_apply hx]
    simp [Fin.sum_univ_four, QuaternionBundle.re_localForm hA.2]

variable [BoundarylessManifold I M]

/-- The curvature of the form is that of the connection in the gauge. -/
theorem formCurvature_form (hA : F.IsConnection A) (hx : tubePoint x ∈ tubeDomain σ ρ)
    (i j : Fin 4) : formCurvature (U.form F A) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = c ^ 2 • curvature (T.isLocalFrameOn_gaugeFrame U.gauge)
        (F.localForm U.gauge A) i j ⟨U.map (tubePoint x), U.map_mem hx⟩ := by
  have hd : DifferentiableAt ℝ (U.form F A) x := ((U.isConnectionOn_form hA).contDiffOn.contDiffAt
    ((isOpen_preimage_tubeDomain σ ρ).mem_nhds hx)).differentiableAt (by simp)
  have h1 (i j : Fin 4) : fderiv ℝ (fun v => U.form F A (tubeEquiv.symm v)
      (EuclideanSpace.single j 1)) (tubePoint x) (tubeVec i) =
        fderiv ℝ (U.form F A) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have h2 := tubeEquiv.symm.comp_right_fderiv (x := tubePoint x)
      (f := fun y => U.form F A y (EuclideanSpace.single j 1))
    have h3 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)).fderiv
    rw [← tubeEquiv_apply, tubeEquiv.symm_apply_apply, h3] at h2
    refine (DFunLike.congr_fun h2 (tubeVec i)).trans ?_
    rw [← tubePoint_single, ← tubeEquiv_apply]
    simp
  rw [U.curvature_localForm hA.1 hx (b := fun i v => U.form F A (tubeEquiv.symm v)
    (EuclideanSpace.single i 1)) fun i v hv => ?_, h1, h1]
  · rfl
  · rw [U.form_single (by rwa [tubePoint_tubeEquiv_symm])]
    simp only [tubePoint_tubeEquiv_symm]

private theorem norm_sq_smul_sq (c : ℝ) (q : ℍ[ℝ]) : ‖c ^ 2 • q‖ ^ 2 = c ^ 4 * ‖q‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (sq_nonneg c)]
  ring

/-- **The square of the curvature of the form.** -/
theorem curvatureSq_form (hA : F.IsConnection A) (hx : tubePoint x ∈ tubeDomain σ ρ) :
    curvatureSq (U.form F A) x = 2 * c ^ 4 * F.energyDensity A (U.map (tubePoint x)) := by
  simp only [curvatureSq, U.formCurvature_form hA hx, norm_sq_smul_sq, ← Finset.mul_sum]
  rw [← two_mul_energyDensity, QuaternionBundle.energyDensity_localForm (hA.1.isDiffAt _)]
  ring

/-- **The square of the self-dual part of the curvature of the form.** -/
theorem selfDualSq_form (hA : F.IsConnection A) (hx : tubePoint x ∈ tubeDomain σ ρ) :
    selfDualSq (U.form F A) x =
      c ^ 4 * ∑ i, ‖F.selfDualCurvature A i (U.map (tubePoint x))‖ ^ 2 := by
  rw [← QuaternionBundle.sum_norm_selfDualCurvature_localForm_sq hA ⟨_, U.map_mem hx⟩,
    Finset.mul_sum]
  simp only [selfDualSq, selfDual, U.formCurvature_form hA hx, ← smul_add, norm_sq_smul_sq]
  rfl

end FlatTube

end FurtherProofs.InstantonKnot
