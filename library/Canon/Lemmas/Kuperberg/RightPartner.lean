/-
A framing which is the left-invariant field in a ball has a partner which never points against the
right-invariant field there.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.Kuperberg.SphereChartCombing
import Canon.Lemmas.Port.Manifold.Open.Immersion
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ExtendConstant
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Rotor

/-!
# The right-invariant partner of a framing

Let the first vector of a framing be the left-invariant field of the 3-sphere on the unit ball of a
chart, read in the stereographic chart `Kuperberg.equatorChart`. Turning the framing inside the ball
gives another framing whose first vector never points against the right-invariant field.

At the point `v` of the chart the right-invariant frame is the left-invariant one, turned by the
quaternion `Kuperberg.partnerQuaternion 1 v`. Near the boundary of the ball the framing is turned by
`Kuperberg.partnerQuaternion s v` with `s` going to `0`, where this quaternion is a real number.

## Main results

* `Kuperberg.exists_rightPartner`: the second framing.
* `Supplements.exists_rightPartner_apply`: the second framing as a turn of the first.
-/

open Set Metric Module Manifold FurtherProofs.KuperbergFramed Manifold3.KKT
open Kuperberg.IsPresentedFraming (modelCombing)
open scoped ContDiff Topology Quaternion

noncomputable section

namespace Kuperberg

/-! ### Rotations -/

/-- A quaternion with continuous coordinates is continuous. -/
theorem continuous_quaternion {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]}
    (h0 : Continuous fun x => (f x).re) (h1 : Continuous fun x => (f x).imI)
    (h2 : Continuous fun x => (f x).imJ) (h3 : Continuous fun x => (f x).imK) : Continuous f := by
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    (g := Quaternion.linearIsometryEquivTuple.symm)
    (f := fun x => !₂[(f x).re, (f x).imI, (f x).imJ, (f x).imK])
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- The image of the first coordinate vector under the action of a quaternion. -/
theorem rotor_single_zero (q : ℍ[ℝ]) : rotor q (EuclideanSpace.single 0 1) =
    !₂[q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ + q.re * q.imK),
      2 * (q.imI * q.imK - q.re * q.imJ)] := by
  rw [rotor_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The scalar product of two images of the first coordinate vector. -/
theorem inner_rotor_single_zero (p q : ℍ[ℝ]) :
    inner ℝ (rotor p (EuclideanSpace.single 0 1)) (rotor q (EuclideanSpace.single 0 1)) =
      2 * ((star p * q).re ^ 2 + (star p * q).imI ^ 2) -
        Quaternion.normSq p * Quaternion.normSq q := by
  rw [rotor_single_zero, rotor_single_zero, Quaternion.normSq_def', Quaternion.normSq_def']
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The rotation `w ↦ q w q⁻¹` of three-space. -/
def quaternionTurn (q : ℍ[ℝ]) : EndThree := (Quaternion.normSq q)⁻¹ • rotor q

/-- The rotation has determinant one. -/
theorem det_quaternionTurn {q : ℍ[ℝ]} (hq : q ≠ 0) : (quaternionTurn q).det = 1 := by
  have h1 := det_rotor q
  rw [ContinuousLinearMap.det] at h1
  change LinearMap.det ((Quaternion.normSq q)⁻¹ • (rotor q : VecThree →ₗ[ℝ] VecThree)) = 1
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, h1, ← mul_pow,
    inv_mul_cancel₀ (Quaternion.normSq_ne_zero.2 hq), one_pow]

/-- A real number acts by its square. -/
theorem rotor_coe (r : ℝ) : rotor (r : ℍ[ℝ]) = r ^ 2 • (1 : EndThree) := by
  ext1 w
  refine imag_injective ?_
  rw [imag_rotor]
  ext <;> simp <;> ring

/-- A real number does not rotate. -/
theorem quaternionTurn_coe {r : ℝ} (hr : r ≠ 0) : quaternionTurn (r : ℍ[ℝ]) = 1 := by
  rw [quaternionTurn, rotor_coe, Quaternion.normSq_coe, smul_smul, inv_mul_cancel₀
    (pow_ne_zero 2 hr), one_smul]

/-- A real factor does not change the rotation. -/
theorem quaternionTurn_smul {r : ℝ} (hr : r ≠ 0) (q : ℍ[ℝ]) :
    quaternionTurn (r • q) = quaternionTurn q := by
  have h : rotor (r • q) = r ^ 2 • rotor q := by
    rw [← Quaternion.coe_mul_eq_smul, rotor_mul, rotor_coe]
    rfl
  rw [quaternionTurn, h, Quaternion.normSq_smul, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 hr), one_mul, quaternionTurn]

/-- The rotation depends continuously on the quaternion. -/
theorem continuousOn_quaternionTurn : ContinuousOn quaternionTurn {0}ᶜ :=
  (Quaternion.continuous_normSq.continuousOn.inv₀ fun _ hx => Quaternion.normSq_ne_zero.2 hx).smul
    continuous_rotor.continuousOn

/-- A continuous family of quaternions gives a continuous family of rotations. -/
theorem continuous_quaternionTurn {X : Type*} [TopologicalSpace X] {f : X → ℍ[ℝ]}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous fun x => quaternionTurn (f x) :=
  continuousOn_quaternionTurn.comp_continuous hf h0

/-! ### The turn of the frame -/

/-- The quaternion which turns the frame at the point `v` of the chart. -/
def partnerQuaternion (s : ℝ) (v : VecThree) : ℍ[ℝ] :=
  ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - s ^ 2 / 4, -(s * v 0), s * v 1, -(s * v 2)⟩

variable {s : ℝ} {v : VecThree}

/-- The square of the norm of the quaternion. -/
theorem normSq_partnerQuaternion (s : ℝ) (v : VecThree) :
    Quaternion.normSq (partnerQuaternion s v) =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + s ^ 2 / 4) ^ 2 := by
  rw [Quaternion.normSq_def']
  simp only [partnerQuaternion]
  ring

/-- The quaternion vanishes only for `s = 0` at the centre of the chart. -/
theorem partnerQuaternion_ne_zero (h : v ≠ 0 ∨ s ≠ 0) : partnerQuaternion s v ≠ 0 := by
  rw [← Quaternion.normSq_ne_zero, normSq_partnerQuaternion]
  refine pow_ne_zero 2 (ne_of_gt ?_)
  rcases h with h | h
  · have h1 : 0 < ‖v‖ ^ 2 := by positivity
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    positivity
  · positivity

/-- For `s = 0` there is no rotation. -/
theorem quaternionTurn_partnerQuaternion_zero (h : v ≠ 0) :
    quaternionTurn (partnerQuaternion 0 v) = 1 := by
  have h1 := partnerQuaternion_ne_zero (s := 0) (.inl h)
  have h2 : partnerQuaternion 0 v = ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 0 ^ 2 / 4 : ℝ) : ℍ[ℝ]) :=
    Quaternion.ext _ _ rfl (neg_eq_zero.2 (zero_mul _)) (zero_mul _) (neg_eq_zero.2 (zero_mul _))
  rw [h2] at h1 ⊢
  exact quaternionTurn_coe fun h3 => h1 (by rw [h3]; rfl)

/-- The quaternion depends continuously on `s` and `v`. -/
theorem continuous_partnerQuaternion :
    Continuous fun x : ℝ × VecThree => partnerQuaternion x.1 x.2 := by
  have h (i : Fin 3) : Continuous fun x : ℝ × VecThree => x.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine continuous_quaternion ?_ ?_ ?_ ?_ <;> simp only [partnerQuaternion] <;> fun_prop

/-- The coordinates of the right-invariant field in the left-invariant frame. -/
theorem quatFrame_symm_rightCombing (v : VecThree) :
    (quatFrame (equatorChart v)).symm (mfderiv (𝓡 3) (𝓡 3) equatorChart v
      !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, v 2 - 2 * v 0 * v 1, -v 1 - 2 * v 0 * v 2]) =
    quaternionTurn (partnerQuaternion 1 v) (EuclideanSpace.single 0 1) := by
  have hD := (equatorChartDen_pos v).ne'
  have hw : (!₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, v 2 - 2 * v 0 * v 1,
      -v 1 - 2 * v 0 * v 2] : VecThree) =
      (v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4) • EuclideanSpace.single 0 (1 : ℝ) +
        (v 2 - 2 * v 0 * v 1) • EuclideanSpace.single 1 (1 : ℝ) +
        (-v 1 - 2 * v 0 * v 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 1 ^ 2 / 4 ≠ 0 := by positivity
  ext i
  rw [quatFrame_symm_apply, mvfderiv_coe_mfderiv_equatorChart, coe_equatorChart, hw,
    map_add, map_add, map_smul, map_smul, map_smul, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one, fderiv_equatorChartMap_single_two, quaternionTurn,
    smul_apply, normSq_partnerQuaternion, rotor_single_zero]
  simp only [partnerQuaternion]
  fin_cases i <;>
    simp [PiLp.inner_apply, Fin.sum_univ_four, quatMul_apply_zero, quatMul_apply_one,
      quatMul_apply_two, quatMul_apply_three, equatorChartMap_apply_zero,
      equatorChartMap_apply_one, equatorChartMap_apply_two, equatorChartMap_apply_three] <;>
    field_simp <;> ring

/-- The turned vector does not point against the right-invariant one if `s = 1` near the centre of
the ball. -/
theorem smul_quaternionTurn_ne (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : s = 1 ∨ 1 / 2 < ‖v‖) {a c : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) :
    c • quaternionTurn (partnerQuaternion s v) (EuclideanSpace.single 0 1) ≠
      -a • quaternionTurn (partnerQuaternion 1 v) (EuclideanSpace.single 0 1) := by
  intro h
  have hx : 0 < (star (partnerQuaternion s v) * partnerQuaternion 1 v).re := by
    have e : (star (partnerQuaternion s v) * partnerQuaternion 1 v).re =
        (‖v‖ ^ 2 - s ^ 2 / 4) * (‖v‖ ^ 2 - 1 / 4) + s * ‖v‖ ^ 2 := by
      have h1 (p q : ℍ[ℝ]) : (star p * q).re =
          p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by simp
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h1]
      simp only [partnerQuaternion]
      ring
    rw [e]
    rcases hs with rfl | h1
    · nlinarith [sq_nonneg (‖v‖ ^ 2 - 1 / 4), sq_nonneg ‖v‖]
    · have h2 : 1 / 4 < ‖v‖ ^ 2 := by nlinarith
      have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (by positivity)
  have hp : 0 < Quaternion.normSq (partnerQuaternion s v) :=
    Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.2 fun h0 => by simp [h0] at hx)
  have hq : 0 < Quaternion.normSq (partnerQuaternion 1 v) :=
    Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.2 fun h0 => by simp [h0] at hx)
  have hin := inner_rotor_single_zero (partnerQuaternion s v) (partnerQuaternion 1 v)
  have hpp := inner_rotor (partnerQuaternion s v) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  have hqq := inner_rotor (partnerQuaternion 1 v) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  set P := Quaternion.normSq (partnerQuaternion s v)
  set Q := Quaternion.normSq (partnerQuaternion 1 v)
  set u := rotor (partnerQuaternion s v) (EuclideanSpace.single 0 1)
  set w := rotor (partnerQuaternion 1 v) (EuclideanSpace.single 0 1)
  set x := star (partnerQuaternion s v) * partnerQuaternion 1 v
  have h' : (c * P⁻¹) • u = (-a * Q⁻¹) • w := by
    rw [mul_smul, mul_smul]
    exact h
  have h1 := congrArg (inner ℝ · w) h'
  have h2 := congrArg (fun x => inner ℝ x x) h'
  have e1 : inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 0 1) =
      (1 : ℝ) := by simp
  simp only [real_inner_smul_left, real_inner_smul_right] at h1 h2
  rw [hqq, e1] at h1 h2
  rw [hpp, e1] at h2
  rw [hin] at h1
  have h3 : c ^ 2 = a ^ 2 := by
    field_simp at h2
    linarith
  have h4 : c = a := by nlinarith
  subst h4
  have h5 : 0 < c * P⁻¹ := by positivity
  field_simp at h1
  nlinarith [sq_nonneg x.imI]

/-! ### The framing -/

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The differential of a map at a point, in the coordinates of a frame. -/
def chartReading (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (v : EuclideanSpace ℝ (Fin 3)) : EndThree :=
  LinearMap.toContinuousLinearMap
    ((F (χ v)).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) I χ v).toLinearMap)

/-- The differential is continuous. -/
theorem continuous_chartReading (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ) :
    Continuous (chartReading F χ) :=
  continuous_clm_apply.2 (continuous_frame_symm_mfderiv hF hχ)

/-- The differential of a map which preserves orientations is bijective. -/
theorem bijective_mfderiv_of_preserves
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ) (v : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv (𝓡 3) I χ v) := by
  obtain ⟨A, hA, -⟩ := ho v
  have h : ⇑(mfderiv (𝓡 3) I χ v) = A := funext fun w => (hA w).symm
  rw [h]
  exact A.bijective

/-- An injective map of space which preserves orientations is an open embedding. -/
theorem isOpenEmbedding_of_preserves (hχ : ContMDiff (𝓡 3) I ∞ χ) (hi : Function.Injective χ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ) : Topology.IsOpenEmbedding χ :=
  .of_continuous_injective_isOpenMap hχ.continuous hi
    (Port.isOpenMap_of_bijective_mfderiv (hχ.of_le (by simp)) (bijective_mfderiv_of_preserves ho))

/-- The differential is invertible. -/
theorem isUnit_chartReading (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (v : EuclideanSpace ℝ (Fin 3)) : IsUnit (chartReading F χ v) :=
  ContinuousLinearMap.isUnit_iff_bijective.2
    ((F (χ v)).symm.bijective.comp (bijective_mfderiv_of_preserves ho v))

/-- The inverse of a continuous family of invertible maps is continuous. -/
theorem continuous_ringInverse_of_isUnit {A : VecThree → EndThree} (hA : Continuous A)
    (hu : ∀ x, IsUnit (A x)) : Continuous fun x => Ring.inverse (A x) :=
  continuous_iff_continuousAt.2 fun x => by
    obtain ⟨u, hu⟩ := hu x
    exact (hu ▸ NormedRing.inverse_continuousAt u).comp hA.continuousAt

/-- Conjugation keeps the determinant. -/
theorem det_mul_mul_ringInverse {C T : EndThree} (hC : IsUnit C) :
    (C * T * Ring.inverse C).det = T.det := by
  have h (X Y : EndThree) : (X * Y).det = X.det * Y.det := LinearMap.det_comp _ _
  have h1 : C.det * (Ring.inverse C).det = 1 := by
    rw [← h, Ring.mul_inverse_cancel _ hC]
    exact LinearMap.det_id
  rw [h, h]
  linear_combination T.det * h1

end Kuperberg

namespace Supplements

open Kuperberg

/-- The quaternion which turns the frame of a partner at the point `v` of the chart. Near the centre
of the unit ball it turns the left-invariant frame to the right-invariant one, near the boundary it
is a positive real number. -/
def partnerTurn (v : VecThree) : ℍ[ℝ] := partnerQuaternion (max 0 (min 1 (3 - 4 * ‖v‖))) v

/-- In the ball of radius one half there is no cut-off. -/
theorem partnerTurn_of_norm_le {v : VecThree} (hv : ‖v‖ ≤ 1 / 2) :
    partnerTurn v = partnerQuaternion 1 v := by
  rw [partnerTurn, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- Off the ball of radius three quarters the quaternion is the one for `s = 0`. -/
theorem partnerTurn_of_lt_norm {v : VecThree} (hv : 3 / 4 < ‖v‖) :
    partnerTurn v = partnerQuaternion 0 v := by
  rw [partnerTurn, max_eq_left (min_le_of_right_le (by linarith))]

/-- The quaternion has no zeros. -/
theorem partnerTurn_ne_zero (v : VecThree) : partnerTurn v ≠ 0 := by
  rcases le_or_gt ‖v‖ (1 / 2) with h | h
  · rw [partnerTurn_of_norm_le h]
    exact partnerQuaternion_ne_zero (.inr one_ne_zero)
  · exact partnerQuaternion_ne_zero (.inl (norm_pos_iff.1 (by linarith)))

/-- The quaternion depends continuously on the point. -/
theorem continuous_partnerTurn : Continuous partnerTurn :=
  continuous_partnerQuaternion.comp (f := fun v : VecThree => (max 0 (min 1 (3 - 4 * ‖v‖)), v))
    (by fun_prop)

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The change from the coordinates of a vector of the chart in the left-invariant frame of the
sphere to its coordinates in the frame `F`. -/
def chartChange (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (v : EuclideanSpace ℝ (Fin 3)) : EndThree :=
  chartReading F χ v * Ring.inverse (chartReading quatFrame equatorChart v)

/-- The change of coordinates is invertible. -/
theorem isUnit_chartChange (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (v : EuclideanSpace ℝ (Fin 3)) : IsUnit (chartChange F χ v) :=
  (isUnit_chartReading ho v).mul (isUnit_chartReading equatorChart_preserves v).ringInverse

/-- The change of coordinates is continuous. -/
theorem continuous_chartChange (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ) :
    Continuous (chartChange F χ) :=
  (continuous_chartReading hF hχ).mul (continuous_ringInverse_of_isUnit
    (continuous_chartReading isFraming_quatFrame contMDiff_equatorChart)
    (isUnit_chartReading equatorChart_preserves))

/-- The turn of the frame `F` which gives its partner: the rotation by the quaternion
`Supplements.partnerTurn` in the coordinates of the left-invariant frame of the sphere. -/
def partnerChange (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (v : EuclideanSpace ℝ (Fin 3)) : EndThree :=
  chartChange F χ v * quaternionTurn (partnerTurn v) * Ring.inverse (chartChange F χ v)

/-- The turn is one near the boundary of the unit ball and outside. -/
theorem partnerChange_eq_one (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∉ closedBall (0 : VecThree) (3 / 4)) :
    partnerChange F χ v = 1 := by
  have h1 : 3 / 4 < ‖v‖ := by simpa using hv
  rw [partnerChange, partnerTurn_of_lt_norm h1,
    quaternionTurn_partnerQuaternion_zero (norm_pos_iff.1 (by linarith)), mul_one,
    Ring.mul_inverse_cancel _ (isUnit_chartChange ho v)]

/-- The turn is continuous. -/
theorem continuous_partnerChange (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ) : Continuous (partnerChange F χ) :=
  ((continuous_chartChange hF hχ).mul (continuous_quaternionTurn continuous_partnerTurn
    partnerTurn_ne_zero)).mul (continuous_ringInverse_of_isUnit (continuous_chartChange hF hχ)
      (isUnit_chartChange ho))

/-- The turn has determinant one. -/
theorem det_partnerChange (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (v : EuclideanSpace ℝ (Fin 3)) : (partnerChange F χ v).det = 1 :=
  (det_mul_mul_ringInverse (isUnit_chartChange ho v)).trans
    (det_quaternionTurn (partnerTurn_ne_zero v))

/-- **The right-invariant partner of a framing, as a turn of the framing.** Let the first vector of
a framing be the left-invariant field in the unit ball of a chart. Turn the framing in the ball by
`Supplements.partnerChange`. The first vector of the new framing never points against the
right-invariant field in the ball. -/
theorem exists_rightPartner_apply [T2Space M] (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (hi : Function.Injective χ) (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hm : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ F (χ v) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) I χ v (modelCombing v)) :
    ∃ G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
      (∀ p w, G p w = F p (Function.extend χ (partnerChange F χ) (fun _ => 1) p w)) ∧
      IsFraming o G ∧ (∀ p, p ∉ χ '' ball 0 1 → G p = F p) ∧
      ∀ v, ‖v‖ ≤ 1 → ∀ a : ℝ, 0 ≤ a → G (χ v) (EuclideanSpace.single 0 1) ≠
        -a • mfderiv (𝓡 3) I χ v !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, v 2 - 2 * v 0 * v 1,
          -v 1 - 2 * v 0 * v 2] := by
  let E : M → EndThree := Function.extend χ (partnerChange F χ) fun _ => 1
  have hE : Continuous E := continuous_extend_const (isOpenEmbedding_of_preserves hχ hi ho)
    (continuous_partnerChange hF hχ ho) (isCompact_closedBall _ _) fun _ => partnerChange_eq_one ho
  have hEχ : ∀ v, E (χ v) = partnerChange F χ v := hi.extend_apply _ _
  have hdet : ∀ p, (E p).det = 1 := fun p => by
    by_cases h : ∃ v, χ v = p
    · obtain ⟨v, rfl⟩ := h
      rw [hEχ, det_partnerChange ho]
    · simp only [E]
      rw [Function.extend_apply' _ _ _ h]
      exact LinearMap.det_id
  have hb : ∀ p, Function.Bijective (E p) := fun p => (Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det (E p : VecThree →ₗ[ℝ] VecThree)).2
      (IsUnit.of_mul_eq_one 1 ((mul_one _).trans (hdet p))))
  refine ⟨fun p => (LinearEquiv.ofBijective (E p).toLinearMap (hb p)).trans (F p),
    fun p w => rfl, ⟨?_, fun p => ?_⟩, fun p hp => ?_, fun v hv a ha h => ?_⟩
  · exact hF.1.comp (continuous_fst.prodMk ((hE.comp continuous_fst).clm_apply continuous_snd))
  · refine (Manifold.Orientation.map_trans_apply _ (F p) _).trans ((congrArg _ ?_).trans (hF.2 p))
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2
      (one_pos.trans_eq (hdet p).symm)
  · have h1 : E p = 1 := by
      by_cases h : ∃ v, χ v = p
      · obtain ⟨v, rfl⟩ := h
        rw [hEχ]
        refine partnerChange_eq_one ho fun h2 => hp ⟨v, ?_, rfl⟩
        rw [mem_closedBall_zero_iff] at h2
        exact mem_ball_zero_iff.2 (h2.trans_lt (by norm_num))
      · exact Function.extend_apply' _ _ _ h
    refine LinearEquiv.ext fun w => ?_
    change F p (E p w) = F p w
    rw [h1]
    rfl
  · -- carry the vectors back to the sphere
    obtain ⟨c, hc, hc'⟩ := hm v hv
    change F (χ v) (E (χ v) (EuclideanSpace.single 0 1)) = _ at h
    rw [hEχ] at h
    have hNu := isUnit_chartReading (F := quatFrame) equatorChart_preserves v
    have hCu := isUnit_chartChange (F := F) ho v
    have hCN (w : VecThree) : Ring.inverse (chartChange F χ v) (chartReading F χ v w) =
        chartReading quatFrame equatorChart v w := by
      have h1 : chartChange F χ v * chartReading quatFrame equatorChart v = chartReading F χ v := by
        rw [chartChange, mul_assoc, Ring.inverse_mul_cancel _ hNu, mul_one]
      have h2 : Ring.inverse (chartChange F χ v) * chartReading F χ v =
          chartReading quatFrame equatorChart v := by
        rw [← h1, ← mul_assoc, Ring.inverse_mul_cancel _ hCu, one_mul]
      exact DFunLike.congr_fun h2 w
    have h0 : Ring.inverse (chartChange F χ v) (EuclideanSpace.single 0 1) =
        c • EuclideanSpace.single 0 1 := by
      have h1 : EuclideanSpace.single 0 1 = c • chartReading F χ v (modelCombing v) := by
        rw [← map_smul]
        exact (LinearEquiv.eq_symm_apply _).2 (hc'.trans (map_smul _ _ _).symm)
      have h2 : chartReading quatFrame equatorChart v (modelCombing v) =
          EuclideanSpace.single 0 1 :=
        (LinearEquiv.symm_apply_eq _).2 (quatFrame_equatorChart_single_zero v).symm
      rw [h1, map_smul, hCN, h2, ← h1]
    have h3 : Ring.inverse (chartChange F χ v) * partnerChange F χ v =
        quaternionTurn (partnerTurn v) * Ring.inverse (chartChange F χ v) := by
      rw [partnerChange, ← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ hCu, one_mul]
    have hs : max 0 (min 1 (3 - 4 * ‖v‖)) = 1 ∨ 1 / 2 < ‖v‖ := (le_or_gt ‖v‖ (1 / 2)).imp_left
      fun h => by rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    refine smul_quaternionTurn_ne (v := v) (le_max_left _ _)
      (max_le zero_le_one (min_le_left _ _)) hs hc ha ?_
    have h4 := congrArg (fun w => Ring.inverse (chartChange F χ v) w)
      (((LinearEquiv.eq_symm_apply _).2 h).trans (map_smul _ _ _))
    rw [← map_smul, ← h0, ← quatFrame_symm_rightCombing]
    exact (DFunLike.congr_fun h3 _).symm.trans
      (h4.trans ((map_smul _ _ _).trans (congrArg _ (hCN _))))

end Supplements

namespace Kuperberg

/-- **The right-invariant partner of a framing.** Let the first vector of a framing be the
left-invariant field in the unit ball of a chart. Then there is a framing which agrees with the
given one outside the ball and whose first vector never points against the right-invariant field
in the ball. -/
theorem exists_rightPartner {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {χ : EuclideanSpace ℝ (Fin 3) → M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    [T2Space M] (hF : IsFraming o F) (hχ : ContMDiff (𝓡 3) I ∞ χ)
    (hi : Function.Injective χ) (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hm : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ F (χ v) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) I χ v (modelCombing v)) :
    ∃ G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
      IsFraming o G ∧ (∀ p, p ∉ χ '' ball 0 1 → G p = F p) ∧
      ∀ v, ‖v‖ ≤ 1 → ∀ a : ℝ, 0 ≤ a → G (χ v) (EuclideanSpace.single 0 1) ≠
        -a • mfderiv (𝓡 3) I χ v !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4, v 2 - 2 * v 0 * v 1,
          -v 1 - 2 * v 0 * v 2] :=
  (Supplements.exists_rightPartner_apply hF hχ hi ho hm).imp fun _ h => h.2

end Kuperberg
