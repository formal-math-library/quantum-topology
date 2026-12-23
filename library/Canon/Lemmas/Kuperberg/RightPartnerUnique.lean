/-
The second framing of a pair is determined up to homotopy.
-/
import Canon.Lemmas.Kuperberg.RightPartnerSphere
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotorLift

/-!
# The partner of a framing is unique up to homotopy

Let two framings agree outside a ball, and let their first vectors never point against a given
field in the ball. Then the framings are homotopic. So the partner of a framing, whose first vector
never points against the right-invariant field in the ball, is unique up to homotopy.

The framings differ by unit quaternions which are one on the boundary of the ball and nowhere equal
to a quaternion that turns the first vector against the field. In the sphere without this quaternion
they are moved to one along the segments of the stereographic projection.

## Main results

* `Kuperberg.framingHomotopic_of_forall_ne`: two partners of a framing are homotopic.
* `Kuperberg.framingHomotopic_rightQuatFrame`: every partner of the left-invariant frame of the
  3-sphere is homotopic to the right-invariant frame.
-/

open Set Metric Module Manifold FurtherProofs.KuperbergFramed Manifold3.KKT
open scoped ContDiff Topology Quaternion

noncomputable section

namespace Kuperberg

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c x y : E}

/-- A path from a multiple of `x` to a multiple of `y`. On the unit sphere its direction runs along
the segment from `x` to `y` in the stereographic projection from `c`. -/
def avoidingPath (c x y : E) (t : ℝ) : E :=
  let m := ((1 - t) * ‖y - c‖ ^ 2) • (x - c) + (t * ‖x - c‖ ^ 2) • (y - c)
  ‖m‖ ^ 2 • c + (‖x - c‖ ^ 2 * ‖y - c‖ ^ 2) • m

/-- The path starts at a multiple of `x`. -/
theorem avoidingPath_zero (c x y : E) :
    avoidingPath c x y 0 = (‖x - c‖ ^ 2 * ‖y - c‖ ^ 4) • x := by
  simp only [avoidingPath, sub_zero, one_mul, zero_mul, zero_smul, add_zero, norm_smul,
    norm_pow, norm_norm]
  module

/-- The path ends at a multiple of `y`. -/
theorem avoidingPath_one (c x y : E) :
    avoidingPath c x y 1 = (‖x - c‖ ^ 4 * ‖y - c‖ ^ 2) • y := by
  simp only [avoidingPath, sub_self, one_mul, zero_mul, zero_smul, zero_add, norm_smul,
    norm_pow, norm_norm]
  module

/-- The path from a point to itself has a constant direction. -/
theorem avoidingPath_self (c x : E) (t : ℝ) : avoidingPath c x x t = ‖x - c‖ ^ 6 • x := by
  have h : ((1 - t) * ‖x - c‖ ^ 2) • (x - c) + (t * ‖x - c‖ ^ 2) • (x - c) =
      ‖x - c‖ ^ 2 • (x - c) := by module
  simp only [avoidingPath, h, norm_smul, norm_pow, norm_norm]
  module

/-- The path does not meet the origin. -/
theorem avoidingPath_ne_zero (hc : ‖c‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxc : x ≠ c)
    (hyc : y ≠ c) (t : ℝ) : avoidingPath c x y t ≠ 0 := by
  intro h
  have hA : 0 < ‖x - c‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    positivity
  have hB : 0 < ‖y - c‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hyc)
    positivity
  have h1 : inner ℝ c (x - c) = -‖x - c‖ ^ 2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hc, hx, real_inner_comm]
    ring
  have h2 : inner ℝ c (y - c) = -‖y - c‖ ^ 2 / 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hc, hy, real_inner_comm]
    ring
  set m := ((1 - t) * ‖y - c‖ ^ 2) • (x - c) + (t * ‖x - c‖ ^ 2) • (y - c) with hm
  have h3 : inner ℝ c m = -(‖x - c‖ ^ 2 * ‖y - c‖ ^ 2) / 2 := by
    rw [hm, inner_add_right, inner_smul_right, inner_smul_right, h1, h2]
    ring
  have h4 : ‖m‖ ^ 2 • c + (‖x - c‖ ^ 2 * ‖y - c‖ ^ 2) • m = 0 := h
  set A := ‖x - c‖ ^ 2 * ‖y - c‖ ^ 2
  have hA0 : 0 < A := mul_pos hA hB
  have h5 := congrArg (inner ℝ c) h4
  rw [inner_add_right, inner_smul_right, inner_smul_right, h3, real_inner_self_eq_norm_sq, hc,
    inner_zero_right] at h5
  have h6 := congrArg (inner ℝ m) h4
  rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, h3,
    real_inner_self_eq_norm_sq, inner_zero_right] at h6
  have h7 : A * ‖m‖ ^ 2 = 0 := by linarith
  rw [(mul_eq_zero.1 h7).resolve_left hA0.ne'] at h5
  nlinarith

/-- The path depends continuously on its data. -/
theorem continuous_avoidingPath :
    Continuous fun q : (E × E) × E × ℝ => avoidingPath q.1.1 q.1.2 q.2.1 q.2.2 := by
  unfold avoidingPath
  fun_prop

end

/-- A quaternion which turns the first coordinate vector against `u`. -/
def oppositeQuaternion (u : VecThree) : ℍ[ℝ] := ⟨u 2, -u 1, ‖u‖ + u 0, 0⟩

/-- The square of the norm of the quaternion. -/
theorem normSq_oppositeQuaternion (u : VecThree) :
    Quaternion.normSq (oppositeQuaternion u) = 2 * ‖u‖ * (‖u‖ + u 0) := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [Fin.sum_univ_three] at h
  rw [Quaternion.normSq_def']
  simp only [oppositeQuaternion]
  linear_combination -h

/-- The image of the first coordinate vector. -/
theorem rotor_oppositeQuaternion (u : VecThree) :
    rotor (oppositeQuaternion u) (EuclideanSpace.single 0 1) = -(2 * (‖u‖ + u 0)) • u := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [Fin.sum_univ_three] at h
  rw [rotor_single_zero]
  ext i
  fin_cases i <;> simp [oppositeQuaternion]
  · linear_combination -h
  · ring
  · ring

/-- The quaternion depends continuously on the vector. -/
theorem continuous_oppositeQuaternion : Continuous oppositeQuaternion := by
  have h (i : Fin 3) : Continuous fun x : VecThree => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine continuous_quaternion ?_ ?_ ?_ ?_ <;> simp only [oppositeQuaternion] <;> fun_prop

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- Let a framing be turned in a ball by unit quaternions which are one on the boundary of the ball
and avoid a continuous family. Then it is homotopic to the framing before. -/
theorem framingHomotopic_frameMul_of_forall_ne (hF : IsFraming o F)
    (hχ : Topology.IsOpenEmbedding χ) {R : M → EndThree} {f e : VecThree → ℍ[ℝ]}
    (hR : ∀ v, ‖v‖ ≤ 1 → R (χ v) = rotor (f v)) (hR1 : ∀ p, p ∉ χ '' closedBall 0 1 → R p = 1)
    (hf : Continuous f) (hf1 : ∀ v, ‖f v‖ = 1) (hf2 : ∀ v, ‖v‖ = 1 → f v = 1)
    (he : ContinuousOn e {v | ‖v‖ ≤ 1}) (he1 : ∀ v, ‖v‖ ≤ 1 → ‖e v‖ = 1)
    (hfe : ∀ v, ‖v‖ ≤ 1 → f v ≠ e v) (h1e : ∀ v, ‖v‖ ≤ 1 → 1 ≠ e v) :
    FramingHomotopic o (frameMul F R) F := by
  let k : unitInterval × VecThree → EndThree := fun q =>
    if ‖q.2‖ ≤ 1 then quaternionTurn (avoidingPath (e q.2) (f q.2) 1 q.1) else 1
  have hk : Continuous k := by
    refine continuous_if_le continuous_snd.norm continuous_const ?_ continuousOn_const
      fun q hq => ?_
    · refine continuousOn_quaternionTurn.comp ?_ fun q hq =>
        avoidingPath_ne_zero (he1 _ hq) (hf1 _) norm_one (hfe _ hq) (h1e _ hq) _
      exact continuous_avoidingPath.comp_continuousOn (f := fun q : unitInterval × VecThree =>
        ((e q.2, f q.2), (1, (q.1 : ℝ)))) (((he.comp continuous_snd.continuousOn fun q hq =>
          hq).prodMk (hf.comp continuous_snd).continuousOn).prodMk (by fun_prop))
    · rw [hf2 _ hq, avoidingPath_self, quaternionTurn_smul]
      · exact quaternionTurn_coe one_ne_zero
      · exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (h1e _ hq.le)))
  have hkdet : ∀ q : unitInterval × VecThree, (k q).det = 1 := fun q => by
    by_cases hq : ‖q.2‖ ≤ 1
    · simp only [k, if_pos hq]
      exact det_quaternionTurn
        (avoidingPath_ne_zero (he1 _ hq) (hf1 _) norm_one (hfe _ hq) (h1e _ hq) _)
    · simp only [k, if_neg hq]
      exact LinearMap.det_id
  let K : unitInterval × M → EndThree := fun q =>
    Function.extend χ (fun v => k (q.1, v)) (fun _ => 1) q.2
  have hK : Continuous K := continuous_extend_const_family hχ hk (isCompact_closedBall 0 1)
    fun t v hv => if_neg fun h => hv (mem_closedBall_zero_iff.2 h)
  have hKdet : ∀ q : unitInterval × M, 0 < (K q).det := fun q => by
    by_cases h : ∃ v, χ v = q.2
    · obtain ⟨v, hv⟩ := h
      simp only [K]
      rw [← hv, hχ.injective.extend_apply, hkdet]
      exact one_pos
    · simp only [K]
      rw [Function.extend_apply' _ _ _ h]
      exact one_pos.trans_eq LinearMap.det_id.symm
  have hK1 (t) {p : M} (hp : p ∉ χ '' closedBall 0 1) : K (t, p) = 1 := by
    by_cases h : ∃ v, χ v = p
    · obtain ⟨v, rfl⟩ := h
      exact (hχ.injective.extend_apply _ _ v).trans
        (if_neg fun h => hp ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩)
    · exact Function.extend_apply' _ _ _ h
  have hKχ (t) {v : VecThree} (hv : ‖v‖ ≤ 1) :
      K (t, χ v) = quaternionTurn (avoidingPath (e v) (f v) 1 t) :=
    (hχ.injective.extend_apply _ _ v).trans (if_pos hv)
  have h := framingHomotopic_frameMul hF hK hKdet
  have h0 : (fun p => K (0, p)) = R := funext fun p => by
    by_cases hp : p ∈ χ '' closedBall 0 1
    · obtain ⟨v, hv, rfl⟩ := hp
      rw [mem_closedBall_zero_iff] at hv
      have h2 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hfe v hv))
      have h3 := norm_ne_zero_iff.2 (sub_ne_zero.2 (h1e v hv))
      rw [hKχ 0 hv, hR v hv, Icc.coe_zero, avoidingPath_zero, quaternionTurn_smul (by positivity),
        quaternionTurn, Quaternion.normSq_eq_norm_mul_self, hf1, mul_one, inv_one, one_smul]
    · rw [hK1 0 hp, hR1 p hp]
  have h1 : (fun p => K (1, p)) = fun _ => 1 := funext fun p => by
    by_cases hp : p ∈ χ '' closedBall 0 1
    · obtain ⟨v, hv, rfl⟩ := hp
      rw [mem_closedBall_zero_iff] at hv
      have h2 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hfe v hv))
      have h3 := norm_ne_zero_iff.2 (sub_ne_zero.2 (h1e v hv))
      rw [hKχ 1 hv, Icc.coe_one, avoidingPath_one, quaternionTurn_smul (by positivity)]
      exact quaternionTurn_coe one_ne_zero
    · exact hK1 1 hp
  have h2 : frameMul F (fun _ => 1) = F := funext fun _ => frameMul_eq_self rfl
  rwa [h0, h1, h2] at h

/-- **The partner of a framing is unique up to homotopy.** Two framings which agree outside a ball,
and whose first vectors never point against a given field in the ball, are homotopic. -/
theorem framingHomotopic_of_forall_ne (hF : IsFraming o F) (hG : IsFraming o G)
    (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ) (hi : Function.Injective χ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hFG : ∀ p, p ∉ χ '' ball 0 1 → G p = F p) {r : VecThree → VecThree} (hr : Continuous r)
    (hr0 : ∀ v, ‖v‖ ≤ 1 → r v ≠ 0)
    (hFr : ∀ v, ‖v‖ ≤ 1 → ∀ a : ℝ, 0 ≤ a →
      F (χ v) (EuclideanSpace.single 0 1) ≠ -a • mfderiv (𝓡 3) (𝓡 3) χ v (r v))
    (hGr : ∀ v, ‖v‖ ≤ 1 → ∀ a : ℝ, 0 ≤ a →
      G (χ v) (EuclideanSpace.single 0 1) ≠ -a • mfderiv (𝓡 3) (𝓡 3) χ v (r v)) :
    FramingHomotopic o G F := by
  obtain ⟨R, hR, hRq, hR0, hR1, hseg⟩ := exists_rotation_segment
    (continuous_frameRatio_of_isFraming hF hG) fun p => det_frameRatio_pos (hF.2 p) (hG.2 p)
  have h := framingHomotopic_frameMul_segment hF (continuous_frameRatio_of_isFraming hF hG) hR hseg
  rw [frameMul_frameRatio] at h
  refine h.trans ?_
  -- outside the ball there is no rotation
  have hR1' : ∀ p, p ∉ χ '' ball 0 1 → R p = 1 := fun p hp => hR1 p (by
    ext1 w
    rw [frameRatio_apply, hFG p hp, LinearEquiv.symm_apply_apply]
    rfl)
  -- the rotations in the ball come from quaternions which are one on its boundary
  obtain ⟨Q, hQ, hQ1⟩ := exists_lift_rotor (hR.comp hχ.continuous) fun v => hRq (χ v)
  have hQs : MapsTo Q (sphere 0 1) {1, -1} := fun v hv => by
    refine eq_one_or_of_rotor_eq_one (hQ1 v).1 ((hQ1 v).2.symm.trans (hR1' _ fun ⟨w, hw, e⟩ => ?_))
    rw [hi e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hw
    exact lt_irrefl _ hw
  have hrank : 1 < Module.rank ℝ VecThree := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨ε, hε, hQε⟩ := (isPreconnected_sphere hrank 0 1).eqOn_const_of_mapsTo
    (toFinite {1, -1}).isDiscrete hQ.continuousOn hQs ⟨1, .inl rfl⟩
  have hε1 : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hεr : rotor ε = 1 := by
    rcases hε with rfl | rfl
    · exact rotor_one
    · simpa using rotor_coe (-1)
  -- the quaternions which turn the first vector against the field
  let u : VecThree → VecThree := fun v => chartReading F χ v (r v)
  have hu : Continuous u := (continuous_chartReading hF hχ).clm_apply hr
  have hFu (v w : VecThree) (a : ℝ) (h : w = -a • u v) :
      F (χ v) w = -a • mfderiv (𝓡 3) (𝓡 3) χ v (r v) := by
    rw [h, map_smul]
    exact congrArg _ ((F (χ v)).apply_symm_apply _)
  have hu0 (v : VecThree) (hv : ‖v‖ ≤ 1) : 0 < ‖u v‖ := norm_pos_iff.2 fun h =>
    hr0 v hv ((ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_chartReading ho v)).1
      (h.trans (map_zero _).symm))
  have hu1 (v : VecThree) (hv : ‖v‖ ≤ 1) : 0 < ‖u v‖ + u v 0 := by
    refine (neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (PiLp.norm_apply_le (u v) 0))).lt_of_ne'
      fun h => hFr v hv ‖u v‖⁻¹ (by positivity) (hFu v _ _ ?_)
    have h1 := EuclideanSpace.real_norm_sq_eq (u v)
    rw [Fin.sum_univ_three, eq_neg_of_add_eq_zero_left h] at h1
    have h2 : u v 1 = 0 := by nlinarith
    have h3 : u v 2 = 0 := by nlinarith
    have := hu0 v hv
    ext i
    fin_cases i
    · simp [eq_neg_of_add_eq_zero_right h, this.ne']
    · simp [h2]
    · simp [h3]
  let C : VecThree → ℍ[ℝ] := fun v => oppositeQuaternion (u v)
  have hC : Continuous C := continuous_oppositeQuaternion.comp hu
  have hC0 (v : VecThree) (hv : ‖v‖ ≤ 1) : 0 < Quaternion.normSq (C v) := by
    have h1 := hu0 v hv
    have h2 := hu1 v hv
    simp only [C]
    rw [normSq_oppositeQuaternion]
    positivity
  have hC1 (v : VecThree) (hv : ‖v‖ ≤ 1) : C v ≠ 0 := Quaternion.normSq_ne_zero.1 (hC0 v hv).ne'
  have hCe (v : VecThree) (hv : ‖v‖ ≤ 1) (q : ℍ[ℝ]) (hq : q = ‖C v‖⁻¹ • C v) :
      ∃ b : ℝ, 0 < b ∧ rotor q (EuclideanSpace.single 0 1) = -b • u v := by
    have h1 := hu1 v hv
    have h2 := hC0 v hv
    have h3 : ‖q‖ = 1 := by
      rw [hq]
      exact norm_smul_inv_norm (hC1 v hv)
    have h4 : rotor q = quaternionTurn (C v) := by
      rw [← quaternionTurn_smul (inv_ne_zero (norm_ne_zero_iff.2 (hC1 v hv))), ← hq,
        quaternionTurn, Quaternion.normSq_eq_norm_mul_self, h3, mul_one, inv_one, one_smul]
    refine ⟨(Quaternion.normSq (C v))⁻¹ * (2 * (‖u v‖ + u v 0)), by positivity, ?_⟩
    rw [h4, quaternionTurn, smul_apply, rotor_oppositeQuaternion, smul_smul, mul_neg]
  refine framingHomotopic_frameMul_of_forall_ne (f := fun v => ε * Q v)
    (e := fun v => ‖C v‖⁻¹ • C v) hF (isOpenEmbedding_of_preserves hχ hi ho) (fun v hv => ?_)
    (fun p hp => hR1' p fun h => hp (image_mono ball_subset_closedBall h)) (by fun_prop)
    (fun v => ?_) (fun v hv => ?_) ?_ (fun v hv => norm_smul_inv_norm (hC1 v hv))
    (fun v hv h => ?_) fun v hv h => ?_
  · rw [rotor_mul, hεr, one_mul]
    exact (hQ1 v).2
  · have h1 : ‖ε‖ = 1 := by
      rcases hε with rfl | rfl <;> simp
    rw [norm_mul, h1, one_mul, ← mem_sphere_zero_iff_norm]
    exact normSq_eq_one_iff.1 (hQ1 v).1
  · rw [hQε (mem_sphere_zero_iff_norm.2 hv)]
    exact hε1
  · exact (hC.norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 (hC1 v hv)).smul hC.continuousOn
  · obtain ⟨b, hb, hb'⟩ := hCe v hv _ h
    obtain ⟨c, hc, hc'⟩ := hR0 (χ v)
    refine hGr v hv (c⁻¹ * b) (by positivity) ?_
    rw [rotor_mul, hεr, one_mul, ← (hQ1 v).2] at hb'
    have h1 := hFu v _ (c⁻¹ * b) ((eq_inv_smul_iff₀ hc.ne').2 (hc'.symm.trans hb') |>.trans ?_)
    · rwa [frameRatio_apply, LinearEquiv.apply_symm_apply] at h1
    · rw [smul_smul, mul_neg]
  · obtain ⟨b, hb, hb'⟩ := hCe v hv _ h
    rw [rotor_one] at hb'
    exact hFr v hv b hb.le (hFu v _ _ hb')

/-- Every partner of the left-invariant frame of the 3-sphere is homotopic to the right-invariant
frame. -/
theorem framingHomotopic_rightQuatFrame
    {G : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hG : IsFraming (sphereOrientation 3) G)
    (hGF : ∀ p, p ∉ equatorChart '' ball 0 1 → G p = quatFrame p)
    (hGr : ∀ v, ‖v‖ ≤ 1 → ∀ a : ℝ, 0 ≤ a → G (equatorChart v) (EuclideanSpace.single 0 1) ≠
      -a • mfderiv (𝓡 3) (𝓡 3) equatorChart v !₂[v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4,
        v 2 - 2 * v 0 * v 1, -v 1 - 2 * v 0 * v 2]) :
    FramingHomotopic (sphereOrientation 3) G rightQuatFrame := by
  obtain ⟨F, hF, hF1, hF2, h⟩ := exists_rightPartner_quatFrame
  refine (framingHomotopic_of_forall_ne hF hG contMDiff_equatorChart equatorChart_injective
    equatorChart_preserves (fun p hp => (hGF p hp).trans (hF1 p hp).symm) ?_ (fun v _ h0 => ?_)
    hF2 hGr).trans h
  · have h (i : Fin 3) : Continuous fun x : VecThree => x i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have e0 := congrFun (congrArg WithLp.ofLp h0) 0
    have e1 := congrFun (congrArg WithLp.ofLp h0) 1
    have e2 := congrFun (congrArg WithLp.ofLp h0) 2
    simp at e0 e1 e2
    nlinarith

end Kuperberg
