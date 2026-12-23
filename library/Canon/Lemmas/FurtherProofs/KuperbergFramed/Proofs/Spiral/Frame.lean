/-
The spiral at a base point of a framed diagram.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ExtendConstant
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Direction

/-!
# The spiral at a base point

In a chart at a base point of a framed diagram a framing is changed in a shell about the base point:
on the surface it is turned once about the normal and back about its first vector.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_isNormalField`: near the base point the normal is a
  field of directions as the axis of the spiral needs it.
* `FurtherProofs.KuperbergFramed.spiralQuat`: the change of the framing.
* `FurtherProofs.KuperbergFramed.spiralQuat_eq_screw`: its values on the surface and below it.
* `FurtherProofs.KuperbergFramed.HasFramingNumber.spiral`: the number of the changed framing.
-/

open Set Filter Module Topology Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {χ : VecThree → M}
  {N : VecThree → VecThree} {r δ : ℝ} {σ : ℤ}

/-- The bowls in a chart preserve the orientation. -/
theorem preserves_comp_bowl (hχ : IsSurfaceChart o h χ) (hr : 0 < r) :
    (Manifold.Orientation.euclidean 3).Preserves o fun x => χ (bowl r x) := fun x => by
  refine Manifold.Orientation.PreservesAt.comp (hχ.2.2.1 (bowl r x))
    (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_)
    (hχ.1.mdifferentiableAt (by simp)) ((contDiff_bowl r).contMDiff.mdifferentiableAt (by simp))
  have h1 := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (fderiv ℝ (bowl r) x : VecThree →ₗ[ℝ] VecThree) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [Module.Basis.det_self, mul_one] at h1
  have h2 := det_fderiv_bowl_pos hr x
  rw [ContinuousLinearMap.det, ← h1] at h2
  simpa [Function.comp_def] using h2

/-- The bowls in a chart are smooth. -/
theorem contMDiff_comp_bowl (hχ : IsSurfaceChart o h χ) (r : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => χ (bowl r x) :=
  hχ.1.comp (contDiff_bowl r).contMDiff

/-- The bowls in a chart are injective. -/
theorem injective_comp_bowl (hχ : IsSurfaceChart o h χ) (hr : 0 < r) :
    Function.Injective fun x => χ (bowl r x) :=
  hχ.2.1.comp (injective_bowl hr)

/-- A smooth injective map of three-space which preserves the orientation is an open embedding. -/
theorem isOpenEmbedding_of_preserves {e : VecThree → M} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hi : Function.Injective e) (ho : (Manifold.Orientation.euclidean 3).Preserves o e) :
    IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap he.continuous hi (ho.isLocalDiffeomorph he).isOpenMap

/-- **The change of the framing**: the turn about the axis of the spiral. -/
def spiralQuat (χ : VecThree → M) (N : VecThree → VecThree) (r δ : ℝ) (σ : ℤ) : M → ℍ[ℝ] :=
  Function.extend (fun x => χ (bowl r x))
    (fun x => screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x)) fun _ => 1

/-- The turn is trivial on the innermost and on the outermost bowls and far above the surface. -/
theorem screw_spiral_eq_one (hN : IsNormalField N r) (hδ : 0 < δ) {x : VecThree}
    (hx : 1 + δ ≤ ‖planeCoord x‖ ∨ 1 ≤ |x 2|) :
    screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x) = 1 := by
  rcases hx with hx | hx
  · rw [hN.spiralAxis_of_ge hδ hx, screw_neg_single]
  · refine screw_of_sin_eq_zero ?_ _
    rcases le_abs'.1 hx with h1 | h1
    · rw [spiralAngle_of_le h1, mul_zero, Real.sin_zero]
    · rw [spiralAngle_of_ge (zero_le_one.trans h1), Real.sin_int_mul_pi]

/-- The turn is trivial off a ball. -/
theorem screw_spiral_eq_one_of_notMem (hN : IsNormalField N r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {x : VecThree} (hx : x ∉ Metric.closedBall (0 : VecThree) (2 + 1)) :
    screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x) = 1 :=
  screw_spiral_eq_one hN hδ ((le_norm_or_le_abs zero_le_two hx).imp_left fun h => by linarith)

/-- The change in the coordinates of the bowls. -/
theorem spiralQuat_apply (hχ : IsSurfaceChart o h χ) (hr : 0 < r) (N : VecThree → VecThree) (δ : ℝ)
    (σ : ℤ) (x : VecThree) : spiralQuat χ N r δ σ (χ (bowl r x)) =
      screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x) :=
  (injective_comp_bowl hχ hr).extend_apply _ _ x

/-- **The change consists of unit quaternions.** -/
theorem normSq_spiralQuat (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ)
    (p : M) : Quaternion.normSq (spiralQuat χ N r δ σ p) = 1 := by
  by_cases hp : ∃ x, χ (bowl r x) = p
  · obtain ⟨x, rfl⟩ := hp
    rw [spiralQuat_apply hχ hN.pos]
    exact normSq_screw (hN.norm_spiralAxis hδ x) _
  · rw [spiralQuat, Function.extend_apply' _ _ _ hp, map_one]

/-- **The change is continuous.** -/
theorem continuous_spiralQuat [T2Space M] (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (σ : ℤ) : Continuous (spiralQuat χ N r δ σ) :=
  continuous_extend_const (isOpenEmbedding_of_preserves (contMDiff_comp_bowl hχ r)
      (injective_comp_bowl hχ hN.pos) (preserves_comp_bowl hχ hN.pos))
    (continuous_screw (continuous_const.mul (continuous_spiralAngle.comp (by fun_prop)))
      (hN.continuous_spiralAxis hδ))
    (isCompact_closedBall (0 : VecThree) (2 + 1))
    fun _ hx => screw_spiral_eq_one_of_notMem hN hδ hδ1 hx

/-- **The number of the changed framing.** -/
theorem HasFramingNumber.spiral [T2Space M] [CompactSpace M] {p : ℝ} (hp : HasFramingNumber o F p)
    (hχ : IsSurfaceChart o h χ) (hN : IsNormalField N r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) {w : ℤ} (hw : HasWinding (fun z => lastTwo (N (planePoint (r * z)))) w) :
    HasFramingNumber o (frameMul F fun x => rotor (spiralQuat χ N r δ σ x)) (p + 4 * (σ * w)) := by
  have hi := injective_comp_bowl hχ hN.pos
  have hq : Continuous fun x : VecThree => screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x) :=
    continuous_screw (continuous_const.mul (continuous_spiralAngle.comp (by fun_prop)))
      (hN.continuous_spiralAxis hδ)
  have hB : Continuous fun x : VecThree =>
    rotor (screw (σ * spiralAngle (x 2)) (spiralAxis N r δ x)) := continuous_rotor.comp hq
  have h1 := hp.pushChange (e := fun x => χ (bowl r x)) isOpen_univ
    (fun x => (preserves_comp_bowl hχ hN.pos).isLocalDiffeomorph (contMDiff_comp_bowl hχ r) x)
    hi.injOn (fun x _ => preserves_comp_bowl hχ hN.pos x)
    (isCompact_closedBall (0 : VecThree) (2 + 1)) (subset_univ _) hB
    (fun x => det_rotor_pos fun h0 => ?_)
    (fun x hx => (congrArg rotor (screw_spiral_eq_one_of_notMem hN hδ hδ1 hx)).trans rotor_one)
    (hN.hasLocalNumber_spiral hδ hδ1 hσ hw)
  · convert h1 using 2
    funext x
    by_cases hx : ∃ y, χ (bowl r y) = x
    · obtain ⟨y, rfl⟩ := hx
      rw [spiralQuat_apply hχ hN.pos]
      symm
      exact pushChange_apply hi.injOn (mem_univ y)
    · rw [spiralQuat, Function.extend_apply' _ _ _ hx, rotor_one]
      exact (pushChange_eq_one (K := univ) hi.injOn (fun w _ hw => absurd (mem_univ w) hw)
        fun ⟨y, _, hy⟩ => hx ⟨y, hy⟩).symm
  · have h2 := normSq_screw (hN.norm_spiralAxis hδ x) (σ * spiralAngle (x 2))
    rw [h0, map_zero] at h2
    exact zero_ne_one h2

/-- The part of a full turn which the framing makes at a point of the surface or below it. -/
def spiralAmount (χ : VecThree → M) (r : ℝ) : M → ℝ :=
  Function.extend χ (fun y => max 0 (min 1 (2 - bowlSize y / r))) fun _ => 0

/-- The part in the coordinates of the chart. -/
theorem spiralAmount_apply (hχ : IsSurfaceChart o h χ) (r : ℝ) (y : VecThree) :
    spiralAmount χ r (χ y) = max 0 (min 1 (2 - bowlSize y / r)) := hχ.2.1.extend_apply _ _ y

/-- Away from the base point nothing is turned. -/
theorem max_bowlSize_eq_zero (hr : 0 < r) {y : VecThree} (hy : y ∉ Metric.closedBall 0 (3 * r)) :
    max 0 (min 1 (2 - bowlSize y / r)) = 0 := by
  have h1 := norm_le_bowlSize y
  have h2 : 3 * r < ‖y‖ := by simpa using hy
  have h3 : 2 ≤ bowlSize y / r := (le_div_iff₀ hr).2 (by linarith)
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- The part depends continuously on the point. -/
theorem continuous_spiralAmount [T2Space M] (hχ : IsSurfaceChart o h χ) (hr : 0 < r) :
    Continuous (spiralAmount χ r) :=
  continuous_extend_const (isOpenEmbedding_of_preserves hχ.1 hχ.2.1 hχ.2.2.1)
    (continuous_const.max (continuous_const.min (continuous_const.sub
      (continuous_bowlSize.div_const r))))
    (isCompact_closedBall (0 : VecThree) (3 * r)) fun _ hy => max_bowlSize_eq_zero hr hy

/-- **The framing is turned near the base point only.** -/
theorem tsupport_spiralAmount_subset [T2Space M] (hχ : IsSurfaceChart o h χ) (hr : 0 < r) :
    tsupport (spiralAmount χ r) ⊆ χ '' Metric.closedBall 0 (3 * r) := by
  refine closure_minimal (fun p hp => ?_)
    ((isCompact_closedBall _ _).image hχ.1.continuous).isClosed
  by_contra h1
  by_cases h2 : ∃ y, χ y = p
  · obtain ⟨y, rfl⟩ := h2
    exact hp ((spiralAmount_apply hχ r y).trans (max_bowlSize_eq_zero hr fun hy => h1 ⟨y, hy, rfl⟩))
  · exact hp (Function.extend_apply' _ _ _ h2)

/-- At the base point the turn is complete. -/
theorem spiralAmount_zero (hχ : IsSurfaceChart o h χ) (r : ℝ) : spiralAmount χ r (χ 0) = 1 := by
  simp [spiralAmount_apply hχ, bowlSize]

/-- **On the surface and below it the framing is turned about the normal** and back about its first
vector. -/
theorem spiralQuat_eq_screw (hχ : IsSurfaceChart o h χ)
    (hN : IsNormalField (fun y => unitNormal F h (χ y)) r) (hδ : 0 < δ) {p : M} (hp : h p ≤ 0) :
    spiralQuat χ (fun y => unitNormal F h (χ y)) r δ σ p =
      screw (π * (σ * spiralAmount χ r p)) (unitNormal F h p) := by
  have hr := hN.pos
  by_cases h1 : ∃ y, χ y = p
  · obtain ⟨y, rfl⟩ := h1
    have hy : y 2 ≤ 0 := by
      rw [← sign_nonpos_iff, ← hχ.2.2.2 y, sign_nonpos_iff]
      exact hp
    by_cases hy0 : y = 0
    · rw [hy0, spiralAmount_zero hχ, spiralQuat, Function.extend_apply', screw_of_sin_eq_zero]
      · rw [mul_one, mul_comm, Real.sin_int_mul_pi]
      · rintro ⟨x, hx⟩
        exact bowl_ne_zero hr x (hχ.2.1 hx)
    · obtain ⟨x, hx, rfl⟩ := exists_bowl_eq hr hy hy0
      have h2 : π * (σ * spiralAmount χ r (χ (bowl r x))) = σ * spiralAngle (x 2) := by
        rw [spiralAmount_apply hχ, bowlSize_bowl hr hx, mul_div_cancel_left₀ _ hr.ne', spiralAngle]
        ring
      rw [spiralQuat_apply hχ hr, h2]
      by_cases h3 : |x 2| ≤ 1
      · rw [hN.spiralAxis_of_le hδ hx, cylinderNormal, cylinderPoint_eq hx h3]
      · have h4 : Real.sin (σ * spiralAngle (x 2)) = 0 := by
          rcases le_abs'.1 (le_of_not_ge h3) with h1 | h1
          · rw [spiralAngle_of_le h1, mul_zero, Real.sin_zero]
          · rw [spiralAngle_of_ge (zero_le_one.trans h1), Real.sin_int_mul_pi]
        rw [screw_of_sin_eq_zero h4, screw_of_sin_eq_zero h4]
  · have h2 : ¬∃ x, χ (bowl r x) = p := fun ⟨x, hx⟩ => h1 ⟨_, hx⟩
    rw [spiralQuat, Function.extend_apply' _ _ _ h2, spiralAmount, Function.extend_apply' _ _ _ h1,
      screw_of_sin_eq_zero (by simp)]

/-- **Near a base point the normal is a field of directions** as the axis of the spiral needs it. -/
theorem eventually_isNormalField {w : ℤ} (hF : Manifold.IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsZeroChart o F h χ w)
    (h0 : 0 < frameGradient F h (χ 0) 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsNormalField (fun y => unitNormal F h (χ y)) r := by
  have hg : ∀ i, Continuous fun y => frameGradient F h (χ y) i := fun i =>
    (continuous_frameGradient hF hh i).comp hχ.1.1.continuous
  have hgrad : Continuous fun y => gradVec F h (χ y) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi hg)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hg 0).continuousAt.eventually_const_lt h0)
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε3 (by norm_num : 0 < (1 : ℝ) / 3))] with r hr
  have hr1 : 3 * r < 1 := by linarith [hr.2.trans_le (min_le_right _ _)]
  have hrε : 3 * r < ε := by linarith [hr.2.trans_le (min_le_left _ _)]
  have hpos : ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), 0 < frameGradient F h (χ y) 0 :=
    fun y hy => hball y (Metric.closedBall_subset_ball hrε hy)
  have hne : ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), gradVec F h (χ y) ≠ 0 :=
    fun y hy h1 => (hpos y hy).ne' (by rw [← gradVec_apply, h1]; rfl)
  refine ⟨hr.1, ContinuousOn.smul (hgrad.norm.continuousOn.inv₀ fun y hy =>
    norm_ne_zero_iff.2 (hne y hy)) hgrad.continuousOn, fun y hy => norm_unitNormal (hne y hy),
    fun y hy => mul_pos (inv_pos.2 (norm_pos_iff.2 (hne y hy))) (hpos y hy), fun y hy hy2 hy0 h1 =>
    hy0 (hχ.2.1 y ⟨hy2, (mem_closedBall_zero_iff.1 hy).trans hr1.le⟩ ?_)⟩
  have h2 : ‖gradVec F h (χ y)‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hne y hy))
  exact ⟨(mul_eq_zero.1 (congrArg Complex.re h1)).resolve_left h2,
    (mul_eq_zero.1 (congrArg Complex.im h1)).resolve_left h2⟩

end FurtherProofs.KuperbergFramed

end
