/-
The fans of a framing with a spiral at a base point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanNormal
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Shell

/-!
# The fans of a framing with a spiral

A small spiral at a base point of an upper circle does not disturb the fans of the two handlebodies.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_isFan_upper`: the fan of the upper handlebody.
* `FurtherProofs.KuperbergFramed.eventually_isFan_lower`: the fan of the lower handlebody.
-/

open Set Filter Module Topology Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The multiple of a point in the horizontal directions. -/
def cylinderStretch (ρ : ℝ) (x : VecThree) : VecThree := !₂[ρ * x 0, ρ * x 1, x 2]

/-- Multiples depend continuously on the factor and the point. -/
theorem continuous_cylinderStretch :
    Continuous fun z : ℝ × VecThree => cylinderStretch z.1 z.2 := by
  unfold cylinderStretch
  fun_prop

/-- The multiple by one. -/
theorem cylinderStretch_one (x : VecThree) : cylinderStretch 1 x = x := by
  ext i
  fin_cases i <;> simp [cylinderStretch]

/-- The projection of a multiple. -/
theorem planeCoord_cylinderStretch (ρ : ℝ) (x : VecThree) :
    planeCoord (cylinderStretch ρ x) = ρ * planeCoord x := by
  rw [planeCoord_apply, planeCoord_apply]
  apply Complex.ext <;> simp [cylinderStretch]

/-- Points outside the cylinder are multiples of points on it. -/
theorem cylinderStretch_cylinderPoint {x : VecThree} (hx : 1 ≤ ‖planeCoord x‖) (hx2 : |x 2| ≤ 1) :
    cylinderStretch ‖planeCoord x‖ (cylinderPoint x) = x := by
  have h1 : ‖planeCoord x‖ ≠ 0 := by positivity
  obtain ⟨h2, h3⟩ := abs_le.1 hx2
  ext i
  fin_cases i
  · simp [cylinderStretch, cylinderPoint, max_eq_right hx, mul_div_cancel₀ _ h1]
  · simp [cylinderStretch, cylinderPoint, max_eq_right hx, mul_div_cancel₀ _ h1]
  · simp [cylinderStretch, cylinderPoint, h2, h3]

/-- The points of the cylinder of height two form a compact set. -/
theorem isCompact_cylinder : IsCompact {x : VecThree | ‖planeCoord x‖ = 1 ∧ |x 2| ≤ 1} := by
  have h1 : IsClosed {x : VecThree | ‖planeCoord x‖ = 1} :=
    isClosed_eq planeCoord.continuous.norm continuous_const
  have h2 : IsClosed {x : VecThree | |x 2| ≤ 1} :=
    isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const
  refine (isCompact_closedBall (0 : VecThree) 2).of_isClosed_subset (h1.inter h2) fun x hx => ?_
  refine mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ zero_le_two).2
  have h3 := norm_planeCoord_sq x
  rw [hx.1] at h3
  have h4 : x 2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hx.2
  rw [norm_sq_three]
  linarith

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {χ χ' Θ : VecThree → M}
  {r δ : ℝ} {σ : ℤ} {g : ℕ} {γ : Fin g → Circle → M}

/-- **Near the cylinder the direction of the upper fan is close to the normal.** -/
theorem exists_fanVelocity_near (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) (hN : IsNormalField (fun y => unitNormal F h (χ y)) r)
    (hχ' : Continuous χ')
    (hΘ : IsFan F {p | 0 ≤ 1 * h p} {p | 1 * h p ≤ 0} γ 1 (fun q => χ' (!₂[0, 1 / 2, 0] + q)) Θ)
    (hγ : ∀ j, ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), χ y = γ j 1 → y = 0)
    (hball : ∀ y ∈ Metric.closedBall (0 : VecThree) (3 * r), χ y ∉ χ' '' Metric.closedBall 0 1)
    {c : ℝ} (hc : 0 < c) : ∃ ρ > 1, ∀ x : VecThree, 1 ≤ ‖planeCoord x‖ → ‖planeCoord x‖ < ρ →
      |x 2| ≤ 1 → ∀ v, 0 < 1 * v 2 → Θ v = χ (bowl r x) →
        ‖‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v -
          cylinderNormal (fun y => unitNormal F h (χ y)) r x‖ ≤ c := by
  have key : ∀ᶠ ρ in 𝓝 (1 : ℝ), ∀ k ∈ {x : VecThree | ‖planeCoord x‖ = 1 ∧ |x 2| ≤ 1}, ∀ v,
      0 < 1 * v 2 → Θ v = χ (bowl r (cylinderStretch ρ k)) →
        ‖‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v -
          cylinderNormal (fun y => unitNormal F h (χ y)) r (cylinderStretch ρ k)‖ ≤ c := by
    refine isCompact_cylinder.eventually_forall_of_forall_eventually fun k hk => ?_
    have hk1 : cylinderPoint k = k := cylinderPoint_eq hk.1.le hk.2
    have hy : bowl r k ∈ Metric.closedBall (0 : VecThree) (3 * r) :=
      hk1 ▸ bowl_cylinderPoint_mem hN.pos k
    have hy2 : bowl r k 2 = 0 := by rw [bowl_apply_two, hk.1]; ring
    have hcyl : cylinderNormal (fun y => unitNormal F h (χ y)) r k =
        unitNormal F h (χ (bowl r k)) := by rw [cylinderNormal, hk1]
    have hg : gradVec F h (χ (bowl r k)) ≠ 0 := fun h0 => by
      have h1 := hN.norm_eq _ hy
      rw [unitNormal, h0, smul_zero, norm_zero] at h1
      exact zero_ne_one h1
    have h1 := eventually_fanVelocity hF hh (.inl rfl) hχ hχ' hΘ hy2
      (fun j hj => bowl_ne_zero hN.pos k (hγ j _ hy hj)) (hball _ hy) hg (half_pos hc)
    have h2 : Tendsto (fun z : ℝ × VecThree => cylinderStretch z.1 z.2) (𝓝 (1, k)) (𝓝 k) := by
      have h3 := continuous_cylinderStretch.tendsto (1, k)
      rwa [cylinderStretch_one] at h3
    have h3 := ((hχ.1.continuous.comp (contDiff_bowl r).continuous).tendsto k).comp h2
    have h4 := (hN.continuous_cylinderNormal.tendsto k).comp h2
    filter_upwards [h3.eventually h1, Metric.tendsto_nhds.1 h4 (c / 2) (half_pos hc)]
      with z hz1 hz2 v hv hvz
    have h5 := hz1 v hv hvz
    rw [Function.comp_apply, dist_eq_norm, hcyl] at hz2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (unitNormal F h (χ (bowl r k))) _).trans ?_
    rw [norm_sub_rev (unitNormal F h (χ (bowl r k)))]
    linarith
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨1 + ε, by linarith, fun x hx1 hx2 hx3 v hv hvx => ?_⟩
  have hx := cylinderStretch_cylinderPoint hx1 hx3
  have h1 := hall (y := ‖planeCoord x‖) (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith) (cylinderPoint x) ⟨norm_planeCoord_cylinderPoint_eq hx1, by
      simp [cylinderPoint, abs_le]⟩ v hv (by rw [hx, hvx])
  rwa [hx] at h1

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The points of the interior of a handlebody. -/
theorem pos_of_isFan {ε : ℝ} {e : VecThree → M}
    (hΘ : IsFan F {p | 0 ≤ ε * h p} {p | ε * h p ≤ 0} γ ε e Θ) {v : VecThree} (hv : 0 < ε * v 2) :
    0 < ε * h (Θ v) := by
  obtain ⟨-, -, -, -, ⟨d, -, -, hop, -⟩, -⟩ := hΘ
  exact not_le.1 (hop.subset (mem_image_of_mem Θ hv)).1.2

/-- **The upper fan of a framing with a small spiral.** -/
theorem eventually_isFan_upper (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) (hN : IsNormalField (fun y => unitNormal F h (χ y)) r)
    (hχ' : Continuous χ')
    (hΘ : IsFan F {p | 0 ≤ 1 * h p} {p | 1 * h p ≤ 0} γ 1 (fun q => χ' (!₂[0, 1 / 2, 0] + q)) Θ)
    (hγ : ∀ j, ∀ y ∈ Metric.closedBall (0 : VecThree) (12 * r), χ y = γ j 1 → y = 0)
    (hball : ∀ y ∈ Metric.closedBall (0 : VecThree) (12 * r), χ y ∉ χ' '' Metric.closedBall 0 1)
    (σ : ℤ) : ∀ᶠ δ in 𝓝[>] 0, IsFan (spiralFrame F h χ r δ σ) {p | 0 ≤ 1 * h p}
      {p | 1 * h p ≤ 0} γ 1 (fun q => χ' (!₂[0, 1 / 2, 0] + q)) Θ := by
  have hr := hN.pos
  have h3 : Metric.closedBall (0 : VecThree) (3 * r) ⊆ Metric.closedBall 0 (12 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨c, hc, hgap⟩ := hN.exists_gap
  obtain ⟨ρ, hρ, hnear⟩ := exists_fanVelocity_near hF hh hχ hN hχ' hΘ (fun j y hy => hγ j y (h3 hy))
    (fun y hy => hball y (h3 hy)) (half_pos hc)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (sub_pos.2 hρ))] with δ hδ
  have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
  have hδρ : 1 + δ < ρ := by linarith [hδ.2.trans_le (min_le_right _ _)]
  refine isFan_of_rotor hΘ one_ne_zero (continuous_spiralQuat hχ hN hδ.1 hδ1 σ)
    (normSq_spiralQuat hχ hN hδ.1) (spiralFrame_apply hχ hN hδ.1) fun p _ => ?_
  by_cases hp : p ∈ spiralShell χ r δ
  swap
  · exact .inl (eventually_spiralQuat_eq_one hχ hN hδ.1 hp)
  refine .inr ⟨fun j hj => ?_, .inr ⟨1 - c ^ 2 / 8, by linarith [pow_pos hc 2], ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := spiralShell_subset hr hδ1 hp
    rw [hγ j y hy hj] at hp
    exact apply_zero_notMem_spiralShell hχ hr hp
  obtain ⟨x₀, hx₀, rfl⟩ := hp
  have hU : IsOpen {x : VecThree | ‖planeCoord x‖ < ρ ∧ |x 2| < 1} :=
    (isOpen_lt planeCoord.continuous.norm continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs continuous_const)
  have hemb := isOpenEmbedding_of_preserves (contMDiff_comp_bowl hχ r) (injective_comp_bowl hχ hr)
    (preserves_comp_bowl hχ hr)
  filter_upwards [hemb.isOpenMap.image_mem_nhds (hU.mem_nhds ⟨hx₀.1.trans_lt hδρ,
    abs_lt.2 ⟨by linarith [hx₀.2.1], by linarith [hx₀.2.2]⟩⟩)]
  rintro _ ⟨x, hx, rfl⟩ v hv hvx
  have hx1 : 1 ≤ ‖planeCoord x‖ := by
    by_contra! h1
    have h2 : bowl r x 2 ≤ 0 := by
      rw [bowl_apply_two]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by nlinarith [norm_nonneg (planeCoord x)])
    have h4 := pos_of_isFan hΘ hv
    rw [hvx, one_mul] at h4
    rw [← sign_nonpos_iff, ← hχ.2.2.2, sign_nonpos_iff] at h2
    exact h4.not_ge h2
  have hV0 : 0 < ‖fanVelocity F Θ v‖ := norm_pos_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)
  have h1 := inner_rotor_screw_le (σ * spiralAngle (x 2)) (hN.norm_spiralAxis hδ.1 x)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hV0.ne']) hc.le (hgap δ x hx1)
    (hnear x hx1 hx.1 hx.2.le v hv hvx)
  rw [real_inner_smul_left, inv_mul_le_iff₀ hV0] at h1
  rw [one_mul, spiralQuat_apply hχ hr, mul_comm _ ‖_‖]
  exact h1

/-- **The lower fan of a framing with a small spiral.** -/
theorem eventually_isFan_lower (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) (hn : unitNormal F h (χ 0) = EuclideanSpace.single 0 1)
    (hN : ∀ᶠ r in 𝓝[>] 0, IsNormalField (fun y => unitNormal F h (χ y)) r) (hχ' : Continuous χ')
    (hΘ : IsFan F {p | 0 ≤ -1 * h p} {p | -1 * h p ≤ 0} γ (-1)
      (fun q => χ' (!₂[0, -1 / 2, 0] + q)) Θ)
    (hγ : ∀ j, χ 0 ≠ γ j 1) (hball : χ 0 ∉ χ' '' Metric.closedBall 0 1) :
    ∀ᶠ r in 𝓝[>] 0, ∀ δ, 0 < δ → δ ≤ 1 → ∀ σ, IsFan (spiralFrame F h χ r δ σ) {p | 0 ≤ -1 * h p}
      {p | -1 * h p ≤ 0} γ (-1) (fun q => χ' (!₂[0, -1 / 2, 0] + q)) Θ := by
  have hg : gradVec F h (χ 0) ≠ 0 := fun h0 => by
    rw [unitNormal, h0, smul_zero] at hn
    simpa using congrArg (fun v : VecThree => v 0) hn
  have h1 := eventually_fanVelocity hF hh (.inr rfl) hχ hχ' hΘ (y := 0) rfl hγ hball hg
    (η := 1 / 4) (by norm_num)
  have h2 : ∀ᶠ p in 𝓝 (χ 0), ‖unitNormal F h p - EuclideanSpace.single 0 1‖ < 1 / 4 := by
    have h3 : ContinuousAt (fun p => unitNormal F h p) (χ 0) := by
      unfold unitNormal
      have h4 := (continuous_gradVec hF hh).continuousAt (x := χ 0)
      exact (h4.norm.inv₀ (norm_ne_zero_iff.2 hg)).smul h4
    simp only [← dist_eq_norm]
    exact Metric.tendsto_nhds.1 (hn ▸ h3.tendsto) _ (by norm_num)
  have h3 : ∀ᶠ p in 𝓝 (χ 0), ∀ j, p ≠ γ j 1 := eventually_all.2 fun j => eventually_ne_nhds (hγ j)
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 (h1.and (h2.and h3))
  filter_upwards [hN, eventually_image_closedBall_subset hχ.1.continuous (hUo.mem_nhds h0U)]
    with r hr hrU δ hδ hδ1 σ
  refine isFan_of_rotor hΘ (by norm_num) (continuous_spiralQuat hχ hr hδ hδ1 σ)
    (normSq_spiralQuat hχ hr hδ) (spiralFrame_apply hχ hr hδ) fun p _ => ?_
  by_cases hp : p ∈ spiralShell χ r δ
  swap
  · exact .inl (eventually_spiralQuat_eq_one hχ hr hδ hp)
  have hpU := hrU (spiralShell_subset hr.pos hδ1 hp)
  refine .inr ⟨(hU p hpU).2.2, .inr ⟨0, zero_lt_one, ?_⟩⟩
  filter_upwards [hUo.mem_nhds hpU] with x hx v hv hvx
  obtain ⟨e1, e2, -⟩ := hU x hx
  have hneg := pos_of_isFan hΘ hv
  rw [hvx] at hneg
  have hgx : gradVec F h x ≠ 0 := fun h0 => by
    rw [unitNormal, h0, smul_zero, zero_sub, norm_neg] at e2
    norm_num at e2
  have hV0 : 0 < ‖fanVelocity F Θ v‖ := norm_pos_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)
  have hV1 : ‖‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hV0.ne']
  have e3 := e1 v hv hvx
  rw [hn] at e3
  rw [spiralQuat_eq_screw hχ hr hδ (by linarith)]
  have hn1 := norm_unitNormal hgx
  have e4 := norm_rotor_screw_sub_le hn1 (π * (σ * spiralAmount χ r x))
  have hT1 := norm_rotor (normSq_screw hn1 (π * (σ * spiralAmount χ r x)))
    (EuclideanSpace.single 0 1)
  set T := rotor (screw (π * (σ * spiralAmount χ r x)) (unitNormal F h x))
    (EuclideanSpace.single 0 1)
  rw [PiLp.norm_single, norm_one] at hT1
  have e5 := norm_sub_le_norm_sub_add_norm_sub (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)
    (EuclideanSpace.single 0 1) T
  rw [norm_sub_rev (EuclideanSpace.single 0 1) T] at e5
  have e6 := norm_sub_sq_real (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) T
  rw [hV1, hT1, real_inner_smul_left] at e6
  have e7 : 0 ≤ ‖fanVelocity F Θ v‖⁻¹ * inner ℝ (fanVelocity F Θ v) T := by
    nlinarith [norm_nonneg (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v - T)]
  have e8 := (mul_nonneg_iff_of_pos_left (inv_pos.2 hV0)).1 e7
  linarith

end FurtherProofs.KuperbergFramed

end
