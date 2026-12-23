/-
A star-shaped hypersurface which becomes a graph over the plane of the rim under the inversion.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Lasagna.Twist.Handle.CappedShape
import Canon.Lemmas.Port.Analysis.FibreDiffeomorph
import Canon.Lemmas.Port.Analysis.SmoothTransitionSlope

/-!
# The graph over the plane of the rim

Adding a small multiple of the squared distance from the spot, away from the spot, to `y₂ - 1`
gives a function whose zero set is a hypersurface star-shaped about the origin.  It is the plane
`y₂ = 1` around the spot, and the inversion carries it to the graph of a small function of the norm
over `z₂ = 0`, which a shear flattens.

## Main definitions and results

* `Lasagna.StandardHandle.graphSphere`, `Lasagna.StandardHandle.exists_graphRadius`: the
  hypersurface and its radial function.
* `Lasagna.StandardHandle.uninvert_mem_graphSphere_iff`: its inversion is a graph.
* `Lasagna.StandardHandle.exists_graphShear`: the shear.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace Lasagna.StandardHandle

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The squared distance `v` from the spot, faded out below `1/25`. -/
def graphWeight (v : ℝ) : ℝ :=
  if v ≤ 1 / 100 then 0 else v * Real.smoothTransition (2 - (25 * v)⁻¹)

theorem graphWeight_of_le {v : ℝ} (h : v ≤ 1 / 50) : graphWeight v = 0 := by
  unfold graphWeight
  split_ifs with h'
  · rfl
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  have hv : 0 < v := by linarith
  rw [sub_nonpos, le_inv_comm₀ two_pos (by positivity)]
  linarith

theorem graphWeight_of_ge {v : ℝ} (h : 1 / 25 ≤ v) : graphWeight v = v := by
  rw [graphWeight, if_neg (by linarith), Real.smoothTransition.one_of_one_le, mul_one]
  have : (25 * v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

theorem contDiff_graphWeight : ContDiff ℝ ∞ graphWeight := contDiff_iff_contDiffAt.2 fun v => by
  rcases lt_or_ge v (1 / 50) with h | h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with t ht using graphWeight_of_le ht.le)
  · refine ContDiffAt.congr_of_eventuallyEq (f := fun t : ℝ =>
      t * Real.smoothTransition (2 - (25 * t)⁻¹)) (contDiffAt_id.mul
        (Real.smoothTransition.contDiff.contDiffAt.comp v
          (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).inv
            (by simp only [id]; linarith))))) ?_
    filter_upwards [lt_mem_nhds (show (1 : ℝ) / 100 < v by linarith)] with t ht
      using if_neg ht.not_ge

/-- The slope of the weight. -/
theorem exists_hasDerivAt_graphWeight (v : ℝ) :
    ∃ p q, HasDerivAt graphWeight (p + q) v ∧ graphWeight v = v * p ∧ p ∈ Icc (0 : ℝ) 1 ∧
      q ∈ Icc (0 : ℝ) 4 ∧ (q ≠ 0 → v ≤ 1 / 25) := by
  rcases lt_or_ge v (1 / 50) with h | h
  · exact ⟨0, 0, ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with t ht using graphWeight_of_le ht.le)).congr_deriv
        (by simp), by rw [graphWeight_of_le h.le, mul_zero], ⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, by norm_num⟩, fun h => absurd rfl h⟩
  have hv : 0 < v := by linarith
  refine ⟨Real.smoothTransition (2 - (25 * v)⁻¹),
    deriv Real.smoothTransition (2 - (25 * v)⁻¹) * (25 * v)⁻¹, ?_,
    by rw [graphWeight, if_neg (by linarith)],
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨mul_nonneg (Real.deriv_smoothTransition_nonneg _) (by positivity), ?_⟩, fun hq => ?_⟩
  · refine (HasDerivAt.congr_of_eventuallyEq (f := fun t : ℝ =>
      t * Real.smoothTransition (2 - (25 * t)⁻¹)) ?_ ?_)
    · refine ((hasDerivAt_id v).mul ((Real.hasDerivAt_smoothTransition _).comp v
        ((((hasDerivAt_id v).const_mul 25).fun_inv (by simp only [id]; positivity)).const_sub
          2))).congr_deriv ?_
      simp only [id, Function.comp_apply]
      field_simp
    · filter_upwards [lt_mem_nhds (show (1 : ℝ) / 100 < v by linarith)] with t ht
        using if_neg ht.not_ge
  · refine (mul_le_mul (Port.deriv_smoothTransition_le_two _) ?_ (by positivity) (by norm_num)).trans
      (le_of_eq (by norm_num : (2 : ℝ) * 2 = 4))
    rw [inv_le_comm₀ (by positivity) two_pos]
    linarith
  · by_contra hlt
    refine hq (mul_eq_zero_of_left (Real.deriv_smoothTransition_of_one_le ?_) _)
    have : (25 * v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [not_le.1 hlt])
    linarith

/-- The equation of the hypersurface. -/
def graphLevel (y : E4) : ℝ := y 2 - 1 + graphWeight (‖y - spot‖ ^ 2) / 20

/-- The hypersurface. -/
def graphSphere : Set E4 := {y | graphLevel y = 0}

theorem contDiff_graphLevel : ContDiff ℝ ∞ graphLevel :=
  ((contDiff_coord 2).sub contDiff_const).add
    ((contDiff_graphWeight.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

theorem norm_sub_spot_sq (y : E4) :
    ‖y - spot‖ ^ 2 = (y 0 - 2) ^ 2 + y 1 ^ 2 + (y 2 - 1) ^ 2 + y 3 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spot]

theorem norm_spot_sq : ‖spot‖ ^ 2 = 5 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, spot]
  norm_num

theorem graphLevel_zero : graphLevel 0 = -3 / 4 := by
  rw [graphLevel, zero_sub, norm_neg, norm_spot_sq, graphWeight_of_ge (by norm_num),
    PiLp.zero_apply]
  norm_num

theorem graphLevel_pos {y : E4} (h : 40 ≤ ‖y‖) : 0 < graphLevel y := by
  have h2 : |y 2| ≤ ‖y‖ := PiLp.norm_apply_le y 2
  have hs : ‖spot‖ ≤ 3 := by nlinarith [norm_spot_sq, norm_nonneg spot]
  have hd : ‖y‖ - 3 ≤ ‖y - spot‖ := by linarith [norm_sub_norm_le y spot]
  have hsq : (‖y‖ - 3) ^ 2 ≤ ‖y - spot‖ ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
  rw [graphLevel, graphWeight_of_ge (by nlinarith)]
  nlinarith [(abs_le.1 h2).1]

/-- The equation grows along the rays more than linearly. -/
theorem exists_hasDerivAt_graphLevel (y : E4) (s : ℝ) :
    ∃ d, HasDerivAt (fun t : ℝ => graphLevel (t • y)) d s ∧ graphLevel (s • y) < s * d := by
  set V : ℝ → ℝ := fun t => t ^ 2 * ‖y‖ ^ 2 - 2 * t * (2 * y 0 + y 2) + 5
  have hV : ∀ t : ℝ, ‖t • y - spot‖ ^ 2 = V t := fun t => by
    rw [norm_sub_spot_sq]
    simp [V, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    ring
  obtain ⟨p, q, hd, hp, ⟨hp0, hp1⟩, ⟨hq0, hq4⟩, hq⟩ := exists_hasDerivAt_graphWeight (V s)
  have hVd : HasDerivAt V (2 * s * ‖y‖ ^ 2 - 2 * (2 * y 0 + y 2)) s := by
    refine ((((hasDerivAt_pow 2 s).mul_const (‖y‖ ^ 2)).sub
      (((hasDerivAt_id s).const_mul 2).mul_const _)).add_const 5).congr_deriv ?_
    norm_num
  refine ⟨y 2 + (p + q) * (2 * s * ‖y‖ ^ 2 - 2 * (2 * y 0 + y 2)) / 20, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => t * y 2 - 1) (y 2) s := by
      simpa using ((hasDerivAt_id s).mul_const (y 2)).sub_const 1
    refine (h1.add ((hd.comp s hVd).div_const 20)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [graphLevel, hV]
  simp only [graphLevel, hV, hp, PiLp.smul_apply, smul_eq_mul]
  -- `c` is the product of the point with the spot, less that of the spot with itself
  set c := s * (2 * y 0 + y 2) - 5 with hc
  have hVc : -5 ≤ V s + 2 * c := by
    simp only [V, hc]
    nlinarith [sq_nonneg s, sq_nonneg ‖y‖, mul_nonneg (sq_nonneg s) (sq_nonneg ‖y‖)]
  have h1 : -5 ≤ p * (V s + 2 * c) := by nlinarith
  have h2 : -4 ≤ q * (V s + c) := by
    rcases eq_or_ne q 0 with h0 | h0
    · simp [h0]
    have hV25 := hq h0
    have hc2 : c ^ 2 ≤ 5 * V s := by
      rw [← hV, norm_sub_spot_sq, hc]
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (s * y 0 - 2 - 2 * (s * y 2 - 1)), sq_nonneg (s * y 1),
        sq_nonneg (s * y 3)]
    have hV0 : 0 ≤ V s := hV s ▸ sq_nonneg _
    have : |c| ≤ 1 := abs_le_of_sq_le_sq (by linarith) zero_le_one
    nlinarith [(abs_le.1 this).1]
  have e : s * (y 2 + (p + q) * (2 * s * ‖y‖ ^ 2 - 2 * (2 * y 0 + y 2)) / 20) -
      (s * y 2 - 1 + V s * p / 20) = 1 + (p * (V s + 2 * c) + 2 * (q * (V s + c))) / 20 := by
    simp only [V, hc]
    ring
  linarith

/-- **The radial function of the hypersurface.** -/
theorem exists_graphRadius :
    ∃ τ : E4 → ℝ, (∀ y : E4, y ≠ 0 → ContDiffAt ℝ ∞ τ y) ∧
      (∀ (y : E4) (c : ℝ), 0 < c → τ (c • y) = τ y) ∧
      (∀ y : E4, y ≠ 0 → 0 < τ y ∧ (τ y / ‖y‖) • y ∈ graphSphere) ∧
      ∀ x ∈ graphSphere, τ x = ‖x‖ := by
  have hcl : IsClosed graphSphere :=
    isClosed_eq contDiff_graphLevel.continuous continuous_const
  have hc : IsCompact graphSphere := Metric.isCompact_of_isClosed_isBounded hcl
    (isBounded_iff_forall_norm_le.2 ⟨40, fun y hy => by
      by_contra h
      exact (graphLevel_pos (not_le.1 h).le).ne' hy⟩)
  have h0 : (0 : E4) ∉ graphSphere := fun h => by
    have : graphLevel 0 = 0 := h
    rw [graphLevel_zero] at this
    norm_num at this
  have huniq : ∀ y : E4, y ≠ 0 → ∃! s : ℝ, 0 < s ∧ s • y ∈ graphSphere := fun y hy => by
    choose d hd hlt using exists_hasDerivAt_graphLevel y
    have hcont : Continuous fun t : ℝ => graphLevel (t • y) :=
      contDiff_graphLevel.continuous.comp (continuous_id.smul continuous_const)
    have hmono : StrictMonoOn (fun t : ℝ => graphLevel (t • y) / t) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (hcont.continuousOn.div continuousOn_id
        fun t ht => (mem_Ioi.1 ht).ne') fun t ht => ?_
      rw [interior_Ioi, mem_Ioi] at ht
      have hq : HasDerivAt (fun t : ℝ => graphLevel (t • y) / t) _ t :=
        (hd t).fun_div (hasDerivAt_id t) ht.ne'
      rw [hq.deriv]
      exact div_pos (by linarith [hlt t]) (sq_pos_of_pos ht)
    have hn := norm_pos_iff.2 hy
    obtain ⟨t, ht, he⟩ : (0 : ℝ) ∈ (fun t : ℝ => graphLevel (t • y)) '' Icc 0 (40 / ‖y‖) := by
      refine intermediate_value_Icc (by positivity) hcont.continuousOn ⟨?_, ?_⟩
      · show graphLevel ((0 : ℝ) • y) ≤ 0
        rw [zero_smul, graphLevel_zero]
        norm_num
      · refine (graphLevel_pos ?_).le
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => by
      simp only [← e, zero_smul, graphLevel_zero] at he
      norm_num at he
    refine ⟨t, ⟨ht0, he⟩, fun u hu => hmono.injOn hu.1 ht0 ?_⟩
    simp only [show graphLevel (u • y) = 0 from hu.2, he, zero_div]
  have hloc : ∀ x ∈ graphSphere, ∃ Φ : E4 → ℝ, ContDiffAt ℝ ∞ Φ x ∧
      (∀ᶠ z in 𝓝 x, z ∈ graphSphere → Φ z = 0) ∧ fderiv ℝ Φ x x ≠ 0 := fun x hx => by
    refine ⟨graphLevel, contDiff_graphLevel.contDiffAt, Eventually.of_forall fun z hz => hz,
      fun hne => ?_⟩
    obtain ⟨d, hd, hlt⟩ := exists_hasDerivAt_graphLevel x 1
    rw [one_smul, show graphLevel x = 0 from hx, one_mul] at hlt
    rw [← (hasDerivAt_along_ray contDiff_graphLevel.contDiffAt).unique hd] at hlt
    exact hlt.ne' hne
  obtain ⟨τ, h1, h2, h3, h4, -⟩ := Manifold.exists_radialFunction hc h0 huniq hloc
  exact ⟨τ, h1, h2, h3, h4⟩

/-- Both hypersurfaces are the plane `y₂ = 1` on the rays near the spot. -/
theorem exists_common_point {y : E4} (h : ‖y - spot‖ ≤ 1 / 18) :
    ∃ c : ℝ, 0 < c ∧ c • y ∈ cappedSphere ∧ c • y ∈ graphSphere := by
  have hn : ‖y - spot‖ ^ 2 ≤ 1 / 324 := by nlinarith [norm_nonneg (y - spot)]
  rw [norm_sub_spot_sq] at hn
  have h2 : 17 / 18 ≤ y 2 := by
    have := abs_le_of_sq_le_sq (show (y 2 - 1) ^ 2 ≤ (1 / 18) ^ 2 by
      nlinarith [sq_nonneg (y 0 - 2), sq_nonneg (y 1), sq_nonneg (y 3)]) (by norm_num)
    linarith [(abs_le.1 this).1]
  have hy0 : 0 < y 2 := by linarith
  set q : E4 := (y 2)⁻¹ • y with hq
  have hq2 : q 2 = 1 := by simp [q, hy0.ne']
  have hd : (q 0 - 2) ^ 2 + q 1 ^ 2 + q 3 ^ 2 ≤ 1 / 50 := by
    have e : (q 0 - 2) ^ 2 + q 1 ^ 2 + q 3 ^ 2 =
        ((y 0 - 2 - 2 * (y 2 - 1)) ^ 2 + y 1 ^ 2 + y 3 ^ 2) / y 2 ^ 2 := by
      simp [q]
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (y 0 - 2) + (y 2 - 1)), sq_nonneg (y 1), sq_nonneg (y 3)]
  refine ⟨_, inv_pos.2 hy0, mem_cappedSphere_of_flat hq2 (by linarith), ?_⟩
  show graphLevel q = 0
  rw [graphLevel, hq2, graphWeight_of_le (by rw [norm_sub_spot_sq, hq2]; linarith)]
  norm_num

/-- The height of the graph. -/
def graphHeight (z : E4) : ℝ := Real.smoothTransition (2 - 4 * ‖z‖ ^ 2) / 200

theorem contDiff_graphHeight : ContDiff ℝ ∞ graphHeight :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))).div_const _

/-- **The inversion of the hypersurface is a graph.** -/
theorem uninvert_mem_graphSphere_iff {z : E4} (hz : z ≠ 0) :
    uninvert z ∈ graphSphere ↔ z 2 + graphHeight z = 0 := by
  have hn := norm_pos_iff.2 hz
  have he : graphLevel (uninvert z) = (10 * ‖z‖ ^ 2)⁻¹ * (z 2 + graphHeight z) := by
    have e2 : uninvert z 2 - 1 = (10 * ‖z‖ ^ 2)⁻¹ * z 2 := by simp [uninvert, spot]
    rw [graphLevel, e2, norm_uninvert_sub, graphHeight]
    unfold graphWeight
    split_ifs with h
    · rw [inv_pow, one_div, inv_le_inv₀ (by positivity) (by norm_num)] at h
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith)]
      ring
    · rw [show (25 * ((10 * ‖z‖)⁻¹) ^ 2)⁻¹ = 4 * ‖z‖ ^ 2 by field_simp; ring]
      field_simp
      ring
  show graphLevel (uninvert z) = 0 ↔ _
  rw [he, mul_eq_zero, or_iff_right (by positivity)]

/-- **The shear which flattens the graph.** -/
theorem exists_graphShear :
    ∃ H : E4 ≃ₘ[ℝ] E4, ∀ z, H z = z + graphHeight z • EuclideanSpace.single (2 : Fin 4) 1 := by
  set e : E4 := EuclideanSpace.single (2 : Fin 4) 1 with he
  have hs := contDiff_graphHeight
  have hslope : ∀ z : E4, 0 < 1 + fderiv ℝ graphHeight z e := fun z => by
    have hd : HasFDerivAt graphHeight
        ((deriv Real.smoothTransition (2 - 4 * ‖z‖ ^ 2) / 200) •
          (-(4 : ℝ) • (2 : ℝ) • innerSL ℝ z)) z := by
      have h1 : HasFDerivAt (fun z : E4 => 2 - 4 * ‖z‖ ^ 2) (-(4 : ℝ) • (2 : ℝ) • innerSL ℝ z) z := by
        refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (4 : ℝ)).const_sub
          (2 : ℝ)).congr_fderiv ?_
        ext w
        simp [two_smul]
      refine (((Real.hasDerivAt_smoothTransition _).comp_hasFDerivAt z h1).mul_const
        (200 : ℝ)⁻¹).congr_fderiv ?_ |>.congr_of_eventuallyEq
          (Eventually.of_forall fun w => by simp [graphHeight, div_eq_mul_inv])
      ext w
      simp
      ring
    rw [hd.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, he,
      EuclideanSpace.inner_single_right]
    have hb := Port.deriv_smoothTransition_le_two (2 - 4 * ‖z‖ ^ 2)
    have hb0 := Real.deriv_smoothTransition_nonneg (2 - 4 * ‖z‖ ^ 2)
    rcases le_or_gt (1 / 2) (‖z‖ ^ 2) with hz | hz
    · rw [Real.deriv_smoothTransition_of_nonpos (by linarith)]
      simp
    have h2 : |z 2| ≤ 1 := by
      have := PiLp.norm_apply_le z 2
      rw [Real.norm_eq_abs] at this
      nlinarith [norm_nonneg z, abs_nonneg (z 2)]
    simp only [starRingEnd_apply, star_trivial, one_mul]
    nlinarith [(abs_le.1 h2).2, mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hb0]
  let φ : E4 → E4 := fun z => z + graphHeight z • e
  have hline : ∀ (z : E4) (t : ℝ), HasDerivAt (fun t : ℝ => t + graphHeight (z + t • e))
      (1 + fderiv ℝ graphHeight (z + t • e) e) t := fun z t => by
    have hl : HasDerivAt (fun t : ℝ => z + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add z
    exact (hasDerivAt_id t).add
      ((hs.differentiable (by simp) (z + t • e)).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t • e) t hl)
  have hinj : Injective φ := fun z z' h => by
    have hz : z' = z + (graphHeight z - graphHeight z') • e := by
      rw [sub_smul, add_sub, eq_sub_iff_add_eq]
      exact h.symm
    have hm := strictMono_of_hasDerivAt_pos (hline z) fun t => hslope _
    have h0 : graphHeight z - graphHeight z' = 0 := hm.injective <| by simp [← hz]
    rw [hz, h0, zero_smul, add_zero]
  have hsurj : Surjective φ := fun w => by
    have hc : Continuous fun t : ℝ => t + graphHeight (w + t • e) :=
      continuous_iff_continuousAt.2 fun t => (hline w t).continuousAt
    have hb : ∀ z, 0 ≤ graphHeight z ∧ graphHeight z ≤ 1 := fun z => by
      unfold graphHeight
      constructor <;> linarith [Real.smoothTransition.nonneg (2 - 4 * ‖z‖ ^ 2),
        Real.smoothTransition.le_one (2 - 4 * ‖z‖ ^ 2)]
    obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ (fun t : ℝ => t + graphHeight (w + t • e)) '' Icc (-1) 1 :=
      intermediate_value_Icc (by norm_num) hc.continuousOn
        ⟨by linarith [(hb (w + (-1 : ℝ) • e)).2], by linarith [(hb (w + (1 : ℝ) • e)).1]⟩
    refine ⟨w + t • e, ?_⟩
    show w + t • e + graphHeight (w + t • e) • e = w
    rw [add_assoc, ← add_smul]
    exact (congrArg (fun r : ℝ => w + r • e) ht).trans (by simp)
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.add (hs.smul contDiff_const)
  obtain ⟨H, hH⟩ := Port.exists_diffeomorph_of_bijective hφ ⟨hinj, hsurj⟩ fun z => by
      have hf : HasFDerivAt φ
          (ContinuousLinearMap.id ℝ E4 + (fderiv ℝ graphHeight z).smulRight e) z :=
        (hasFDerivAt_id z).add ((hs.differentiable (by simp) z).hasFDerivAt.smul_const e)
      rw [hf.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply] at hv
      have hv' : v = -(fderiv ℝ graphHeight z v • e) := eq_neg_of_add_eq_zero_left hv
      have hc : fderiv ℝ graphHeight z v * (1 + fderiv ℝ graphHeight z e) = 0 := by
        have h := congrArg (fderiv ℝ graphHeight z) hv'
        rw [map_neg, map_smul, smul_eq_mul] at h
        linarith
      rw [hv', (mul_eq_zero.1 hc).resolve_right (hslope z).ne', zero_smul, neg_zero]
  exact ⟨H, fun z => congrFun hH z⟩

end Lasagna.StandardHandle

end
