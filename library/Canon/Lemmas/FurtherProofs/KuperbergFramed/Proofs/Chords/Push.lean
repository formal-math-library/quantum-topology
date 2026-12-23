/-
Pushing the points of a chart away from a plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Pushing points away from a plane

In a chart of a manifold a point `z` is pushed away from the plane `x 0 = 0`, the farther the larger
its distance from a second point `q` is. This depends continuously on both points, and no point is
pushed to `q` except `q` itself.

## Main definitions

* `pushPoint`: the pushed point.
* `IsPush`: the conditions on the amount of the push.

## Main results

* `IsPush.continuous_pushPoint`, `IsPush.eq_of_pushPoint_eq`: the two properties.
* `IsPush.tendsto_slope`: the velocity of a pushed point.
-/

open Set Metric Filter Topology Asymptotics

namespace FurtherProofs.KuperbergFramed

/-- The slope of a function between two points which both approach a point at which it is strictly
differentiable. -/
theorem tendsto_slope_of_hasStrictFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {g' : E →L[ℝ] F} {x₀ v : E}
    (hg : HasStrictFDerivAt g g' x₀) {ι : Type*} {l : Filter ι} {s : ι → ℝ} {a b : ι → E}
    (ha : Tendsto a l (𝓝 x₀)) (hb : Tendsto b l (𝓝 x₀))
    (hab : Tendsto (fun i => (s i)⁻¹ • (a i - b i)) l (𝓝 v)) :
    Tendsto (fun i => (s i)⁻¹ • (g (a i) - g (b i))) l (𝓝 (g' v)) := by
  have h1 := hg.isLittleO.comp_tendsto (ha.prodMk_nhds hb)
  have h2 : (fun i => (s i)⁻¹ • (g (a i) - g (b i) - g' (a i - b i))) =o[l] fun _ => (1 : ℝ) :=
    ((isBigO_refl (fun i => (s i)⁻¹) l).smul_isLittleO h1).trans_isBigO (hab.isBigO_one ℝ)
  have h3 := ((g'.continuous.tendsto v).comp hab).add (isLittleO_one_iff ℝ |>.1 h2)
  rw [add_zero] at h3
  refine h3.congr fun i => ?_
  simp only [Function.comp_apply, map_smul, ← smul_add, add_sub_cancel]

variable {M : Type*} [TopologicalSpace M]

/-- The point `z` moves away from the plane `x 0 = 0` of the chart `φ`, the farther the larger its
distance from the point `q` is. The function `κ` localises this. -/
noncomputable def pushPoint (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (κ : M → ℝ)
    (C : ℝ) (q z : M) : M :=
  open Classical in if z ∈ φ.source then φ.symm (φ z +
    (C * κ q * κ z * ‖φ z - φ q‖ * φ z 0) • EuclideanSpace.single 0 1) else z

/-- The conditions under which `FurtherProofs.KuperbergFramed.pushPoint φ κ C` is continuous and
pushes no other point to the given one: the function `κ` is concentrated near a point of the plane
`x 0 = 0`. -/
structure IsPush (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (κ : M → ℝ) (C : ℝ) :
    Prop where
  /-- The localising function is continuous. -/
  continuous : Continuous κ
  /-- It has values between zero and one. -/
  mem_Icc : ∀ x, κ x ∈ Icc (0 : ℝ) 1
  /-- It vanishes outside a closed part of the chart. -/
  tsupport_subset : tsupport κ ⊆ φ.source
  /-- Points are pushed away from the plane. -/
  nonneg : 0 ≤ C
  /-- The distance from the plane grows at most by one half. -/
  mul_norm_le : ∀ q z, κ q ≠ 0 → κ z ≠ 0 → C * ‖φ z - φ q‖ ≤ 1 / 2
  /-- The push is short against the distance of the two points. -/
  mul_abs_le : ∀ z, κ z ≠ 0 → C * |φ z 0| ≤ 1 / 4
  /-- The points stay in the chart. -/
  mem_target : ∀ z, κ z ≠ 0 → ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    φ z + (t * φ z 0) • EuclideanSpace.single 0 1 ∈ φ.target

variable {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {κ : M → ℝ} {C : ℝ} {q z : M}

/-- Where the push does nothing. -/
theorem pushPoint_eq_self (hqz : κ q = 0 ∨ κ z = 0) : pushPoint φ κ C q z = z := by
  unfold pushPoint
  split_ifs with hz
  · rcases hqz with h1 | h1 <;> simp [h1, φ.left_inv hz]
  · rfl

/-- A point is not pushed away from itself. -/
theorem pushPoint_self (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (κ : M → ℝ) (C : ℝ)
    (q : M) : pushPoint φ κ C q q = q := by
  unfold pushPoint
  split_ifs with hq
  · simp [φ.left_inv hq]
  · rfl

namespace IsPush

variable (h : IsPush φ κ C)

include h

/-- The amount of the push. -/
theorem amount_mem (q z : M) : C * κ q * κ z * ‖φ z - φ q‖ ∈ Icc (0 : ℝ) (1 / 2) := by
  have h0 : 0 ≤ κ q * κ z := mul_nonneg (h.mem_Icc q).1 (h.mem_Icc z).1
  have h1 : κ q * κ z ≤ 1 := mul_le_one₀ (h.mem_Icc q).2 (h.mem_Icc z).1 (h.mem_Icc z).2
  have h2 : C * κ q * κ z * ‖φ z - φ q‖ = κ q * κ z * (C * ‖φ z - φ q‖) := by ring
  have h3 : 0 ≤ C * ‖φ z - φ q‖ := mul_nonneg h.nonneg (norm_nonneg _)
  rw [h2]
  refine ⟨mul_nonneg h0 h3, ?_⟩
  by_cases hq : κ q = 0
  · norm_num [hq]
  by_cases hz : κ z = 0
  · norm_num [hz]
  exact (mul_le_of_le_one_left h3 h1).trans (h.mul_norm_le q z hq hz)

/-- The displacement in the chart is small against the distance from the other point. -/
theorem norm_amount_mul_le (q z : M) :
    ‖(C * κ q * κ z * ‖φ z - φ q‖ * φ z 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖
      ≤ ‖φ z - φ q‖ / 4 := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul,
    Real.norm_of_nonneg (h.amount_mem q z).1]
  by_cases hz : κ z = 0
  · simp only [hz, mul_zero, zero_mul]
    positivity
  have h1 : κ q * κ z ≤ 1 := mul_le_one₀ (h.mem_Icc q).2 (h.mem_Icc z).1 (h.mem_Icc z).2
  have h2 : C * κ q * κ z * ‖φ z - φ q‖ * ‖φ z 0‖ =
      κ q * κ z * (C * |φ z 0|) * ‖φ z - φ q‖ := by
    rw [Real.norm_eq_abs (φ z 0)]
    ring
  rw [h2]
  have h3 := (mul_le_of_le_one_left (mul_nonneg h.nonneg (abs_nonneg (φ z 0))) h1).trans
    (h.mul_abs_le z hz)
  linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (φ z - φ q))]

/-- The pushed point in the chart. -/
theorem apply_pushPoint (hz : z ∈ φ.source) : pushPoint φ κ C q z ∈ φ.source ∧
    φ (pushPoint φ κ C q z) =
      φ z + (C * κ q * κ z * ‖φ z - φ q‖ * φ z 0) • EuclideanSpace.single 0 1 := by
  have h1 : φ z + (C * κ q * κ z * ‖φ z - φ q‖ * φ z 0) • EuclideanSpace.single 0 1 ∈ φ.target := by
    by_cases hκ : κ z = 0
    · simpa [hκ] using φ.map_source hz
    · exact h.mem_target z hκ _ (h.amount_mem q z)
  unfold pushPoint
  rw [if_pos hz]
  exact ⟨φ.map_target h1, φ.right_inv h1⟩

/-- **No other point is pushed to the given one.** -/
theorem eq_of_pushPoint_eq (hqz : pushPoint φ κ C q z = q) : z = q := by
  by_cases hz : z ∈ φ.source
  · obtain ⟨h1, h2⟩ := h.apply_pushPoint (q := q) hz
    have h3 := h.norm_amount_mul_le q z
    rw [← sub_eq_of_eq_add' h2, hqz, norm_sub_rev] at h3
    refine φ.injOn hz (hqz ▸ h1) (sub_eq_zero.1 (norm_eq_zero.1 ?_))
    linarith [norm_nonneg (φ z - φ q)]
  · unfold pushPoint at hqz
    rwa [if_neg hz] at hqz

/-- Off the chart there is no push. -/
theorem eventually_eq_zero (hq : q ∉ φ.source) : ∀ᶠ x in 𝓝 q, κ x = 0 := by
  filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds fun h1 => hq (h.tsupport_subset h1)]
    with x hx using image_eq_zero_of_notMem_tsupport hx

/-- A point which is pushed to a place near `p` by a point near `p` is near `p`. -/
theorem eventually_of_pushPoint_eq {p : M} {O : Set M} (hO : O ∈ 𝓝 p) :
    ∀ᶠ x in 𝓝 p ×ˢ 𝓝 p, ∀ z, pushPoint φ κ C x.1 z = x.2 → z ∈ O := by
  by_cases hp : p ∈ φ.source
  · have h1 : φ.symm ⁻¹' O ∈ 𝓝 (φ p) := (φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds
      (by rwa [φ.left_inv hp])
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
    have h2 : ∀ᶠ x in 𝓝 p, x ∈ φ.source ∧ φ x ∈ ball (φ p) (ε / 4) :=
      (φ.open_source.eventually_mem hp).and
        ((φ.continuousAt hp).eventually (ball_mem_nhds _ (by positivity)))
    filter_upwards [h2.prod_mk h2] with x hx z hzx
    have hz : z ∈ φ.source := by
      by_contra hz
      unfold pushPoint at hzx
      rw [if_neg hz] at hzx
      exact hz (hzx ▸ hx.2.1)
    have h3 := h.norm_amount_mul_le x.1 z
    rw [← sub_eq_of_eq_add' (h.apply_pushPoint (q := x.1) hz).2, hzx] at h3
    have h4 : φ z ∈ ball (φ p) ε := by
      have h5 := mem_ball_iff_norm.1 hx.1.2
      have h6 := mem_ball_iff_norm.1 hx.2.2
      have h7 : ‖φ z - φ x.1‖ ≤ ‖φ x.2 - φ z‖ + ‖φ x.2 - φ p‖ + ‖φ x.1 - φ p‖ := by
        have h8 : φ z - φ x.1 = -(φ x.2 - φ z) + (φ x.2 - φ p) - (φ x.1 - φ p) := by abel
        rw [h8]
        refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
        rw [norm_neg]
      have h9 : φ z - φ p = (φ z - φ x.1) + (φ x.1 - φ p) := by abel
      rw [mem_ball_iff_norm, h9]
      linarith [norm_add_le (φ z - φ x.1) (φ x.1 - φ p)]
    have h5 := hball h4
    rwa [mem_preimage, φ.left_inv hz] at h5
  · filter_upwards [(h.eventually_eq_zero hp).prod_mk hO] with x hx z hzx
    rw [pushPoint_eq_self (Or.inl hx.1)] at hzx
    exact hzx ▸ hx.2

/-- **The push is continuous.** -/
theorem continuous_pushPoint : Continuous fun x : M × M => pushPoint φ κ C x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases hz : x₀.2 ∈ φ.source
  · have hφ2 : ContinuousAt (fun x : M × M => φ x.2) x₀ :=
      (φ.continuousAt hz).comp continuousAt_snd
    have hb : ContinuousAt (fun x : M × M => C * κ x.1 * κ x.2 * ‖φ x.2 - φ x.1‖) x₀ := by
      by_cases hq : x₀.1 ∈ φ.source
      · exact ((continuousAt_const.mul (h.continuous.comp continuous_fst).continuousAt).mul
          (h.continuous.comp continuous_snd).continuousAt).mul
            (hφ2.sub ((φ.continuousAt hq).comp continuousAt_fst)).norm
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [continuousAt_fst.eventually (h.eventually_eq_zero hq)] with x hx
        simp [hx]
    have h1 := h.apply_pushPoint (q := x₀.1) hz
    have h2 : φ x₀.2 + (C * κ x₀.1 * κ x₀.2 * ‖φ x₀.2 - φ x₀.1‖ * φ x₀.2 0) •
        EuclideanSpace.single 0 1 ∈ φ.target := h1.2 ▸ φ.map_source h1.1
    have h3 : ContinuousAt (fun x : M × M => φ x.2 + (C * κ x.1 * κ x.2 * ‖φ x.2 - φ x.1‖ *
        φ x.2 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) x₀ :=
      hφ2.add ((hb.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
        hφ2)).smul continuousAt_const)
    refine ((φ.continuousAt_symm h2).comp_of_eq h3 rfl).congr ?_
    filter_upwards [continuousAt_snd.eventually (φ.open_source.eventually_mem hz)] with x hx
    unfold pushPoint
    rw [if_pos hx]
    rfl
  · refine continuousAt_snd.congr ?_
    filter_upwards [continuousAt_snd.eventually (h.eventually_eq_zero hz)] with x hx
    exact (pushPoint_eq_self (Or.inr hx)).symm

/-- **The velocity of a pushed point.** -/
theorem tendsto_slope {q₀ : M} (hq₀ : q₀ ∈ φ.source) {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    {q z : ι → M} (hs : ∀ᶠ i in l, 0 < s i) (hq : Tendsto q l (𝓝 q₀)) (hz : Tendsto z l (𝓝 q₀))
    {X : EuclideanSpace ℝ (Fin 3)}
    (hX : Tendsto (fun i => (s i)⁻¹ • (φ (z i) - φ (q i))) l (𝓝 X)) :
    Tendsto (fun i => (s i)⁻¹ • (φ (pushPoint φ κ C (q i) (z i)) - φ (q i))) l
      (𝓝 (X + (C * κ q₀ * κ q₀ * ‖X‖ * φ q₀ 0) • EuclideanSpace.single 0 1)) := by
  have hκ := h.continuous.tendsto q₀
  have h1 := ((PiLp.continuous_apply 2 _ (0 : Fin 3)).tendsto (φ q₀)).comp
    ((φ.continuousAt hq₀).tendsto.comp hz)
  refine (hX.add ((((((tendsto_const_nhds (x := C)).mul (hκ.comp hq)).mul (hκ.comp hz)).mul
    hX.norm).mul h1).smul_const (EuclideanSpace.single 0 (1 : ℝ)))).congr' ?_
  filter_upwards [hs, hz.eventually (φ.open_source.eventually_mem hq₀)] with i hi hzi
  rw [(h.apply_pushPoint hzi).2, add_sub_right_comm, smul_add, smul_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg hi.le]
  simp only [Function.comp_apply]
  congr 2
  ring

end IsPush

end FurtherProofs.KuperbergFramed
