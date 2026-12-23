/-
The crossings of the tube of a handle slide in both feet of a handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideCrossings
import Canon.Lemmas.FurtherNotions.KirbyValue.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.Lifts

/-!
# Crossings in both feet

The tube round the component over which another one slides crosses a sphere of the cut radially.
This sphere is drawn in both feet of the handle.  The tube runs out of one of them and into the
other one, in both along rays.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.radiusAt`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.placeAt`: the distance from the centre
  of a foot and the places of the rays.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.rayMap`: the parallel at one place.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.IsCrossing.eventually_foot`: the tube
  near a crossing.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.IsCrossing.exists_eq_radius`: all
  parallels cross all spheres near the cut.
-/

open Set Function Filter Metric Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Near a parameter there is only one map to the ball of a foot that draws a band and has a given
value. -/
theorem Region.eventuallyEq_of_ball_lift {R : Region} {φ : AttachingMap} (hφ : φ ∈ R.feet)
    {e : Bool} {f : ℝ × ℝ → R.Front} {q₀ : ℝ × ℝ} {k k' : ℝ × ℝ → Space} (hk : ContinuousAt k q₀)
    (hk' : ContinuousAt k' q₀) (hv : ‖k q₀‖ < 2) (h0 : k' q₀ = k q₀)
    (h : ∀ᶠ q in 𝓝 q₀, φ e (k q) ∈ R.trace {f q})
    (h' : ∀ᶠ q in 𝓝 q₀, φ e (k' q) ∈ R.trace {f q}) : k' =ᶠ[𝓝 q₀] k := by
  have hφc := (R.isFeet.contDiff φ hφ e).continuous
  have h1 : (fun q => φ e (k' q)) =ᶠ[𝓝 q₀] fun q => φ e (k q) := by
    refine Region.eventuallyEq_of_lift (p := φ e (k q₀)) ?_
      (hφc.continuousAt.comp hk).tendsto h' h
    have h2 := (hφc.continuousAt.comp hk').tendsto
    rwa [comp_apply, h0] at h2
  filter_upwards [h1, hk.norm.eventually_lt_const hv,
    hk'.norm.eventually_lt_const (show ‖k' q₀‖ < 2 by rwa [h0])] with q h2 h3 h4
  exact (R.isFeet.injective φ hφ φ hφ e e _ (mem_closedBall_zero_iff.2 h4.le) _
    (mem_closedBall_zero_iff.2 h3.le) h2).2.2

/-- A point of the front boundary is drawn at most once in the ball of a foot. -/
theorem Region.eq_of_mem_trace_ball {R : Region} {x : R.Front} {φ : AttachingMap} (hφ : φ ∈ R.feet)
    {e : Bool} {v w : Space} (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2) (h : φ e v ∈ R.trace {x})
    (h' : φ e w ∈ R.trace {x}) : v = w := by
  rw [← mem_closedBall_zero_iff] at hv hw
  obtain h1 | ⟨ψ, hψ, b, u, hu, h1, h2⟩ := Region.rel_of_mem_trace h h'
  · exact (R.isFeet.injective φ hφ φ hφ e e v hv w hw h1).2.2
  · have h3 := (R.isFeet.injective φ hφ ψ hψ e b v hv u (mem_closedBall_of_mem_shell hu) h1).2.1
    have h4 := (R.isFeet.injective φ hφ ψ hψ e (!b) w hw (invert u)
      (mem_closedBall_of_mem_shell (invert_mem_shell hu)) h2).2.1
    simp [h3] at h4

/-- The reflection `mirror` is injective. -/
theorem mirror_injective (e : Bool) : Injective (mirror e) := fun v w h => by
  rw [← mirror_mirror e v, h, mirror_mirror]

/-- The directions over the square are not zero. -/
theorem boxDirection_ne_zero (top : Bool) (q : ℝ × ℝ) : boxDirection top q ≠ 0 := fun h => by
  have h1 := norm_boxDirection top q
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Multiples of the directions over the square determine the directions. -/
theorem eq_of_smul_boxDirection_eq {top : Bool} {r r' : ℝ} (hr : 0 < r) {q q' : ℝ × ℝ}
    (h : r • boxDirection top q = r' • boxDirection top q') : q = q' := by
  rw [boxDirection, boxDirection, smul_smul, smul_smul] at h
  exact eq_of_smul_boxVector_eq (mul_pos hr (inv_pos.2 (sqrt_box_pos _))) h

/-- The inversion of a ray in the ball of one foot is a ray in the ball of the other foot. -/
theorem invert_mirror_boxDirection (f top : Bool) {r : ℝ} (hr : 0 < r) (a z : ℝ) :
    invert (mirror f (r • boxDirection top (a, z))) =
      mirror (!f) (r⁻¹ • boxDirection top (a, 1 - z)) := by
  have h : ∀ v, mirror false v = v := fun v => by
    ext i
    fin_cases i <;> rfl
  cases f
  · rw [h, invert_smul_boxDirection hr, Bool.not_false, mirror_smul, mirror_boxDirection,
      sub_sub_cancel]
  · rw [mirror_smul, mirror_boxDirection, invert_smul_boxDirection hr, Bool.not_true, h]

namespace OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

section

variable {e top : Bool} {ρ : ℝ × ℝ × ℝ → ℝ} {y x σ s₀ : ℝ} {n : ℤ}

/-- A parallel of the core that runs along a ray. -/
def rayMap (e top : Bool) (ρ : ℝ × ℝ × ℝ → ℝ) (z y σ : ℝ) (n : ℤ) (q : ℝ × ℝ) : Space :=
  mirror e (ρ (q.2, y, σ * q.1 - n) • boxDirection top (1 / 2 + q.2 / 4, z))

/-- In the middle of the ribbon the map `rayMap` is the point of the ray at the distance `ρ`. -/
theorem rayMap_apply (hs : σ * s₀ - n = x) (z : ℝ) : rayMap e top ρ z y σ n (s₀, 0) =
    mirror e (ρ (0, y, x) • boxDirection top (1 / 2, z)) := by
  simp [rayMap, hs]

/-- The map `rayMap` is smooth where the distance `ρ` is. -/
theorem contDiffAt_rayMap (hs : σ * s₀ - n = x) (hρ : ContDiffAt ℝ ∞ ρ (0, y, x)) (z : ℝ) :
    ContDiffAt ℝ ∞ (rayMap e top ρ z y σ n) (s₀, 0) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.2, y, σ * q.1 - n)) (s₀, 0) := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ρ (q.2, y, σ * q.1 - n)) (s₀, 0) :=
    ContDiffAt.comp (g := ρ) _ (by simpa [hs] using hρ) h1
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => boxDirection top (1 / 2 + q.2 / 4, z)) (s₀, 0) :=
    (contDiff_boxDirection top).contDiffAt.comp _ (by fun_prop)
  exact (contDiff_mirror e).contDiffAt.comp _ (h2.smul h3)

/-- The derivative of `rayMap` along the ribbon is a multiple of the direction of the ray. -/
theorem fderiv_rayMap (hs : σ * s₀ - n = x) (hρ : ContDiffAt ℝ ∞ ρ (0, y, x)) (z : ℝ) :
    fderiv ℝ (rayMap e top ρ z y σ n) (s₀, 0) (1, 0) =
      mirror e ((σ * fderiv ℝ ρ (0, y, x) (0, 0, 1)) • boxDirection top (1 / 2, z)) := by
  have h1 : HasDerivAt (fun u : ℝ => rayMap e top ρ z y σ n (u, 0))
      (fderiv ℝ (rayMap e top ρ z y σ n) (s₀, 0) (1, 0)) s₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) s₀
      ((contDiffAt_rayMap hs hρ z).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
  have h2 : HasDerivAt (fun u : ℝ => ((0 : ℝ), y, σ * u - n)) (0, 0, σ) s₀ := by
    simpa using (hasDerivAt_const s₀ (0 : ℝ)).prodMk ((hasDerivAt_const s₀ y).prodMk
      (((hasDerivAt_id s₀).const_mul σ).sub_const (n : ℝ)))
  have h3 : HasDerivAt (fun u : ℝ => ρ (0, y, σ * u - n)) (fderiv ℝ ρ (0, y, x) (0, 0, σ)) s₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((0 : ℝ), y, σ * u - n)) s₀
      (by simpa [hs] using (hρ.differentiableAt (by simp)).hasFDerivAt) h2
  have h4 : HasDerivAt (fun u : ℝ => rayMap e top ρ z y σ n (u, 0))
      (mirror e (fderiv ℝ ρ (0, y, x) (0, 0, σ) • boxDirection top (1 / 2, z))) s₀ := by
    have h5 := h3.smul_const (boxDirection top (1 / 2, z))
    have h6 := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ =>
      ρ (0, y, σ * u - n) • boxDirection top (1 / 2, z)) s₀
      ((contDiff_mirror e).differentiable (by simp) _).hasFDerivAt h5
    rw [fderiv_mirror] at h6
    simpa [rayMap, comp_def] using h6
  rw [h1.unique h4]
  congr 2
  rw [show ((0 : ℝ), (0 : ℝ), σ) = σ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]

end

section

variable {φ : AttachingMap} {f : Bool} {p w l u : ℝ} {R : ℝ × ℝ × ℝ → ℝ}

/-- The distance from the centre of the foot `φ e` near a crossing. -/
def radiusAt (f : Bool) (R : ℝ × ℝ × ℝ → ℝ) (e : Bool) : ℝ × ℝ × ℝ → ℝ :=
  if e = f then R else R⁻¹

/-- The places in the foot `φ e` near a crossing. -/
def placeAt (f : Bool) (p w : ℝ) (e : Bool) (y : ℝ) : ℝ :=
  if e = f then p + w * (y - 3 / 4) else 1 - (p + w * (y - 3 / 4))

/-- Near a crossing the tube is radial in both feet. -/
theorem IsCrossing.eventually_foot (h : S.IsCrossing φ f p w l u R) (e : Bool) {y x : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc l u) : ∀ᶠ q in 𝓝 (0, y, x),
      ContDiffAt ℝ ∞ (radiusAt f R e) q ∧ radiusAt f R e q ∈ Ioo (1 / 2 : ℝ) 2 ∧
        φ e (mirror e (radiusAt f R e q • boxDirection (V.legSide φ)
          (1 / 2 + q.1 / 4, placeAt f p w e q.2.1))) ∈ V.region.trace {S.tube q} := by
  have h1 := (nhds_le_nhdsSet (show ((0 : ℝ), y, x) ∈ {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc l u from
    ⟨rfl, hy, hx⟩)) h.mem_trace
  obtain rfl | he := eq_or_ne e f
  · rw [radiusAt, if_pos rfl]
    simp only [placeAt, if_true]
    exact h1
  obtain rfl : e = !f := by cases e <;> cases f <;> simp_all
  rw [radiusAt, if_neg he]
  simp only [placeAt, if_neg he]
  filter_upwards [h1] with q hq
  obtain ⟨h2, ⟨h3, h4⟩, h5⟩ := hq
  have h0 : 0 < R q := by linarith
  rw [Pi.inv_apply]
  refine ⟨h2.inv h0.ne', ⟨?_, ?_⟩, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) h0]
    linarith
  · rw [inv_lt_comm₀ h0 (by norm_num)]
    linarith
  have h6 : mirror f (R q • boxDirection (V.legSide φ)
      (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4))) ∈ shell := by
    rw [shell, mem_ofPred_eq, norm_mirror, norm_smul, norm_boxDirection, mul_one,
      Real.norm_of_nonneg h0.le]
    exact ⟨h3, h4⟩
  rw [← invert_mirror_boxDirection f _ h0]
  exact Region.mem_trace_of_rel h5 (Region.apply_mem_outside h.mem_feet (invert_mem_shell h6)
    (apply_invert_mem_carrier h.mem_feet f h6 h5.1.1)) (Or.inr ⟨φ, h.mem_feet, f, _, h6, rfl, rfl⟩)

/-- The distance from the centre takes all values near the cut. -/
theorem IsCrossing.exists_eq_radius (h : S.IsCrossing φ f p w l u R) (e : Bool) : ∃ δ > 0,
    ∀ y ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ico (cutRadius (fun _ => S.radius) φ e)
      (cutRadius (fun _ => S.radius) φ e + δ), ∃ x ∈ Icc l u, radiusAt f R e (0, y, x) = r := by
  have hc : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc l u, ContinuousAt (radiusAt f R e) (0, y, x) :=
    fun y hy x hx => (h.eventually_foot e hy hx).self_of_nhds.1.continuousAt
  have h0 : ∀ e, 0 < cutRadius (fun _ => S.radius) φ e := fun e => by
    linarith [(cutRadius_mem (c := fun _ => S.radius) (φ := φ) S.radius_mem e).1]
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ Icc l u, ∃ b ∈ Icc l u, ∀ y ∈ Icc (0 : ℝ) 1,
      radiusAt f R e (0, y, a) < cutRadius (fun _ => S.radius) φ e ∧
        cutRadius (fun _ => S.radius) φ e < radiusAt f R e (0, y, b) := by
    have hl : l ∈ Icc l u := left_mem_Icc.2 h.lt.le
    have hu : u ∈ Icc l u := right_mem_Icc.2 h.lt.le
    obtain rfl | he := eq_or_ne e f
    · refine ⟨l, hl, u, hu, fun y hy => ?_⟩
      rw [radiusAt, if_pos rfl]
      exact ⟨h.lower_lt y hy, h.lt_upper y hy⟩
    obtain rfl : e = !f := by cases e <;> cases f <;> simp_all
    refine ⟨u, hu, l, hl, fun y hy => ?_⟩
    have h1 := (h.eventually_foot f hy hl).self_of_nhds.2.1.1
    rw [radiusAt, if_pos rfl] at h1
    rw [radiusAt, if_neg he, cutRadius_not, Pi.inv_apply, Pi.inv_apply]
    exact ⟨inv_strictAnti₀ (h0 f) (h.lt_upper y hy),
      inv_strictAnti₀ (by linarith) (h.lower_lt y hy)⟩
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) (f := fun y => radiusAt f R e (0, y, b)) fun y hy =>
      ((hc y hy b hb).comp (f := fun y : ℝ => ((0 : ℝ), y, b)) (by fun_prop)).continuousWithinAt
  refine ⟨radiusAt f R e (0, y₀, b) - cutRadius (fun _ => S.radius) φ e,
    sub_pos.2 (hab y₀ hy₀).2, fun y hy r hr => ?_⟩
  rw [add_sub_cancel] at hr
  have h1 : uIcc a b ⊆ Icc l u := uIcc_subset_Icc ha hb
  obtain ⟨x, hx, hxr⟩ := intermediate_value_uIcc (f := fun x => radiusAt f R e (0, y, x))
    (fun x hx => ((hc y hy x (h1 hx)).comp (f := fun x : ℝ => ((0 : ℝ), y, x))
      (by fun_prop)).continuousWithinAt)
    (mem_uIcc_of_le ((hab y hy).1.le.trans hr.1) (hr.2.le.trans (hmin hy)))
  exact ⟨x, h1 hx, hxr⟩

/-- The distance from the centre grows in one foot and decreases in the other one. -/
theorem IsCrossing.deriv_radiusAt (h : S.IsCrossing φ f p w l u R) (e : Bool) {y x : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc l u) :
    0 < (if e = f then 1 else -1) * fderiv ℝ (radiusAt f R e) (0, y, x) (0, 0, 1) := by
  have h1 := h.deriv_pos y hy x hx
  obtain rfl | he := eq_or_ne e f
  · rwa [radiusAt, if_pos rfl, if_pos rfl, one_mul]
  have h2 := (h.eventually_foot f hy hx).self_of_nhds
  rw [radiusAt, if_pos rfl] at h2
  have h3 : 0 < R (0, y, x) := by linarith [h2.2.1.1]
  have h4 : HasFDerivAt R⁻¹ _ (0, y, x) := (hasDerivAt_inv h3.ne').comp_hasFDerivAt (0, y, x)
    (h2.1.differentiableAt (by simp)).hasFDerivAt
  rw [radiusAt, if_neg he, if_neg he, h4.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have := inv_pos.2 (pow_pos h3 2)
  nlinarith

end

end OneHandlebody.StraightSlide

end FurtherNotions.RelativeHandlebody

end
