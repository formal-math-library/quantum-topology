/-
The nearest-point retraction of the proofs is the official nearest-point projection.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.GordonLitherland.Branched.SurfaceRetraction
import Canon.Published3.Analysis.NearestPoint

/-!
# Nearest-point projections in the proofs and officially

Officially a map is the nearest-point projection of the `δ`-neighbourhood of a set `F` onto `F` when
its value at each point of the neighbourhood is the only nearest point of `F`.  The proofs ask, for
subsets of Euclidean 3-space, that it is continuous, that its values are nearest points and that
every foot of a perpendicular shorter than `δ` is a value.  By Federer's theorem on sets of positive
reach the last condition follows from the uniqueness of nearest points.

The proof follows the argument of Motzkin and Bunt: by Brouwer's fixed point theorem the ray from
the nearest point through a point of the neighbourhood keeps its nearest point up to the distance
`δ`.

## Main result

* `Published3.Links.isNearestRetraction_iff`: the two notions agree for positive `δ`.
-/

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace Published3.Links.NearestPoint

section Metric

variable {X : Type*} [MetricSpace X] {A : Set X} {δ : ℝ} {ρ : X → X}

/-- The value is a nearest point. -/
theorem dist_eq (h : IsNearestPointProjection A δ ρ) {x : X} (hx : x ∈ thickening δ A) :
    dist x (ρ x) = infDist x A := by
  refine le_antisymm ((le_infDist ⟨_, (h x hx).1⟩).2 fun a ha => ?_)
    (infDist_le_dist_of_mem (h x hx).1)
  by_cases hne : a = ρ x
  · rw [hne]
  · exact ((h x hx).2 a ha hne).le

/-- A nearest point is the value. -/
theorem eq_of_dist_le (h : IsNearestPointProjection A δ ρ) {x a : X} (hx : x ∈ thickening δ A)
    (ha : a ∈ A) (hd : dist x a ≤ dist x (ρ x)) : a = ρ x :=
  by_contra fun hne => ((h x hx).2 a ha hne).not_ge hd

/-- The value is at distance less than `δ`. -/
theorem dist_lt (h : IsNearestPointProjection A δ ρ) {x : X} (hx : x ∈ thickening δ A) :
    dist x (ρ x) < δ := by
  rw [dist_eq h hx]
  exact (mem_thickening_iff_infDist_lt ⟨_, (h x hx).1⟩).1 hx

/-- A set with a nearest-point projection is closed. -/
theorem isClosed (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) : IsClosed A := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hx' := closure_subset_thickening hδ A hx
  have h1 := dist_eq h hx'
  rw [(mem_closure_iff_infDist_zero ⟨_, (h x hx').1⟩).1 hx, dist_eq_zero] at h1
  rw [h1]
  exact (h x hx').1

/-- In a proper space the nearest-point projection is continuous. -/
theorem continuousOn [ProperSpace X] (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) :
    ContinuousOn ρ (thickening δ A) := by
  intro x hx
  have hK : IsCompact (closedBall x (infDist x A + 2) ∩ A) :=
    (isCompact_closedBall _ _).inter_right (isClosed h hδ)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun q hq hc => ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x one_pos)] with y hy hb
    refine ⟨?_, (h y hy).1⟩
    have h1 := dist_triangle_left (ρ y) x y
    have h2 := infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
    rw [dist_eq h hy] at h1
    rw [mem_ball] at hb
    rw [mem_closedBall]
    linarith
  · obtain ⟨ι, hι, hq'⟩ := mapClusterPt_iff_ultrafilter.1 hc
    have hx1 : Tendsto id (ι : Filter X) (𝓝 x) := hι.trans nhdsWithin_le_nhds
    have hl : Tendsto (fun y => dist y (ρ y)) ι (𝓝 (dist x q)) := hx1.dist hq'
    have hr : Tendsto (fun y => infDist y A) ι (𝓝 (infDist x A)) :=
      ((continuous_infDist_pt A).tendsto x).comp hx1
    have he : ∀ᶠ y in (ι : Filter X), dist y (ρ y) = infDist y A := by
      filter_upwards [hι self_mem_nhdsWithin] with y hy using dist_eq h hy
    refine eq_of_dist_le h hx hq.2 (le_of_eq ?_)
    rw [dist_eq h hx]
    exact tendsto_nhds_unique hl (hr.congr' (he.mono fun _ => Eq.symm))

end Metric

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set E} {δ : ℝ} {ρ : E → E}

/-- The ray from the nearest point of `x` through `x` keeps its nearest point. -/
theorem apply_extend (h : IsNearestPointProjection A δ ρ) {x : E} (hx : x ∉ A) {s : ℝ}
    (hs : 0 ≤ s) (hxs : infDist x A + s < δ) (hne : A.Nonempty) :
    x + (s / ‖x - ρ x‖) • (x - ρ x) ∈ thickening δ A ∧
      ρ (x + (s / ‖x - ρ x‖) • (x - ρ x)) = ρ x := by
  have hδ : 0 < δ := by linarith [infDist_nonneg (x := x) (s := A)]
  have hxδ : x ∈ thickening δ A := (mem_thickening_iff_infDist_lt hne).2 (by linarith)
  have hmem : ∀ z ∈ closedBall (0 : E) 1, x + s • z ∈ thickening δ A := fun z hz => by
    refine (mem_thickening_iff_infDist_lt hne).2 (lt_of_le_of_lt ?_ hxs)
    refine (infDist_le_infDist_add_dist (y := x)).trans (add_le_add_right ?_ _)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs (mem_closedBall_zero_iff.1 hz)
  have hn : ∀ z ∈ closedBall (0 : E) 1, ‖x - ρ (x + s • z)‖ ≠ 0 := fun z hz h0 =>
    hx (sub_eq_zero.1 (norm_eq_zero.1 h0) ▸ (h _ (hmem z hz)).1)
  -- a fixed point of the direction away from the nearest point
  obtain ⟨z, hz, hfix⟩ := Brouwer.exists_fixedPoint_closedBall
    (f := fun z => ‖x - ρ (x + s • z)‖⁻¹ • (x - ρ (x + s • z))) (by
      have hc : ContinuousOn (fun z => x - ρ (x + s • z)) (closedBall (0 : E) 1) :=
        continuousOn_const.sub ((continuousOn h hδ).comp (by fun_prop) hmem)
      exact (hc.norm.inv₀ hn).smul hc) (fun z hz => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn z hz)])
  have hz1 : ‖z‖ = 1 := by
    rw [← hfix, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn z hz)]
  set y := x + s • z with hy
  have hxy : x - ρ y = ‖x - ρ y‖ • z := by
    conv_rhs => rw [← hfix, smul_smul, mul_inv_cancel₀ (hn z hz), one_smul]
  have hd : dist y (ρ y) = s + ‖x - ρ y‖ := by
    have e : y - ρ y = (s + ‖x - ρ y‖) • z := by
      rw [add_smul, ← hxy, hy]
      abel
    rw [dist_eq_norm, e, norm_smul, hz1, mul_one, Real.norm_of_nonneg (by positivity)]
  have hρ : ρ y = ρ x := by
    refine eq_of_dist_le h hxδ (h y (hmem z hz)).1 ?_
    have h1 := infDist_le_dist_of_mem (x := y) (h x hxδ).1
    have h2 : dist y x = s := by
      rw [dist_eq_norm, hy, add_sub_cancel_left, norm_smul, hz1, mul_one, Real.norm_of_nonneg hs]
    rw [← dist_eq h (hmem z hz), hd] at h1
    rw [dist_eq_norm x (ρ y)]
    linarith [dist_triangle y x (ρ x)]
  have hyx : x + (s / ‖x - ρ x‖) • (x - ρ x) = y := by
    rw [hy, ← hfix, hρ, smul_smul, div_eq_mul_inv]
  rw [hyx]
  exact ⟨hmem z hz, hρ⟩

/-- The set lies outside the ball of radius `δ` that touches it at the nearest point of `x`, on the
side of `x`. -/
theorem inner_le (h : IsNearestPointProjection A δ ρ) {x : E} (hx : x ∈ thickening δ A) {a : E}
    (ha : a ∈ A) : 2 * δ * ⟪x - ρ x, a - ρ x⟫_ℝ ≤ ‖x - ρ x‖ * ‖a - ρ x‖ ^ 2 := by
  by_cases hxA : x ∈ A
  · have e : x = ρ x := eq_of_dist_le h hx hxA (by rw [dist_self]; exact dist_nonneg)
    rw [← e]
    simp
  have hne : A.Nonempty := ⟨a, ha⟩
  have hr : 0 < ‖x - ρ x‖ := norm_pos_iff.2 fun h0 => hxA (sub_eq_zero.1 h0 ▸ (h x hx).1)
  have hrδ : ‖x - ρ x‖ < δ := by
    rw [← dist_eq_norm]
    exact dist_lt h hx
  have key : ∀ t ∈ Ioo ‖x - ρ x‖ δ,
      2 * t * ⟪x - ρ x, a - ρ x⟫_ℝ ≤ ‖x - ρ x‖ * ‖a - ρ x‖ ^ 2 := fun t ht => by
    obtain ⟨hy, hρ⟩ := apply_extend h hxA (s := t - ‖x - ρ x‖) (by linarith [ht.1])
      (by rw [← dist_eq h hx, dist_eq_norm]; linarith [ht.2]) hne
    have e : x + ((t - ‖x - ρ x‖) / ‖x - ρ x‖) • (x - ρ x) =
        ρ x + (t / ‖x - ρ x‖) • (x - ρ x) := by
      rw [sub_div, div_self hr.ne', sub_smul, one_smul]
      abel
    rw [e] at hy hρ
    have h1 := infDist_le_dist_of_mem (x := ρ x + (t / ‖x - ρ x‖) • (x - ρ x)) ha
    rw [← dist_eq h hy, hρ, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e2 : ρ x + (t / ‖x - ρ x‖) • (x - ρ x) - a =
        (t / ‖x - ρ x‖) • (x - ρ x) - (a - ρ x) := by abel
    rw [e2, norm_sub_sq_real, real_inner_smul_left] at h2
    have h3 : 2 * (t / ‖x - ρ x‖ * ⟪x - ρ x, a - ρ x⟫_ℝ) ≤ ‖a - ρ x‖ ^ 2 := by linarith
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hr] at h3
    linarith
  have hlim : Tendsto (fun t : ℝ => 2 * t * ⟪x - ρ x, a - ρ x⟫_ℝ) (𝓝[<] δ)
      (𝓝 (2 * δ * ⟪x - ρ x, a - ρ x⟫_ℝ)) :=
    (Continuous.tendsto (by fun_prop) δ).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hrδ) key)

/-- **Federer's theorem**: every foot of a perpendicular shorter than `δ` is the nearest point. -/
theorem eq_of_inner_nonpos (h : IsNearestPointProjection A δ ρ) {q v : E} (hq : q ∈ A)
    (hv : ‖v‖ < δ) (hn : ∀ w ∈ posTangentConeAt A q, ⟪v, w⟫_ℝ ≤ 0) : ρ (q + v) = q := by
  have hδ : 0 < δ := (norm_nonneg v).trans_lt hv
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, q + t • v ∈ thickening δ A := fun t ht => by
    refine mem_thickening_iff.2 ⟨q, hq, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans_lt hv
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT one_pos
  -- the scaled displacement of the nearest point of `q + t v` from `q`
  let w : ℝ → E := fun t => t⁻¹ • (ρ (q + t • v) - q)
  have hw : ∀ t ∈ Ioo (0 : ℝ) 1, ρ (q + t • v) = q + t • w t := fun t ht => by
    rw [smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, add_sub_cancel]
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, q + t • v - ρ (q + t • v) = t • (v - w t) := fun t ht => by
    rw [hw t ht, smul_sub]
    abel
  have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ‖v - w t‖ ≤ ‖v‖ := fun t ht => by
    have h1 := infDist_le_dist_of_mem (x := q + t • v) hq
    rw [← dist_eq h (hmem t ht), dist_eq_norm, dist_eq_norm, hd t ht, add_sub_cancel_left,
      norm_smul, norm_smul] at h1
    exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 ht.1.ne')
  -- the touching ball at the nearest point of `q + t v`
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a ∈ A, 2 * δ * ⟪v - w t, a - (q + t • w t)⟫_ℝ ≤
      ‖v - w t‖ * ‖a - (q + t • w t)‖ ^ 2 := fun t ht a ha => by
    have h1 := inner_le h (hmem t ht) ha
    rw [hd t ht, hw t ht, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.1.le] at h1
    refine le_of_mul_le_mul_left ?_ ht.1
    linarith
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    refine (isCompact_closedBall (0 : E) (2 * ‖v‖)).tendsto_nhds_of_unique_mapClusterPt ?_
      fun u _ hc => ?_
    · filter_upwards [hI] with t ht
      rw [mem_closedBall_zero_iff]
      have h1 := norm_sub_norm_le (w t) v
      rw [norm_sub_rev] at h1
      linarith [hbd t ht]
    · obtain ⟨ι, hι, hu⟩ := mapClusterPt_iff_ultrafilter.1 hc
      have ht0 : Tendsto (fun t : ℝ => t) ι (𝓝 0) := hι.trans nhdsWithin_le_nhds
      have hIι : ∀ᶠ t in (ι : Filter ℝ), t ∈ Ioo (0 : ℝ) 1 := hι hI
      have hcone : u ∈ posTangentConeAt A q := by
        refine mem_tangentConeAt_of_seq (ι : Filter ℝ) (fun t => Real.toNNReal t⁻¹)
          (fun t => t • w t) (by simpa using ht0.smul hu) ?_ (hu.congr' ?_)
        · filter_upwards [hIι] with t ht
          rw [← hw t ht]
          exact (h _ (hmem t ht)).1
        · filter_upwards [hIι] with t ht
          rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.1.le), smul_smul,
            inv_mul_cancel₀ ht.1.ne', one_smul]
      have h1 : ∀ᶠ t in (ι : Filter ℝ),
          2 * δ * -⟪v - w t, w t⟫_ℝ ≤ t * (‖v - w t‖ * ‖w t‖ ^ 2) := by
        filter_upwards [hIι] with t ht
        have h2 := hin t ht q hq
        rw [sub_add_cancel_left, inner_neg_right, norm_neg, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht.1.le] at h2
        refine le_of_mul_le_mul_left ?_ ht.1
        linarith
      have h2 : 2 * δ * -⟪v - u, u⟫_ℝ ≤ 0 * (‖v - u‖ * ‖u‖ ^ 2) :=
        le_of_tendsto_of_tendsto (((tendsto_const_nhds.sub hu).inner hu).neg.const_mul _)
          (ht0.mul ((tendsto_const_nhds.sub hu).norm.mul (hu.norm.pow 2))) h1
      rw [inner_sub_left, real_inner_self_eq_norm_sq, zero_mul] at h2
      have h3 := hn u hcone
      have h4 : ‖u‖ ^ 2 ≤ 0 := by
        by_contra h5
        nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
  have hx : q + v ∈ thickening δ A := mem_thickening_iff.2 ⟨q, hq, by
    rwa [dist_eq_norm, add_sub_cancel_left]⟩
  have ha := (h _ hx).1
  set a := ρ (q + v) with hadef
  have hlim : 2 * δ * ⟪v, a - q⟫_ℝ ≤ ‖v‖ * ‖a - q‖ ^ 2 := by
    have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have e1 : Tendsto (fun t => v - w t) (𝓝[>] 0) (𝓝 v) := by
      simpa using tendsto_const_nhds.sub hw0
    have e2 : Tendsto (fun t => a - (q + t • w t)) (𝓝[>] 0) (𝓝 (a - q)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.add (ht0.smul hw0))
    refine le_of_tendsto_of_tendsto ((e1.inner e2).const_mul _) (e1.norm.mul (e2.norm.pow 2)) ?_
    filter_upwards [hI] with t ht using hin t ht a ha
  by_contra hne
  have h1 := (h _ hx).2 q hq (Ne.symm hne)
  rw [← hadef, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at h1
  have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  have e : q + v - a = v - (a - q) := by abel
  have h3 : 0 < ‖a - q‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  rw [e, norm_sub_sq_real] at h2
  nlinarith

end Inner

end Published3.Links.NearestPoint

namespace Published3.Links

open NearestPoint Knot.GordonLitherland

/-- **The nearest-point retraction of the proofs is the official nearest-point projection**, for
every subset of Euclidean 3-space and every positive `δ`. -/
theorem isNearestRetraction_iff {F : Set E3} {δ : ℝ} {p : E3 → E3} (hδ : 0 < δ) :
    IsNearestRetraction F δ p ↔ IsNearestPointProjection F δ p := by
  refine ⟨fun h x hx => ⟨h.mem x hx, fun a ha hne => ?_⟩, fun h => ⟨hδ, continuousOn h hδ,
    fun x hx => (h x hx).1, fun x hx => dist_eq h hx,
    fun x hx w hw => inner_nonpos_of_dist_eq_infDist (dist_eq h hx) hw, fun x q hq hd hn => ?_⟩⟩
  · have h1 := infDist_le_dist_of_mem (x := x) ha
    rw [← h.dist_eq x hx] at h1
    refine h1.lt_of_ne fun he => hne ?_
    have h2 : dist x a = infDist x F := he.symm.trans (h.dist_eq x hx)
    exact (h.eq_of_inner_nonpos x a ha (he ▸ h.dist_lt hx)
      fun w hw => inner_nonpos_of_dist_eq_infDist h2 hw).symm
  · have h1 := eq_of_inner_nonpos h hq (by rwa [← dist_eq_norm]) hn
    rwa [add_sub_cancel] at h1

end Published3.Links
