/-
Properties of nearest-point projections: continuity, and the foot of a short normal.
-/
import Canon.Published3.Analysis.NearestPoint
import Canon.Lemmas.Brouwer.FixedPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Nearest-point projections

Let `ρ` be the nearest-point projection of the open `δ`-neighbourhood of a subset `A` of a
Euclidean space.

## Main results

* `Published3.IsNearestPointProjection.continuousOn`: the projection is continuous.
* `Published3.IsNearestPointProjection.apply_add_smul`: a normal segment that starts at a point `a`
  of `A`, and has a point whose nearest point is `a`, has `a` as nearest point up to the length
  `δ`.
* `Published3.IsNearestPointProjection.apply_add_of_normal`: every normal vector of `A` at `a` of
  length less than `δ` ends at a point with nearest point `a` (Federer, Curvature measures, Theorem
  4.8).
-/

open Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace Published3.IsNearestPointProjection

section Metric

variable {X : Type*} [MetricSpace X] {A : Set X} {δ : ℝ} {ρ : X → X} {x a : X}

/-- The projected point is at most as far as any other point of the set. -/
theorem dist_le (h : IsNearestPointProjection A δ ρ) (hx : x ∈ thickening δ A) (ha : a ∈ A) :
    dist x (ρ x) ≤ dist x a := by
  by_cases e : a = ρ x
  · rw [e]
  · exact ((h x hx).2 a ha e).le

/-- A point of the set that is at most as far as the projected point is the projected point. -/
theorem eq_of_dist_le (h : IsNearestPointProjection A δ ρ) (hx : x ∈ thickening δ A) (ha : a ∈ A)
    (hd : dist x a ≤ dist x (ρ x)) : ρ x = a := by
  by_contra e
  exact ((h x hx).2 a ha (Ne.symm e)).not_ge hd

/-- The distance from the projected point is the distance from the set. -/
theorem dist_eq_infDist (h : IsNearestPointProjection A δ ρ) (hx : x ∈ thickening δ A) :
    dist x (ρ x) = infDist x A :=
  ((le_infDist ⟨_, (h x hx).1⟩).2 fun _ ha => h.dist_le hx ha).antisymm
    (infDist_le_dist_of_mem (h x hx).1)

/-- The points of the set stay where they are. -/
theorem apply_of_mem (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) (ha : a ∈ A) : ρ a = a :=
  h.eq_of_dist_le (self_subset_thickening hδ A ha) ha (by rw [dist_self]; exact dist_nonneg)

/-- A set with a nearest-point projection of a neighbourhood is closed. -/
theorem isClosed (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) : IsClosed A := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hx' : x ∈ thickening δ A := closure_subset_thickening hδ A hx
  have h0 : dist x (ρ x) = 0 := by
    rw [h.dist_eq_infDist hx', ← mem_closure_iff_infDist_zero ⟨_, (h x hx').1⟩]
    exact hx
  rw [dist_eq_zero.1 h0]
  exact (h x hx').1

/-- In a proper space a nearest-point projection is continuous. -/
theorem continuousOn [ProperSpace X] (h : IsNearestPointProjection A δ ρ) (hδ : 0 < δ) :
    ContinuousOn ρ (thickening δ A) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hU : thickening δ A ∈ 𝓝 x := isOpen_thickening.mem_nhds hx
  have hlim : Tendsto (fun y => dist x (ρ y)) (𝓝 x) (𝓝 (infDist x A)) := by
    have h1 : Tendsto (fun y => infDist y A) (𝓝 x) (𝓝 (infDist x A)) :=
      (continuous_infDist_pt A).continuousAt
    have h2 : Tendsto (fun y => dist x y) (𝓝 x) (𝓝 0) := by
      simpa using ((continuous_const (y := x)).dist continuous_id).tendsto x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y => infDist y A - dist x y)
      (h := fun y => infDist y A + dist x y) (by simpa using h1.sub h2) (by simpa using h1.add h2)
      ?_ ?_
    · filter_upwards [hU] with y hy
      have := dist_triangle_left y (ρ y) x
      rw [h.dist_eq_infDist hy] at this
      linarith
    · filter_upwards [hU] with y hy
      have := dist_triangle x y (ρ y)
      rw [h.dist_eq_infDist hy] at this
      linarith
  have hK : IsCompact (closedBall x (infDist x A + 1) ∩ A) :=
    (isCompact_closedBall _ _).inter_right (h.isClosed hδ)
  refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ fun a ha hcl => ?_
  · filter_upwards [hU, hlim.eventually_lt_const (lt_add_one _)] with y hy hy1
    exact ⟨by rw [mem_closedBall']; exact hy1.le, (h y hy).1⟩
  · have h1 : MapClusterPt (dist x a) (𝓝 x) (fun y => dist x (ρ y)) :=
      hcl.continuousAt_comp (f := fun b => dist x b) (by fun_prop)
    have h2 : dist x a = infDist x A := eq_of_nhds_neBot (ClusterPt.mono h1 hlim)
    exact (h.eq_of_dist_le hx ha.2 (by rw [h2, h.dist_eq_infDist hx])).symm

end Metric

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set E} {δ : ℝ} {ρ : E → E}
  {a u x y : E}

/-- On the segment from a point to its nearest point the nearest point does not change. -/
theorem apply_of_mem_segment (h : IsNearestPointProjection A δ ρ) (hy : y ∈ thickening δ A)
    (hx : x ∈ segment ℝ (ρ y) y) : ρ x = ρ y := by
  have hd := dist_add_dist_of_mem_segment hx
  have hx' : x ∈ thickening δ A := mem_thickening_iff.2 ⟨ρ y, (h y hy).1, by
    have h1 : infDist y A < δ := (mem_thickening_iff_infDist_lt ⟨_, (h y hy).1⟩).1 hy
    rw [← h.dist_eq_infDist hy, dist_comm, ← hd, dist_comm x y] at h1
    rw [dist_comm]
    linarith [dist_nonneg (x := y) (y := x)]⟩
  refine h.eq_of_dist_le hx' (h y hy).1 ?_
  have h1 := h.dist_le hy (h x hx').1
  have h2 := dist_triangle y x (ρ x)
  rw [dist_comm y (ρ y)] at h1
  rw [dist_comm x (ρ y)]
  rw [dist_comm x y] at hd
  linarith

omit [InnerProductSpace ℝ E] in
/-- A vector shorter than `δ` that starts in the set ends in its `δ`-neighbourhood. -/
theorem _root_.Published3.add_mem_thickening (ha : a ∈ A) {v : E} (hv : ‖v‖ < δ) :
    a + v ∈ thickening δ A :=
  mem_thickening_iff.2 ⟨a, ha, by rwa [dist_self_add_left]⟩

variable [FiniteDimensional ℝ E]

/-- If one point of the ray from the point `a` of the set in the direction `u` has `a` as its
nearest point, then all points of the ray at a distance less than `δ` from `a` have. -/
theorem apply_add_smul (h : IsNearestPointProjection A δ ρ) (ha : a ∈ A) (hu : ‖u‖ = 1) {t : ℝ}
    (ht : 0 < t) (htδ : t < δ) (hat : ρ (a + t • u) = a) {s : ℝ} (hs : 0 ≤ s) (hsδ : s < δ) :
    ρ (a + s • u) = a := by
  have hδ : 0 < δ := ht.trans htδ
  by_contra hne
  set T : Set ℝ := {r | (0 ≤ r ∧ r < δ) ∧ ρ (a + r • u) = a} with hT
  have hmem : ∀ r : ℝ, 0 ≤ r → r < δ → a + r • u ∈ thickening δ A := fun r h0 h1 =>
    add_mem_thickening ha (by rwa [norm_smul, hu, mul_one, Real.norm_of_nonneg h0])
  have hTs : ∀ r ∈ T, r ≤ s := fun r hr => by
    by_contra hsr
    refine hne ((h.apply_of_mem_segment (hmem r hr.1.1 hr.1.2) ?_).trans hr.2)
    rw [hr.2]
    have hr0 : 0 < r := hs.trans_lt (not_le.1 hsr)
    refine ⟨1 - s / r, s / r, sub_nonneg.2 (div_le_one_of_le₀ (not_le.1 hsr).le hr0.le),
      div_nonneg hs hr0.le, by ring, ?_⟩
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hr0.ne', ← add_assoc, ← add_smul, sub_add_cancel,
      one_smul]
  have htT : t ∈ T := ⟨⟨ht.le, htδ⟩, hat⟩
  have hb : BddAbove T := ⟨s, hTs⟩
  set τ := sSup T with hτdef
  have hτ0 : 0 < τ := ht.trans_le (le_csSup hb htT)
  have hτδ : τ < δ := (csSup_le ⟨t, htT⟩ hTs).trans_lt hsδ
  -- the last point of the ray with nearest point `a`
  have hτ : ρ (a + τ • u) = a := by
    by_contra e
    have hc : ContinuousAt (fun r : ℝ => ρ (a + r • u)) τ :=
      ContinuousAt.comp (g := ρ) ((h.continuousOn hδ).continuousAt
        (isOpen_thickening.mem_nhds (hmem τ hτ0.le hτδ))) (by fun_prop)
    obtain ⟨r, hr, hrT⟩ := ((mem_closure_iff_frequently.1
      (csSup_mem_closure ⟨t, htT⟩ hb)).and_eventually (hc.eventually_ne e)).exists
    exact hrT hr.2
  -- a point a little farther out that has the last point on its way to the set
  set c := a + τ • u with hcdef
  have hcA : c ∉ A := fun hc => by
    have h1 : c = a := (h.apply_of_mem hδ hc).symm.trans hτ
    have h2 : τ • u = 0 := by simpa [hcdef] using h1
    rw [smul_eq_zero, or_iff_right hτ0.ne'] at h2
    rw [h2, norm_zero] at hu
    exact zero_ne_one hu
  set ε := (δ - τ) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hmem' : ∀ z ∈ closedBall (0 : E) 1, c + ε • z ∈ thickening δ A := fun z hz => by
    rw [hcdef, add_assoc]
    refine add_mem_thickening ha ((norm_add_le _ _).trans_lt ?_)
    rw [norm_smul, norm_smul, hu, Real.norm_of_nonneg hτ0.le, Real.norm_of_nonneg hε0.le]
    have := mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.1 hz)
    linarith
  have hne' : ∀ z ∈ closedBall (0 : E) 1, ‖c - ρ (c + ε • z)‖ ≠ 0 := fun z hz h0 =>
    hcA (sub_eq_zero.1 (norm_eq_zero.1 h0) ▸ (h _ (hmem' z hz)).1)
  have hρ : ContinuousOn (fun z => c - ρ (c + ε • z)) (closedBall (0 : E) 1) :=
    continuousOn_const.sub ((h.continuousOn hδ).comp (by fun_prop) hmem')
  obtain ⟨z, hz, hfz⟩ := Brouwer.exists_fixedPoint_closedBall
    (f := fun z => ‖c - ρ (c + ε • z)‖⁻¹ • (c - ρ (c + ε • z))) ((hρ.norm.inv₀ hne').smul hρ)
    fun z hz => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne' z hz)]
  set b := ρ (c + ε • z) with hb'
  have hr0 : 0 < ‖c - b‖ := (norm_nonneg _).lt_of_ne (hne' z hz).symm
  have hcb : c - b = ‖c - b‖ • z := by
    rw [← hfz, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  have hba : b = a := by
    refine (h.apply_of_mem_segment (hmem' z hz) ?_).symm.trans hτ
    rw [← hb']
    have hs0 : 0 < ‖c - b‖ + ε := by linarith
    refine ⟨ε / (‖c - b‖ + ε), ‖c - b‖ / (‖c - b‖ + ε), by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, add_comm ε, div_self hs0.ne']
    · have key : ∀ r : ℝ, r + ε ≠ 0 →
          (ε / (r + ε)) • b + (r / (r + ε)) • (b + r • z + ε • z) = b + r • z := fun r hr => by
        rw [add_assoc b, ← add_smul, smul_add, smul_smul, div_mul_cancel₀ _ hr, ← add_assoc,
          ← add_smul, ← add_div, add_comm ε, div_self hr, one_smul]
      have := key ‖c - b‖ hs0.ne'
      rwa [← hcb, add_sub_cancel] at this
  have hz1 : z = u := by
    have h1 : c - b = τ • u := by rw [hba, hcdef, add_sub_cancel_left]
    have h2 : ‖c - b‖ = τ := by rw [h1, norm_smul, hu, mul_one, Real.norm_of_nonneg hτ0.le]
    rw [h2, h1] at hcb
    exact (smul_right_injective E hτ0.ne' hcb).symm
  have : τ + ε ∈ T := ⟨⟨by linarith, by linarith⟩, by
    rw [add_smul, ← add_assoc, ← hcdef, ← hz1, ← hb', hba]⟩
  linarith [le_csSup hb this]

/-- The ball of radius `δ` that touches the set at the nearest point of `x`, on the side of `x`,
has no point of the set inside. -/
theorem inner_le (h : IsNearestPointProjection A δ ρ) (hx : x ∈ thickening δ A) (ha : a ∈ A) :
    2 * δ * ⟪a - ρ x, x - ρ x⟫ ≤ ‖x - ρ x‖ * ‖a - ρ x‖ ^ 2 := by
  set b := ρ x with hb
  have hbA : b ∈ A := (h x hx).1
  rcases eq_or_ne (x - b) 0 with h0 | h0
  · simp [h0]
  have hd : 0 < ‖x - b‖ := norm_pos_iff.2 h0
  have hdδ : ‖x - b‖ < δ := by
    rw [← dist_eq_norm, hb, h.dist_eq_infDist hx]
    exact (mem_thickening_iff_infDist_lt ⟨b, hbA⟩).1 hx
  set n := ‖x - b‖⁻¹ • (x - b) with hn
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
  have hdn : ‖x - b‖ • n = x - b := by rw [hn, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hlim : Tendsto (fun τ : ℝ => 2 * τ * ⟪a - b, x - b⟫) (𝓝[<] δ) (𝓝 (2 * δ * ⟪a - b, x - b⟫)) :=
    (Continuous.tendsto (by fun_prop) δ).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (hd.trans hdδ)] with τ hτ
  have h1 : ρ (b + τ • n) = b :=
    h.apply_add_smul hbA hn1 hd hdδ (by rw [hdn, add_sub_cancel]) hτ.1.le hτ.2
  have h2 := h.dist_le (add_mem_thickening hbA (v := τ • n)
    (by rw [norm_smul, hn1, mul_one, Real.norm_of_nonneg hτ.1.le]; exact hτ.2)) ha
  rw [h1, dist_self_add_left, norm_smul, hn1, mul_one, Real.norm_of_nonneg hτ.1.le, dist_eq_norm,
    show b + τ • n - a = τ • n - (a - b) by abel] at h2
  have h3 := pow_le_pow_left₀ hτ.1.le h2 2
  rw [norm_sub_sq_real, norm_smul, hn1, mul_one, Real.norm_of_nonneg hτ.1.le, inner_smul_left,
    real_inner_comm] at h3
  simp only [conj_trivial] at h3
  have h4 : 2 * τ * ⟪a - b, n⟫ ≤ ‖a - b‖ ^ 2 := by linarith
  calc 2 * τ * ⟪a - b, x - b⟫ = ‖x - b‖ * (2 * τ * ⟪a - b, n⟫) := by
        rw [← hdn, inner_smul_right, hdn]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hd.le

/-- **Federer's theorem on short normals.**  Let `v` be a vector normal to the set `A` at its point
`a`: it makes no acute angle with the tangent vectors of `A` at `a`.  If `v` is shorter than `δ`,
then `a` is the nearest point of `a + v`. -/
theorem apply_add_of_normal (h : IsNearestPointProjection A δ ρ) (ha : a ∈ A) {v : E}
    (hv : ∀ w ∈ posTangentConeAt A a, ⟪v, w⟫ ≤ 0) (hvδ : ‖v‖ < δ) : ρ (a + v) = a := by
  have hδ : 0 < δ := (norm_nonneg v).trans_lt hvδ
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [add_zero, h.apply_of_mem hδ ha]
  have hs0 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set u := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs0.ne']
  have hsu : ‖v‖ • u = v := by rw [hu, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  -- the nearest points of the points `a + t • u`, seen from `a`
  set b : ℝ → E := fun t => ρ (a + t • u) with hb
  set q : ℝ → E := fun t => t⁻¹ • (b t - a) with hq
  have hmem : ∀ t ∈ Ioo 0 δ, a + t • u ∈ thickening δ A := fun t ht =>
    add_mem_thickening ha (by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.1.le]; exact ht.2)
  have hI : Ioo 0 δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  have hbt : Tendsto b (𝓝[>] 0) (𝓝 a) := by
    have hc : ContinuousAt (fun t : ℝ => ρ (a + t • u)) 0 :=
      ContinuousAt.comp (g := ρ) ((h.continuousOn hδ).continuousAt (isOpen_thickening.mem_nhds (by
        rw [zero_smul, add_zero]; exact self_subset_thickening hδ A ha))) (by fun_prop)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_smul, add_zero, h.apply_of_mem hδ ha] at this
  have hqb : ∀ t ∈ Ioo 0 δ, b t - a = t • q t := fun t ht => by
    rw [hq, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
  have hqx : ∀ t ∈ Ioo 0 δ, a + t • u - b t = t • (u - q t) := fun t ht => by
    rw [smul_sub, ← hqb t ht]
    abel
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    refine (isCompact_closedBall (0 : E) 2).tendsto_nhds_of_unique_mapClusterPt ?_ fun w _ hw => ?_
    · filter_upwards [hI] with t ht
      have h1 : dist (a + t • u) (b t) ≤ dist (a + t • u) a := h.dist_le (hmem t ht) ha
      have h2 : dist (a + t • u) a = t := by
        rw [dist_self_add_left, norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.1.le]
      have h3 := dist_triangle_left (b t) a (a + t • u)
      rw [dist_eq_norm, hqb t ht, norm_smul, Real.norm_of_nonneg ht.1.le] at h3
      rw [mem_closedBall_zero_iff]
      refine le_of_mul_le_mul_left ?_ ht.1
      linarith
    · obtain ⟨U, hU, hUw⟩ := mapClusterPt_iff_ultrafilter.1 hw
      have hUI : Ioo 0 δ ∈ (U : Filter ℝ) := hU hI
      -- the limit is a tangent vector
      have hwt : w ∈ posTangentConeAt A a := by
        refine mem_tangentConeAt_of_seq (U : Filter ℝ) (fun t => Real.toNNReal t⁻¹)
          (fun t => b t - a) ?_ ?_ ?_
        · simpa using (hbt.mono_left hU).sub_const a
        · filter_upwards [hUI] with t ht
          rw [add_sub_cancel]
          exact (h _ (hmem t ht)).1
        · refine hUw.congr' ?_
          filter_upwards [hUI] with t ht
          rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.1.le)]
      have h1 : 2 * δ * ⟪-w, u - w⟫ ≤ 0 * (‖u - w‖ * ‖w‖ ^ 2) := by
        have ht0 : Tendsto (fun t : ℝ => t) (U : Filter ℝ) (𝓝 0) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mono_left hU
        refine le_of_tendsto_of_tendsto
          (((hUw.neg).inner (hUw.const_sub u)).const_mul (2 * δ))
          (ht0.mul ((hUw.const_sub u).norm.mul (hUw.norm.pow 2))) ?_
        filter_upwards [hUI] with t ht
        have h2 := h.inner_le (hmem t ht) ha
        rw [show ρ (a + t • u) = b t from rfl, hqx t ht, ← neg_sub (b t) a, hqb t ht, ← smul_neg,
          inner_smul_left, inner_smul_right, norm_smul, norm_smul, norm_neg,
          Real.norm_of_nonneg ht.1.le] at h2
        simp only [conj_trivial] at h2
        refine le_of_mul_le_mul_left ?_ (mul_pos ht.1 ht.1)
        linarith
      have h3 := hv w hwt
      rw [← hsu, inner_smul_left] at h3
      simp only [conj_trivial] at h3
      have h4 : ⟪u, w⟫ ≤ 0 := nonpos_of_mul_nonpos_right h3 hs0
      rw [zero_mul, inner_sub_right, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq,
        real_inner_comm] at h1
      have h5 : ‖w‖ ^ 2 ≤ 0 := by
        have : -⟪u, w⟫ - -‖w‖ ^ 2 ≤ 0 := by
          refine nonpos_of_mul_nonpos_right h1 (by linarith)
        linarith
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h5.antisymm (sq_nonneg _)))
  -- the points at the distance `‖v‖` beyond the nearest points converge to `a + v`
  have hp : Tendsto (fun t => u - q t) (𝓝[>] 0) (𝓝 u) := by simpa using hq0.const_sub u
  have hn : Tendsto (fun t => ‖u - q t‖⁻¹ • (u - q t)) (𝓝[>] 0) (𝓝 u) := by
    simpa [hu1] using (hp.norm.inv₀ (by rw [hu1]; exact one_ne_zero)).smul hp
  have hy : Tendsto (fun t => b t + ‖v‖ • ‖u - q t‖⁻¹ • (u - q t)) (𝓝[>] 0) (𝓝 (a + v)) := by
    simpa only [hsu] using hbt.add (hn.const_smul ‖v‖)
  have hc : ContinuousAt ρ (a + v) := (h.continuousOn hδ).continuousAt
    (isOpen_thickening.mem_nhds (add_mem_thickening ha hvδ))
  refine tendsto_nhds_unique (hc.tendsto.comp hy) (hbt.congr' ?_)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  filter_upwards [hI, hp.eventually_ne hu0] with t ht hpt
  have hp0 : 0 < ‖u - q t‖ := norm_pos_iff.2 hpt
  have hbA : b t ∈ A := (h _ (hmem t ht)).1
  refine (h.apply_add_smul hbA (t := t * ‖u - q t‖) ?_ (mul_pos ht.1 hp0) ?_ ?_ hs0.le hvδ).symm
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
  · have h1 : dist (a + t • u) (b t) ≤ dist (a + t • u) a := h.dist_le (hmem t ht) ha
    rw [dist_self_add_left, norm_smul, hu1, mul_one, dist_eq_norm, hqx t ht, norm_smul,
      Real.norm_of_nonneg ht.1.le] at h1
    exact h1.trans_lt ht.2
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one, ← hqx t ht, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- The vector from a nearest point of the set to the point is normal to the set. -/
theorem _root_.Published3.inner_sub_nonpos_of_forall_dist_le {x : E}
    (ha : ∀ c ∈ A, dist x a ≤ dist x c) {w : E} (hw : w ∈ posTangentConeAt A a) :
    ⟪x - a, w⟫ ≤ 0 := by
  have hmin : IsLocalMinOn (fun y => ‖y - x‖ ^ 2) A a := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun c hc => ?_
    have := ha c hc
    rw [dist_eq_norm', dist_eq_norm'] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hd : HasFDerivWithinAt (fun y : E => ‖y - x‖ ^ 2) (2 • innerSL ℝ (a - x)) A a := by
    simpa using ((hasFDerivAt_id a).sub_const x).norm_sq.hasFDerivWithinAt
  have h1 := hmin.hasFDerivWithinAt_nonneg hd hw
  rw [← neg_sub a x, inner_neg_left]
  simp only [smul_apply, innerSL_apply_apply] at h1
  rw [two_smul] at h1
  linarith

/-- A map is the nearest-point projection of the `δ`-neighbourhood of a closed set exactly when it
sends the end of every normal vector shorter than `δ` to the foot of the vector. -/
theorem _root_.Published3.isNearestPointProjection_iff_foot (hA : IsClosed A) :
    IsNearestPointProjection A δ ρ ↔
      ∀ a ∈ A, ∀ v : E, (∀ w ∈ posTangentConeAt A a, ⟪v, w⟫ ≤ 0) → ‖v‖ < δ → ρ (a + v) = a := by
  refine ⟨fun h a ha v hv hvδ => h.apply_add_of_normal ha hv hvδ, fun h x hx => ?_⟩
  obtain ⟨c, hc, hcx⟩ := mem_thickening_iff.1 hx
  have key : ∀ a ∈ A, (∀ c ∈ A, dist x a ≤ dist x c) → ρ x = a := fun a ha hmin => by
    have := h a ha (x - a) (fun w hw => inner_sub_nonpos_of_forall_dist_le hmin hw)
      (by rw [← dist_eq_norm]; exact (hmin c hc).trans_lt hcx)
    rwa [add_sub_cancel] at this
  obtain ⟨a, ha, hax⟩ := hA.exists_infDist_eq_dist ⟨c, hc⟩ x
  have hmin : ∀ c ∈ A, dist x a ≤ dist x c := fun c hc => hax ▸ infDist_le_dist_of_mem hc
  have hρ := key a ha hmin
  refine ⟨hρ ▸ ha, fun c hc hne => ?_⟩
  rw [hρ]
  refine (hmin c hc).lt_of_ne fun he => hne ?_
  exact (key c hc fun d hd => he ▸ hmin d hd).symm

end Euclidean

end Published3.IsNearestPointProjection
