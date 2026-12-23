/-
Scalings in spaces that are flat along radii, and the reduction of the CAT(0) inequality.
-/
import Canon.Lemmas.Geometry.CATZero.Radial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scaled segments and the CAT(0) inequality at the origin

In a geodesic space with a radial structure the law of cosines at the origin is compatible with
scalings. So where a geodesic to the corner of a triangle passes the origin the CAT(0)
inequality holds, and it needs proof only at the other points.

## Main results

* `Metric.RadialStructure.sq_dist_scale`: distances of scaled points.
* `Metric.RadialStructure.inner_div_add_nonpos`: two radii forming a geodesic.
* `Metric.RadialStructure.isCATZeroSet_univ`: the reduction.
-/

open Set Filter Topology

namespace Metric

namespace RadialStructure

variable {X : Type*} [PseudoMetricSpace X] (R : RadialStructure X)

/-- A geodesic scaled to other ends is no longer than the segment in the plane. -/
theorem sq_dist_scale_le {γ : ℝ → X} {L : ℝ} (hL : 0 ≤ L)
    (hγ : IsLocalGeodesicOn γ L (Icc 0 1)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    dist (R.scale α (γ 0)) (R.scale β (γ 1)) ^ 2 ≤
      α ^ 2 * dist R.origin (γ 0) ^ 2 + β ^ 2 * dist R.origin (γ 1) ^ 2 -
        α * β * (dist R.origin (γ 0) ^ 2 + dist R.origin (γ 1) ^ 2 - L ^ 2) := by
  set a := dist R.origin (γ 0)
  set b := dist R.origin (γ 1)
  set K := α ^ 2 * a ^ 2 + β ^ 2 * b ^ 2 - α * β * (a ^ 2 + b ^ 2 - L ^ 2)
  set D : ℝ → ℝ := fun t => (1 - t) * β + t * α
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, 0 < D t := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · simpa [D] using hα
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hβ) (mul_nonneg ht.1 hα.le)
  set Q : ℝ → X := fun t => R.scale (α * β / D t) (γ t)
  set τ : ℝ → ℝ := fun t => t * α / D t
  have hτc : ContinuousOn τ (Icc 0 1) :=
    (by fun_prop : ContinuousOn (fun t : ℝ => t * α) (Icc 0 1)).div (by fun_prop) fun t ht =>
      (hD t ht).ne'
  have hlocal : ∀ t ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - t| < η →
      dist (Q u) (Q t) ≤ √K * |τ u - τ t| ∧ 0 ≤ (τ u - τ t) ^ 2 * K := fun t ht => by
    obtain ⟨δ, hδ, hloc⟩ := hγ t ht
    obtain ⟨ρ, hρ, hflat⟩ := R.flat (γ t)
    refine ⟨min δ (ρ / (L + 1)), lt_min hδ (div_pos hρ (by linarith)), fun u hu hut => ?_⟩
    have hut' : dist (γ u) (γ t) = L * |u - t| :=
      hloc u ⟨hu, mem_ball.2 (hut.trans_le (min_le_left _ _))⟩ t ⟨ht, mem_ball_self hδ⟩
    have hlt : L * |u - t| < ρ := by
      have := hut.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith [abs_nonneg (u - t)]
    have hDu := hD u hu
    have hDt := hD t ht
    have e := hflat (γ u) (hut' ▸ hlt) (div_nonneg (mul_pos hα hβ).le hDu.le)
      (div_nonneg (mul_pos hα hβ).le hDt.le)
    rw [hut', mul_pow, sq_abs, R.sq_norm_localGeodesic hL hγ hu,
      R.sq_norm_localGeodesic hL hγ ht] at e
    have e' : dist (Q u) (Q t) ^ 2 = (τ u - τ t) ^ 2 * K := by
      refine e.trans ?_
      simp only [τ, K]
      field_simp
      simp only [D]
      ring
    refine ⟨?_, e' ▸ sq_nonneg _⟩
    rw [← Real.sqrt_sq (dist_nonneg (x := Q u) (y := Q t)), e',
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]
  have hQc : ContinuousOn Q (Icc 0 1) := fun t ht => by
    obtain ⟨η, hη, hle⟩ := hlocal t ht
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨η', hη', hτ'⟩ := Metric.continuousWithinAt_iff.1 (hτc t ht) (ε / (√K + 1))
      (div_pos hε (by positivity))
    refine ⟨min η η', lt_min hη hη', fun {u} hu hut => ?_⟩
    rw [Real.dist_eq] at hut
    have h₁ := (hle u hu (hut.trans_le (min_le_left _ _))).1
    have h₂ := hτ' hu (by rw [Real.dist_eq]; exact hut.trans_le (min_le_right _ _))
    rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at h₂
    nlinarith [Real.sqrt_nonneg K, abs_nonneg (τ u - τ t)]
  set S := {t | t ∈ Icc (0 : ℝ) 1 ∧ dist (Q 0) (Q t) ≤ √K * τ t}
  have hS : IsClosed S := by
    have := ((continuous_dist.comp_continuousOn
      ((continuousOn_const (c := Q 0)).prodMk hQc)).sub
      ((continuousOn_const (c := √K)).mul hτc)).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := (0 : ℝ)))
    refine Eq.subst (motive := IsClosed) ?_ this
    ext t
    simp [S]
  have hτmono : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ u → τ t ≤ τ u :=
    fun u hu t ht htu => by
      simp only [τ]
      rw [div_le_div_iff₀ (hD t ht) (hD u hu)]
      simp only [D]
      nlinarith [mul_pos hα hβ]
  have hsub : Icc (0 : ℝ) 1 ⊆ S := by
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      ⟨⟨le_rfl, zero_le_one⟩, by simp [τ]⟩ ?_
    intro t ⟨⟨_, hts⟩, ht⟩
    obtain ⟨η, hη, hle⟩ := hlocal t ⟨ht.1, ht.2.le⟩
    filter_upwards [Ioo_mem_nhdsGT (show t < min (t + η) 1 from lt_min (by linarith) ht.2)]
      with u hu
    have hu' := lt_min_iff.1 hu.2
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1.le, hu'.2.le⟩
    refine ⟨huI, ?_⟩
    have h := (hle u huI (by rw [abs_lt]; constructor <;> linarith [hu.1, hu'.1])).1
    rw [abs_of_nonneg (sub_nonneg.2 (hτmono u huI t ⟨ht.1, ht.2.le⟩ hu.1.le))] at h
    linarith [dist_triangle_right (Q 0) (Q u) (Q t), dist_comm (Q u) (Q t), mul_sub √K (τ u) (τ t),
      dist_triangle (Q 0) (Q t) (Q u)]
  have hend := (hsub ⟨zero_le_one, le_rfl⟩).2
  have h0 : Q 0 = R.scale α (γ 0) := by simp [Q, D, hβ.ne']
  have h1 : Q 1 = R.scale β (γ 1) := by simp [Q, D, mul_div_cancel_left₀ _ hα.ne']
  have hτ1 : τ 1 = 1 := by simp [τ, D, hα.ne']
  rw [h0, h1, hτ1, mul_one] at hend
  by_cases hK : 0 ≤ K
  · have := pow_le_pow_left₀ dist_nonneg hend 2
    rwa [Real.sq_sqrt hK] at this
  · exfalso
    obtain ⟨η, hη, hle⟩ := hlocal 0 ⟨le_rfl, zero_le_one⟩
    have hu : min (η / 2) 1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
    have h := (hle _ hu (by
      rw [sub_zero, abs_of_nonneg hu.1]; linarith [min_le_left (η / 2) 1])).2
    have hτ : 0 < τ (min (η / 2) 1) :=
      div_pos (mul_pos (lt_min (by linarith) one_pos) hα) (hD _ hu)
    rw [show τ 0 = 0 by simp [τ], sub_zero] at h
    exact hK (nonneg_of_mul_nonneg_right h (pow_pos hτ 2))

/-- A curve of constant speed equal to the distance is a local geodesic. -/
theorem isLocalGeodesicOn_of_forall {γ : ℝ → X} {L : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (γ u) (γ w) = L * |u - w|) :
    IsLocalGeodesicOn γ L (Icc 0 1) :=
  fun _ _ => ⟨1, one_pos, fun u hu w hw => h u hu.1 w hw.1⟩

/-- **The distances of scaled points follow the law of cosines.** -/
theorem sq_dist_scale (hG : HasGeodesics X) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x y : X) :
    dist (R.scale α x) (R.scale β y) ^ 2 = α ^ 2 * dist R.origin x ^ 2 +
      β ^ 2 * dist R.origin y ^ 2 - 2 * α * β * R.inner x y := by
  rcases hα.eq_or_lt with rfl | hα'
  · rw [R.scale_zero, R.dist_origin_scale hβ]
    ring
  rcases hβ.eq_or_lt with rfl | hβ'
  · rw [R.scale_zero, dist_comm, R.dist_origin_scale hα]
    ring
  have up : ∀ {c c' : ℝ} (_ : 0 < c) (_ : 0 < c') (u w : X),
      dist (R.scale c u) (R.scale c' w) ^ 2 ≤ c ^ 2 * dist R.origin u ^ 2 +
        c' ^ 2 * dist R.origin w ^ 2 - 2 * c * c' * R.inner u w := fun {c c'} hc hc' u w => by
    obtain ⟨γ, h0, h1, hγ⟩ := hG u w
    have := R.sq_dist_scale_le dist_nonneg (isLocalGeodesicOn_of_forall hγ) hc hc'
    rw [h0, h1] at this
    refine this.trans (le_of_eq ?_)
    rw [inner]
    ring
  refine le_antisymm (up hα' hβ' x y) ?_
  have h := up (inv_pos.2 hα') (inv_pos.2 hβ') (R.scale α x) (R.scale β y)
  rw [R.scale_mul (inv_pos.2 hα').le hα, R.scale_mul (inv_pos.2 hβ').le hβ,
    inv_mul_cancel₀ hα'.ne', inv_mul_cancel₀ hβ'.ne', R.scale_one, R.scale_one, inner,
    R.dist_origin_scale hα, R.dist_origin_scale hβ, R.sq_dist_eq x y] at h
  have e : α⁻¹ ^ 2 * (α * dist R.origin x) ^ 2 + β⁻¹ ^ 2 * (β * dist R.origin y) ^ 2 -
      2 * α⁻¹ * β⁻¹ * (((α * dist R.origin x) ^ 2 + (β * dist R.origin y) ^ 2 -
        dist (R.scale α x) (R.scale β y) ^ 2) / 2) =
      dist R.origin x ^ 2 + dist R.origin y ^ 2 - (α * β)⁻¹ * (α ^ 2 * dist R.origin x ^ 2 +
        β ^ 2 * dist R.origin y ^ 2 - dist (R.scale α x) (R.scale β y) ^ 2) := by
    field_simp
  rw [e] at h
  have h' := mul_le_mul_of_nonneg_left h (mul_pos hα' hβ').le
  rw [mul_sub (α * β) (_ + _) ((α * β)⁻¹ * _), mul_inv_cancel_left₀ (mul_pos hα' hβ').ne'] at h'
  linarith

/-- The products are homogeneous for scalings. -/
theorem inner_scale (hG : HasGeodesics X) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (x y : X) :
    R.inner (R.scale α x) (R.scale β y) = α * β * R.inner x y := by
  conv_lhs => rw [inner, R.sq_dist_scale hG hα hβ, R.dist_origin_scale hα, R.dist_origin_scale hβ]
  ring

/-- If two radii form a geodesic, the products of a point with the unit vectors along them have
non-positive sum. -/
theorem inner_div_add_nonpos (hG : HasGeodesics X) {x y : X} (hx : 0 < dist R.origin x)
    (hy : 0 < dist R.origin y) (h : dist x y = dist R.origin x + dist R.origin y) (p : X) :
    R.inner x p / dist R.origin x + R.inner p y / dist R.origin y ≤ 0 := by
  refine add_nonpos_of_forall_le_add (m₁ := dist R.origin p ^ 2) (m₂ := dist R.origin p ^ 2)
    hx hy one_pos (fun s => dist x (R.scale s p)) (fun s => dist (R.scale s p) y) ?_ ?_ ?_
  · intro s hs _
    have := R.sq_dist_scale hG zero_le_one hs.le x p
    rw [R.scale_one] at this
    rw [this]
    ring
  · intro s hs _
    have := R.sq_dist_scale hG hs.le zero_le_one p y
    rw [R.scale_one] at this
    rw [this]
    ring
  · intro s _ _
    exact h ▸ dist_triangle _ _ _

/-- **A geodesic space with a radial structure is CAT(0) if the inequality holds locally at the
points whose geodesics to the corner avoid the origin.** -/
theorem isCATZeroSet_univ (hG : HasGeodesics X)
    (hA : ∀ (x : X) (γ : ℝ → X) (L : ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (γ u) (γ w) = L * |u - w|) →
      ∀ t ∈ Ioo (0 : ℝ) 1, dist x (γ t) < dist R.origin x + dist R.origin (γ t) →
        ∀ᶠ h in 𝓝[>] (0 : ℝ),
          2 * dist x (γ t) ^ 2 + 2 * (L * h) ^ 2 ≤
            dist x (γ (t - h)) ^ 2 + dist x (γ (t + h)) ^ 2) :
    IsCATZeroSet (univ : Set X) := by
  refine ⟨fun y _ z _ => ?_, fun x _ y _ z _ m _ hm => ?_⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := hG y z
    refine ⟨γ (1 / 2), trivial, ?_, ?_⟩
    · have := hγ 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [h0] at this
      rw [this, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    · have := hγ (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
      rw [h1] at this
      rw [this, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
  obtain ⟨α, hα0, hα1, hα⟩ := hG y m
  obtain ⟨β, hβ0, hβ1, hβ⟩ := hG m z
  set L := dist y z
  set γ : ℝ → X := fun t => if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1)
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, u ≤ w →
      dist (γ u) (γ w) ≤ L * (w - u) := by
    intro u hu w hw huw
    simp only [γ]
    split_ifs with hu' hw' hw'
    · rw [hα _ ⟨by linarith [hu.1], by linarith⟩ _ ⟨by linarith [hw.1], by linarith⟩, hm.1,
        show 2 * u - 2 * w = -(2 * (w - u)) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    · refine (dist_triangle _ m _).trans ?_
      have e₁ := hα (2 * u) ⟨by linarith [hu.1], by linarith⟩ 1 ⟨zero_le_one, le_rfl⟩
      have e₂ := hβ 0 ⟨le_rfl, zero_le_one⟩ (2 * w - 1) ⟨by linarith, by linarith [hw.2]⟩
      rw [hα1] at e₁
      rw [hβ0] at e₂
      rw [e₁, e₂, hm.1, hm.2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · linarith
    · rw [hβ _ ⟨by linarith, by linarith [hu.2]⟩ _ ⟨by linarith, by linarith [hw.2]⟩, hm.2,
        show 2 * u - 1 - (2 * w - 1) = -(2 * (w - u)) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith
  have h0 : γ 0 = y := by simp [γ, hα0]
  have h1 : γ 1 = z := by
    simp only [γ]
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, hβ1]
  have hγ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (γ u) (γ w) = L * |u - w| := by
    intro u hu w hw
    wlog huw : u ≤ w generalizing u w
    · rw [dist_comm, abs_sub_comm]
      exact this w hw u hu (le_of_not_ge huw)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huw)]
    refine le_antisymm (hle u hu w hw huw) ?_
    have e₁ := hle 0 ⟨le_rfl, zero_le_one⟩ u hu hu.1
    have e₂ := hle w hw 1 ⟨zero_le_one, le_rfl⟩ hw.2
    rw [h0] at e₁
    rw [h1] at e₂
    have := dist_triangle4 y (γ u) (γ w) z
    linarith
  have hlip : ContinuousOn γ (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, dist_nonneg⟩) fun u hu w hw => by
      rw [hγ u hu w hw, Real.dist_eq]; rfl).continuousOn
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      2 * dist x (γ t) ^ 2 + 2 * (L * h) ^ 2 ≤
        dist x (γ (t - h)) ^ 2 + dist x (γ (t + h)) ^ 2 := by
    intro t ht
    by_cases hlt : dist x (γ t) < dist R.origin x + dist R.origin (γ t)
    · exact hA x γ L hγ t ht hlt
    have heq : dist x (γ t) = dist R.origin x + dist R.origin (γ t) :=
      le_antisymm (dist_triangle_left _ _ _) (not_lt.1 hlt)
    filter_upwards [R.eventually_sq_norm_add dist_nonneg (isLocalGeodesicOn_of_forall hγ)
      (Icc_mem_nhds ht.1 ht.2), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min ht.1 (sub_pos.2 ht.2)))]
      with h hn (hh : 0 < h) (hh' : h < min t (1 - t))
    obtain ⟨hh₁, hh₂⟩ := lt_min_iff.1 hh'
    have hI₁ : t - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hI₂ : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have d₁ := hγ _ hI₁ t htI
    have d₂ := hγ t htI _ hI₂
    have d₃ := hγ _ hI₁ _ hI₂
    rw [show t - h - t = -h by ring, abs_neg, abs_of_pos hh] at d₁
    rw [show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh] at d₂
    rw [show t - h - (t + h) = -(2 * h) by ring, abs_neg, abs_of_pos (by linarith)] at d₃
    have i₁ := R.sq_dist_eq x (γ (t - h))
    have i₂ := R.sq_dist_eq x (γ (t + h))
    rcases (dist_nonneg (x := R.origin) (y := x)).eq_or_lt with hx0 | hx0
    · have a₀ : ∀ p, dist x p = dist R.origin p := fun p => le_antisymm
        ((dist_triangle_left x p R.origin).trans (by rw [← hx0, zero_add]))
        ((dist_triangle R.origin x p).trans (by rw [← hx0, zero_add]))
      rw [a₀, a₀, a₀]
      linarith
    rcases (dist_nonneg (x := R.origin) (y := γ t)).eq_or_lt with hy0 | hy0
    · rw [← hy0, add_zero] at heq
      rw [heq]
      have n₁ : dist R.origin (γ (t - h)) = L * h := le_antisymm
        ((dist_triangle R.origin (γ t) _).trans (by rw [← hy0, zero_add, dist_comm, d₁]))
        (d₁ ▸ (dist_triangle_left _ (γ t) R.origin).trans (by rw [← hy0, add_zero]))
      have n₂ : dist R.origin (γ (t + h)) = L * h := le_antisymm
        ((dist_triangle R.origin (γ t) _).trans (by rw [← hy0, zero_add, d₂]))
        (d₂ ▸ (dist_triangle_left _ _ R.origin).trans (by rw [← hy0, zero_add]))
      rcases (mul_nonneg (dist_nonneg : 0 ≤ L) hh.le).eq_or_lt with hLh | hLh
      · have b₁ : dist x (γ (t - h)) = dist R.origin x := le_antisymm
          ((dist_triangle_left _ _ R.origin).trans (by rw [n₁, ← hLh, add_zero]))
          (by linarith [dist_triangle x (γ (t - h)) R.origin, dist_comm x R.origin,
            dist_comm (γ (t - h)) R.origin])
        have b₂ : dist x (γ (t + h)) = dist R.origin x := le_antisymm
          ((dist_triangle_left _ _ R.origin).trans (by rw [n₂, ← hLh, add_zero]))
          (by linarith [dist_triangle x (γ (t + h)) R.origin, dist_comm x R.origin,
            dist_comm (γ (t + h)) R.origin])
        rw [b₁, b₂, ← hLh]
        linarith
      have := R.inner_div_add_nonpos hG (n₁ ▸ hLh) (n₂ ▸ hLh)
        (by rw [n₁, n₂, d₃]; ring) x
      rw [n₁, n₂, ← add_div, div_le_iff₀ hLh, zero_mul, R.inner_comm _ x] at this
      rw [i₁, i₂, n₁, n₂]
      linarith
    have k₁ := R.inner_div_add_nonpos hG hx0 hy0 heq (γ (t - h))
    have k₂ := R.inner_div_add_nonpos hG hx0 hy0 heq (γ (t + h))
    set a := dist R.origin x
    set N := dist R.origin (γ t)
    have j₁ : R.inner (γ (t - h)) (γ t) + R.inner (γ (t + h)) (γ t) = 2 * N ^ 2 := by
      rw [inner, inner, d₁, dist_comm (γ (t + h)), d₂]
      linarith
    rw [div_add_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (mul_pos hx0 hy0), zero_mul] at k₁ k₂
    rw [i₁, i₂, heq]
    have h₃ : N * (R.inner x (γ (t - h)) + R.inner x (γ (t + h))) ≤ N * (-(2 * a * N)) := by
      nlinarith
    have h₄ := le_of_mul_le_mul_left h₃ hy0
    nlinarith
  have hchord := le_chord_of_eventually_midpoint_convex
    (f := fun t => dist x (γ t) ^ 2 - L ^ 2 * t ^ 2) (by fun_prop)
    (fun c hc => (key c hc).mono fun e he => by nlinarith) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hhalf : γ (1 / 2) = m := by simp [γ, hα1]
  simp only [h0, h1, hhalf] at hchord
  linarith

end RadialStructure

end Metric
