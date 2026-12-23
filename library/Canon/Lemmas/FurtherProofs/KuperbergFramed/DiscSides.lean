/-
Vector fields on one side of a disc near the base point of its rim.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval

/-!
# Vector fields on one side of a disc

Near a point of its rim a disc is a half plane which meets a surface at a right angle. The first
coordinate of the vectors is the one along the normal of the surface, the others are those along the
rim and away from the disc. On either side of the disc a vector field is given which arrives at the
surface along its normal, and at the disc with a direction which points away from it.

## Main definitions

* `FurtherProofs.KuperbergFramed.openSide r ε`: the side `ε` of the disc.
* `FurtherProofs.KuperbergFramed.closedSide r ε`: the same with the surface and the disc.

## Main results

* `FurtherProofs.KuperbergFramed.exists_signed`: a function with a prescribed sign.
* `FurtherProofs.KuperbergFramed.exists_extension_side`: the limits of the field.
* `FurtherProofs.KuperbergFramed.exists_side_turn`: a vector which is not between the field and
  the direction away from the disc is off the field after this was moved between the two.
-/

open Set Metric Filter
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

/-- **A function with the sign of `f` and given absolute value.** It is enough that the absolute
value vanishes where `f` does, on a dense part of the domain which does not separate it. -/
theorem exists_signed {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hB : B ⊆ closure A)
    (hloc : ∀ x ∈ B, ∀ O ∈ 𝓝 x, ∃ O' ∈ 𝓝 x, O' ⊆ O ∧ IsPreconnected (O' ∩ A)) {f k : X → ℝ}
    (hf : ContinuousOn f B) (hk : ContinuousOn k B) (hk0 : ∀ x ∈ B, 0 ≤ k x)
    (h : ∀ x ∈ A, f x = 0 → k x = 0) :
    ∃ w : X → ℝ, ContinuousOn w B ∧ (∀ x ∈ B, |w x| = k x) ∧ ∀ x ∈ B, 0 ≤ w x * f x := by
  let u : X → ℝ := fun x => SignType.sign (f x) * k x
  have hu : ∀ x ∈ A, |u x| = k x := fun x hx => by
    rcases lt_trichotomy (f x) 0 with h1 | h1 | h1
    · simp [u, sign_neg h1, abs_of_nonneg (hk0 x (hAB hx))]
    · simp [u, h1, h x hx h1]
    · simp [u, sign_pos h1, abs_of_nonneg (hk0 x (hAB hx))]
  have hkA : ∀ x ∈ B, Tendsto k (𝓝[A] x) (𝓝 (k x)) := fun x hx =>
    (hk x hx).mono_left (nhdsWithin_mono _ hAB)
  have hlim : ∀ x ∈ B, ∃ y, Tendsto u (𝓝[A] x) (𝓝 y) := fun x hx => by
    rcases (hk0 x hx).eq_or_lt with h0 | h0
    · refine ⟨0, squeeze_zero_norm' ?_ (h0 ▸ hkA x hx)⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).le
    · obtain ⟨O, hO, hO1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        ((hkA x hx).eventually_const_lt h0)
      obtain ⟨O', hO', hO2, hpre⟩ := hloc x hx O hO
      have hne : ∀ y ∈ O' ∩ A, f y ≠ 0 := fun y hy h1 =>
        (hO1 ⟨hO2 hy.1, hy.2⟩ : 0 < k y).ne' (h y hy.2 h1)
      obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ y ∈ O' ∩ A, u y = c * k y := by
        have hfc : ContinuousOn f (O' ∩ A) := hf.mono fun y hy => hAB hy.2
        by_cases hp : ∃ y ∈ O' ∩ A, 0 < f y
        · obtain ⟨y, hy, hy0⟩ := hp
          refine ⟨1, fun y' hy' => ?_⟩
          have : 0 < f y' := by
            by_contra! h1
            obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hy' hy hfc ⟨h1, hy0.le⟩
            exact hne z hz hz0
          simp [u, sign_pos this]
        · refine ⟨-1, fun y' hy' => ?_⟩
          have : f y' < 0 := lt_of_le_of_ne (by by_contra! h1; exact hp ⟨y', hy', h1⟩) (hne y' hy')
          simp [u, sign_neg this]
      refine ⟨c * k x, ((hkA x hx).const_mul c).congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hO', self_mem_nhdsWithin] with y h1 h2
      exact (hc y ⟨h1, h2⟩).symm
  refine ⟨extendFrom A u, continuousOn_extendFrom hB hlim, fun x hx => ?_, fun x hx => ?_⟩
  · have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hB hx)
    refine tendsto_nhds_unique (tendsto_extendFrom (hlim x hx)).abs ((hkA x hx).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (hu y hy).symm
  · have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hB hx)
    refine ge_of_tendsto ((tendsto_extendFrom (hlim x hx)).mul
      ((hf x hx).mono_left (nhdsWithin_mono _ hAB))) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : u y * f y = k y * |f y| := by
      rw [← sign_mul_self (f y)]
      ring
    rw [h1]
    exact mul_nonneg (hk0 y (hAB hy)) (abs_nonneg _)

/-- One side of a disc in a ball, without the surface and the disc. -/
def openSide (r ε : ℝ) : Set (ℝ × ℝ × ℝ) := {x ∈ ball 0 r | 0 < x.2.1 ∧ 0 < ε * x.2.2}

/-- One side of a disc in a ball, with the surface and the disc. -/
def closedSide (r ε : ℝ) : Set (ℝ × ℝ × ℝ) := {x ∈ ball 0 r | 0 ≤ x.2.1 ∧ 0 ≤ ε * x.2.2}

variable {r ε : ℝ}

theorem isOpen_openSide (r ε : ℝ) : IsOpen (openSide r ε) :=
  isOpen_ball.inter ((isOpen_lt continuous_const continuous_snd.fst).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd.snd)))

theorem convex_openSide (r ε : ℝ) : Convex ℝ (openSide r ε) := by
  refine (convex_ball _ _).inter ((convex_halfSpace_gt (f := fun x : ℝ × ℝ × ℝ => x.2.1)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter (convex_halfSpace_gt
      (f := fun x : ℝ × ℝ × ℝ => ε * x.2.2) ⟨fun x y => ?_, fun c x => ?_⟩ 0))
  · simp [mul_add]
  · simp [mul_left_comm]

theorem openSide_subset : openSide r ε ⊆ closedSide r ε := fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩

theorem closedSide_subset_closure (hε : ε = 1 ∨ ε = -1) :
    closedSide r ε ⊆ closure (openSide r ε) := fun x hx => by
  have hc : Continuous fun δ : ℝ => x + δ • ((0, 1, ε) : ℝ × ℝ × ℝ) := by fun_prop
  have h1 : Tendsto (fun δ : ℝ => x + δ • ((0, 1, ε) : ℝ × ℝ × ℝ)) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [h1.eventually (isOpen_ball.mem_nhds hx.1), self_mem_nhdsWithin] with δ h2 h3
  have h4 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h5 : 0 < δ := h3
  refine ⟨h2, ?_, ?_⟩
  · have := hx.2.1
    simp
    linarith
  · have h6 := hx.2.2
    have : ε * (x + δ • ((0, 1, ε) : ℝ × ℝ × ℝ)).2.2 = ε * x.2.2 + δ := by
      simp
      linear_combination δ * h4
    rw [this]
    linarith

/-- A field near a disc extends to both the surface and the disc, on one side. -/
theorem exists_extension_side (hε : ε = 1 ∨ ε = -1) {b V : I × (ℝ × ℝ × ℝ) → ℝ × ℂ}
    (hV : ContinuousOn V (univ ×ˢ openSide r ε)) {C : ℝ}
    (hV1 : ∀ t, ∀ x ∈ openSide r ε, ‖V (t, x)‖ ≤ C)
    (hVS : ∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 →
      Tendsto V (𝓝[univ ×ˢ openSide r ε] (t, x)) (𝓝 (1, 0)))
    (hVD : ∀ t, ∀ x ∈ closedSide r ε, 0 < x.2.1 → x.2.2 = 0 →
      ∃ v, Tendsto V (𝓝[univ ×ˢ openSide r ε] (t, x)) (𝓝 v) ∧ 0 < ε * v.2.im ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, x) ≠ c • v)) :
    ∃ W : I × (ℝ × ℝ × ℝ) → ℝ × ℂ, ContinuousOn W (univ ×ˢ (closedSide r ε \ {0})) ∧
      (∀ t, ∀ x ∈ openSide r ε, W (t, x) = V (t, x)) ∧
      (∀ t, ∀ x ∈ closedSide r ε, x ≠ 0 → ‖W (t, x)‖ ≤ C) ∧
      (∀ t, ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 → W (t, x) = (1, 0)) ∧
      ∀ t, ∀ x ∈ closedSide r ε, 0 < x.2.1 → x.2.2 = 0 → 0 < ε * (W (t, x)).2.im ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, x) ≠ c • W (t, x)) := by
  have hcl : ∀ t : I, ∀ x ∈ closedSide r ε, (t, x) ∈ closure (univ ×ˢ openSide r ε) :=
    fun t x hx => by
      rw [closure_prod_eq, closure_univ]
      exact ⟨mem_univ _, closedSide_subset_closure hε hx⟩
  have hopen : ∀ t : I, ∀ x ∈ openSide r ε,
      Tendsto V (𝓝[univ ×ˢ openSide r ε] (t, x)) (𝓝 (V (t, x))) := fun t x hx =>
    hV (t, x) ⟨mem_univ _, hx⟩
  have hlim : ∀ t : I, ∀ x ∈ closedSide r ε, x ≠ 0 →
      ∃ v, Tendsto V (𝓝[univ ×ˢ openSide r ε] (t, x)) (𝓝 v) := fun t x hx h0 => by
    rcases hx.2.1.eq_or_lt with h1 | h1
    · exact ⟨_, hVS t x hx h1.symm h0⟩
    · rcases hx.2.2.eq_or_lt with h2 | h2
      · obtain ⟨v, hv, -⟩ := hVD t x hx h1 (by rcases hε with rfl | rfl <;> simpa using h2.symm)
        exact ⟨v, hv⟩
      · exact ⟨_, hopen t x ⟨hx.1, h1, h2⟩⟩
  refine ⟨extendFrom (univ ×ˢ openSide r ε) V, continuousOn_extendFrom (fun q hq => hcl _ _ hq.2.1)
    fun q hq => hlim _ _ hq.2.1 hq.2.2, fun t x hx => extendFrom_eq (hcl t x (openSide_subset hx))
      (hopen t x hx), fun t x hx h0 => ?_, fun t x hx h1 h0 => extendFrom_eq (hcl t x hx)
        (hVS t x hx h1 h0), fun t x hx h1 h2 => ?_⟩
  · have : (𝓝[univ ×ˢ openSide r ε] (t, x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl t x hx)
    refine le_of_tendsto (tendsto_extendFrom (hlim t x hx h0)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using hV1 _ _ hq.2
  · obtain ⟨v, hv, h3⟩ := hVD t x hx h1 h2
    rwa [extendFrom_eq (hcl t x hx) hv]

/-- **The turn at one end of the homotopy.** On one side of a disc the vector `b` is no non-negative
multiple of `W`, and on the open side it is not between `W` and the direction away from the disc.
There is a function `w` such that this is still true after `W` was moved away from the disc and, by
the same multiple of `w`, along it. -/
theorem exists_side_turn (hε : ε = 1 ∨ ε = -1) {b W : ℝ × ℝ × ℝ → ℝ × ℂ} {C : ℝ}
    (hb : ContinuousOn b (closedSide r ε)) (hb1 : ∀ x ∈ closedSide r ε, 0 < (b x).1)
    (hbc : ∀ x ∈ closedSide r ε, x.2.1 = 0 → x.2.2 = 0 → x ≠ 0 → (b x).2.re ≠ 0)
    (hW : ContinuousOn W (closedSide r ε \ {0})) (hWC : ∀ x ∈ closedSide r ε, x ≠ 0 → ‖W x‖ ≤ C)
    (hWS : ∀ x ∈ closedSide r ε, x.2.1 = 0 → x ≠ 0 → W x = (1, 0))
    (hbW : ∀ x ∈ closedSide r ε, x ≠ 0 → ∀ c : ℝ, 0 ≤ c → b x ≠ c • W x)
    (h01 : ∀ x ∈ openSide r ε, ∀ c d : ℝ, 0 ≤ c → 0 ≤ ε * d →
      b x ≠ c • W x + (0, (d : ℂ) * Complex.I)) :
    ∃ w : ℝ × ℝ × ℝ → ℝ, ContinuousOn w (closedSide r ε) ∧
      (∀ x ∈ closedSide r ε, x.2.1 = 0 → x.2.2 = 0 → w x = 0) ∧
      ∀ x ∈ closedSide r ε, x ≠ 0 → ∀ m c : ℝ, 0 ≤ m → 0 ≤ c → b x ≠
        c • (W x + m • ((0, ⟨-(w x * max (W x).1 0), ε⟩) : ℝ × ℂ)) := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let f : ℝ × ℝ × ℝ → ℝ := fun x => (W x).1 * (b x).2.re - (b x).1 * (W x).2.re
  let g : ℝ × ℝ × ℝ → ℝ := fun x => ε * ((b x).1 * (W x).2.im - (W x).1 * (b x).2.im)
  let k : ℝ × ℝ × ℝ → ℝ := fun x => max (-g x) 0 * max (W x).1 0 * (|x.2.1| + |x.2.2|)
  have hre : ∀ {u : ℝ × ℝ × ℝ → ℝ × ℂ} {s}, ContinuousOn u s →
      ContinuousOn (fun x => (u x).2.re) s := fun hu =>
    Complex.continuous_re.comp_continuousOn hu.snd
  have him : ∀ {u : ℝ × ℝ × ℝ → ℝ × ℂ} {s}, ContinuousOn u s →
      ContinuousOn (fun x => (u x).2.im) s := fun hu =>
    Complex.continuous_im.comp_continuousOn hu.snd
  have hb' := hb.mono (sdiff_subset (t := {0}))
  have hfc : ContinuousOn f (closedSide r ε \ {0}) :=
    (hW.fst.mul (hre hb')).sub (hb'.fst.mul (hre hW))
  have hgc : ContinuousOn g (closedSide r ε \ {0}) :=
    continuousOn_const.mul ((hb'.fst.mul (him hW)).sub (hW.fst.mul (him hb')))
  have hkc : ContinuousOn k (closedSide r ε \ {0}) :=
    ((hgc.neg.sup continuousOn_const).mul (hW.fst.sup continuousOn_const)).mul
      (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => |x.2.1| + |x.2.2|).continuousOn
  have hk0 : ∀ x, 0 ≤ k x := fun x => by positivity
  obtain ⟨w, hw, hwk, hwf⟩ := exists_signed (A := openSide r ε) (B := closedSide r ε \ {0})
    (fun x hx => ⟨openSide_subset hx, fun h => by
      have := hx.2.1
      rw [mem_singleton_iff.1 h] at this
      exact lt_irrefl _ this⟩) (sdiff_subset.trans (closedSide_subset_closure hε))
    (fun x _ O hO => by
      obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 hO
      exact ⟨ball x δ, ball_mem_nhds x hδ, h1,
        ((convex_ball x δ).inter (convex_openSide r ε)).isPreconnected⟩) hfc hkc (fun x _ => hk0 x)
    fun x hx h1 => by
      by_contra h2
      have h3 : 0 < max (-g x) 0 * max (W x).1 0 := by
        by_contra! h3
        exact h2 (le_antisymm (mul_nonpos_of_nonpos_of_nonneg h3 (by positivity)) (hk0 x))
      have hν : 0 < (W x).1 := by
        by_contra! h4
        rw [max_eq_right h4, mul_zero] at h3
        exact lt_irrefl _ h3
      have hg : g x < 0 := by
        by_contra! h4
        rw [max_eq_right (neg_nonpos.2 h4), zero_mul] at h3
        exact lt_irrefl _ h3
      refine h01 x hx ((b x).1 / (W x).1) ((b x).2.im - (b x).1 * (W x).2.im / (W x).1)
        (div_nonneg (hb1 x (openSide_subset hx)).le hν.le) ?_ ?_
      · have : ε * ((b x).2.im - (b x).1 * (W x).2.im / (W x).1) = -g x / (W x).1 := by
          simp only [g]
          field_simp
          ring
        rw [this]
        exact div_nonneg (neg_nonneg.2 hg.le) hν.le
      · refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simp [hν.ne']
        · have : (W x).1 * (b x).2.re = (b x).1 * (W x).2.re := sub_eq_zero.1 h1
          simp
          field_simp
          linarith
        · simp
          ring
  classical
  let w' : ℝ × ℝ × ℝ → ℝ := fun x => if x = 0 then 0 else w x
  have hw' : ∀ x, x ≠ 0 → w' x = w x := fun x hx => if_neg hx
  have hwb : ∀ x ∈ closedSide r ε,
      |w' x| ≤ 2 * C * ‖b x‖ * C * (|x.2.1| + |x.2.2|) := fun x hx => by
    by_cases h0 : x = 0
    · simp [w', h0]
    rw [hw' x h0, hwk x ⟨hx, h0⟩]
    have h1 := hWC x hx h0
    have h2 : |(W x).1| ≤ C := (norm_fst_le (W x)).trans h1
    have h3 : |(W x).2.im| ≤ C := (Complex.abs_im_le_norm _).trans ((norm_snd_le (W x)).trans h1)
    have h4 : |(b x).1| ≤ ‖b x‖ := norm_fst_le (b x)
    have h5 : |(b x).2.im| ≤ ‖b x‖ := (Complex.abs_im_le_norm _).trans (norm_snd_le (b x))
    have hC : 0 ≤ C := (norm_nonneg _).trans h1
    have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have h6 : |g x| ≤ 2 * C * ‖b x‖ := by
      simp only [g]
      rw [abs_mul, hε1, one_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul h4 h3 (abs_nonneg _) (norm_nonneg _),
        mul_le_mul h2 h5 (abs_nonneg _) hC]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (max_le ((neg_le_abs _).trans h6) (by positivity))
      (max_le ((le_abs_self _).trans h2) hC) (le_max_right _ _) (by positivity)) (by positivity)
  refine ⟨w', fun x hx => ?_, fun x hx h1 h2 => ?_, fun x hx h0 m c hm hc h1 => ?_⟩
  · by_cases h0 : x = 0
    · subst h0
      have h1 : Tendsto (fun x => 2 * C * ‖b x‖ * C * (|x.2.1| + |x.2.2|)) (𝓝[closedSide r ε] 0)
          (𝓝 0) := by
        have : ContinuousWithinAt (fun x : ℝ × ℝ × ℝ => 2 * C * ‖b x‖ * C * (|x.2.1| + |x.2.2|))
            (closedSide r ε) 0 := (((hb 0 hx).norm.const_mul _).mul_const _).mul
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => |x.2.1| + |x.2.2|).continuousWithinAt
        simpa [ContinuousWithinAt] using this
      have h2 : w' 0 = 0 := if_pos rfl
      rw [ContinuousWithinAt, h2]
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [self_mem_nhdsWithin] with x hx using hwb x hx
    · have h1 : closedSide r ε \ {0} ∈ 𝓝[closedSide r ε] x :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0))
      refine ((hw x ⟨hx, h0⟩).mono_of_mem_nhdsWithin h1).congr_of_eventuallyEq ?_ (hw' x h0)
      filter_upwards [h1] with y hy using hw' y hy.2
  · have := hwb x hx
    rw [h1, h2] at this
    simpa using this
  · rcases hm.eq_or_lt with rfl | hm
    · exact hbW x hx h0 c hc (by simpa using h1)
    rw [hw' x h0] at h1
    have e1 : (b x).1 = c * (W x).1 := by simpa using congrArg Prod.fst h1
    have hν : 0 < (W x).1 := pos_of_mul_pos_right (e1 ▸ hb1 x hx) hc
    have hc' : 0 < c := pos_of_mul_pos_left (e1 ▸ hb1 x hx) hν.le
    rw [max_eq_left hν.le] at h1
    have e2 : (b x).2.re = c * (W x).2.re - c * (m * (w x * (W x).1)) := by
      simpa [sub_eq_add_neg] using congrArg (fun v : ℝ × ℂ => v.2.re) h1
    have e3 : (b x).2.im = c * (W x).2.im + c * (m * ε) := by
      simpa using congrArg (fun v : ℝ × ℂ => v.2.im) h1
    have hw0 : w x = 0 := by
      have h2 := hwf x ⟨hx, h0⟩
      have h3 : w x * f x = -(c * m * ((W x).1 * w x) ^ 2) := by
        simp only [f]
        rw [e1, e2]
        ring
      rw [h3] at h2
      have h4 : ((W x).1 * w x) ^ 2 = 0 := by
        have : 0 < c * m := mul_pos hc' hm
        nlinarith [sq_nonneg ((W x).1 * w x)]
      exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)).resolve_left hν.ne'
    have hk : k x = 0 := by rw [← hwk x ⟨hx, h0⟩, hw0, abs_zero]
    have hg : 0 < -g x := by
      have : -g x = c * m * (W x).1 * (ε * ε) := by
        simp only [g]
        rw [e1, e3]
        ring
      rw [this, hεε, mul_one]
      positivity
    have h5 : |x.2.1| + |x.2.2| = 0 := by
      refine (mul_eq_zero.1 hk).resolve_left ?_
      rw [max_eq_left hg.le, max_eq_left hν.le]
      positivity
    have h6 : x.2.1 = 0 := by
      rw [← abs_eq_zero]
      linarith [abs_nonneg x.2.1, abs_nonneg x.2.2]
    have h7 : x.2.2 = 0 := by
      rw [← abs_eq_zero]
      linarith [abs_nonneg x.2.1, abs_nonneg x.2.2]
    refine hbc x hx h6 h7 h0 ?_
    rw [e2, hw0, hWS x hx h6 h0]
    simp

end FurtherProofs.KuperbergFramed
