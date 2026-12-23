/-
Local geodesics in locally CAT(0) spaces and their continuation.
-/
import Canon.Lemmas.Geometry.CATZero.Segments
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Local geodesics and their continuation

In a space covered by balls with the midpoint inequality two local geodesics that stay close
have convex distance, and a local geodesic moves with its ends: ends close to those of a given
one are joined by a local geodesic no further from it than they are. The new geodesic is the
chain of least energy near the old one.

## Main results

* `Metric.IsCATZeroSet.dist_eq_of_isLocalGeodesicOn`: a local geodesic inside such a set.
* `Metric.IsLocalGeodesicOn.dist_le_chord`: convexity of the distance.
* `Metric.IsLocalGeodesicOn.exists_near`: continuation.
-/

open Set Filter
open scoped Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {γ γ' : ℝ → X} {v v' a b : ℝ} {I J : Set ℝ}

/-- A local geodesic is one on a smaller set of times. -/
theorem IsLocalGeodesicOn.mono (h : IsLocalGeodesicOn γ v I) (hJ : J ⊆ I) :
    IsLocalGeodesicOn γ v J := fun t ht => by
  obtain ⟨δ, hδ, hd⟩ := h t (hJ ht)
  exact ⟨δ, hδ, fun a ha b hb => hd a ⟨hJ ha.1, ha.2⟩ b ⟨hJ hb.1, hb.2⟩⟩

/-- A local geodesic after an affine change of the time. -/
theorem IsLocalGeodesicOn.comp_affine (h : IsLocalGeodesicOn γ v I) {p q : ℝ}
    (hJ : MapsTo (fun s => p + q * s) J I) :
    IsLocalGeodesicOn (fun s => γ (p + q * s)) (v * |q|) J := fun t ht => by
  obtain ⟨δ, hδ, hd⟩ := h _ (hJ ht)
  have hq : 0 < |q| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg q) one_pos
  refine ⟨δ / (|q| + 1), div_pos hδ hq, fun a ha b hb => ?_⟩
  have key : ∀ c ∈ ball t (δ / (|q| + 1)), p + q * c ∈ ball (p + q * t) δ := fun c hc => by
    rw [mem_ball, Real.dist_eq] at hc ⊢
    rw [show p + q * c - (p + q * t) = q * (c - t) by ring, abs_mul]
    calc |q| * |c - t| ≤ (|q| + 1) * |c - t| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|q| + 1) * (δ / (|q| + 1)) := (mul_lt_mul_iff_right₀ hq).2 hc
      _ = δ := mul_div_cancel₀ _ hq.ne'
  rw [hd _ ⟨hJ ha.1, key a ha.2⟩ _ ⟨hJ hb.1, key b hb.2⟩,
    show p + q * a - (p + q * b) = q * (a - b) by ring, abs_mul, mul_assoc]

/-- A local geodesic is continuous. -/
theorem IsLocalGeodesicOn.continuousOn (h : IsLocalGeodesicOn γ v I) : ContinuousOn γ I := by
  intro t ht
  obtain ⟨δ, hδ, hd⟩ := h t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ => v * |s - t|) (𝓝[I] t) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [inter_mem_nhdsWithin I (ball_mem_nhds t hδ)] with s hs
  rw [hd s hs t ⟨ht, mem_ball_self hδ⟩]

/-- The speed of a local geodesic on a proper interval is not negative. -/
theorem IsLocalGeodesicOn.speed_nonneg (h : IsLocalGeodesicOn γ v (Icc a b)) (hab : a < b) :
    0 ≤ v := by
  obtain ⟨δ, hδ, hd⟩ := h a (left_mem_Icc.2 hab.le)
  have he : 0 < min (δ / 2) (b - a) := lt_min (half_pos hδ) (sub_pos.2 hab)
  have hmem : a + min (δ / 2) (b - a) ∈ Icc a b ∩ ball a δ := by
    refine ⟨⟨by linarith, by linarith [min_le_right (δ / 2) (b - a)]⟩, ?_⟩
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos he]
    linarith [min_le_left (δ / 2) (b - a)]
  have := hd a ⟨left_mem_Icc.2 hab.le, mem_ball_self hδ⟩ _ hmem
  rw [sub_add_cancel_left, abs_neg, abs_of_pos he] at this
  exact nonneg_of_mul_nonneg_left (this ▸ dist_nonneg) he

/-- The ends of a local geodesic are no further apart than the speed times the time. -/
theorem IsLocalGeodesicOn.dist_le (h : IsLocalGeodesicOn γ v (Icc a b)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : dist (γ s) (γ t) ≤ v * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  set S := {τ | dist (γ s) (γ τ) ≤ v * |s - τ|}
  have hS : IsClosed (S ∩ Icc s t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (continuous_dist.comp_continuousOn
      (continuousOn_const.prodMk (h.continuousOn.mono hsub))) (by fun_prop)
  refine (hS.Icc_subset_of_forall_exists_gt (by simp [S]) fun x hx y hy => ?_) (right_mem_Icc.2 hst)
  obtain ⟨δ, hδ, hd⟩ := h x (hsub ⟨hx.2.1, hx.2.2.le⟩)
  obtain ⟨z, hxz, hz⟩ := exists_between (lt_min (lt_min hy hx.2.2) (lt_add_of_pos_right x hδ))
  rw [lt_min_iff, lt_min_iff] at hz
  refine ⟨z, ?_, hxz, hz.1.1.le⟩
  have := hd x ⟨hsub ⟨hx.2.1, hx.2.2.le⟩, mem_ball_self hδ⟩ z
    ⟨hsub ⟨hx.2.1.trans hxz.le, hz.1.2.le⟩, by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hxz)]; linarith⟩
  have hsx : dist (γ s) (γ x) ≤ v * |s - x| := hx.1
  simp only [S, mem_ofPred_eq]
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2.1])] at hsx
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxz)] at this
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2.1])]
  linarith [dist_triangle (γ s) (γ x) (γ z)]

/-- The distance of two local geodesics lies below its chord while they stay together in sets
with the midpoint inequality. -/
theorem IsLocalGeodesicOn.dist_le_chord (h : IsLocalGeodesicOn γ v (Icc 0 1))
    (h' : IsLocalGeodesicOn γ' v' (Icc 0 1))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ s, IsCATZeroSet s ∧ ∀ᶠ τ in 𝓝 t, γ τ ∈ s ∧ γ' τ ∈ s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) (γ' t) ≤ (1 - t) * dist (γ 0) (γ' 0) + t * dist (γ 1) (γ' 1) := by
  refine le_chord_of_locally_midpoint_convex (f := fun τ => dist (γ τ) (γ' τ))
    (continuous_dist.comp_continuousOn (h.continuousOn.prodMk h'.continuousOn)) (fun y hy => ?_) ht
  obtain ⟨s, hcat, hev⟩ := hs y hy
  obtain ⟨ε, hε, hev⟩ := eventually_nhds_iff.1 (hev.and (Icc_mem_nhds hy.1 hy.2))
  obtain ⟨δ, hδ, hd⟩ := h y (Ioo_subset_Icc_self hy)
  obtain ⟨δ', hδ', hd'⟩ := h' y (Ioo_subset_Icc_self hy)
  refine ⟨min ε (min δ δ') / 2, half_pos (lt_min hε (lt_min hδ hδ')), fun e he hle => ?_⟩
  have hlt : e < min ε (min δ δ') := hle.trans_lt (half_lt_self (lt_min hε (lt_min hδ hδ')))
  simp only [lt_min_iff] at hlt
  have near : ∀ τ ∈ Icc (y - e) (y + e), ∀ r, e < r → τ ∈ ball y r := fun τ hτ r hr => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
  have mem : ∀ τ ∈ Icc (y - e) (y + e), (γ τ ∈ s ∧ γ' τ ∈ s) ∧ τ ∈ Icc (0 : ℝ) 1 :=
    fun τ hτ => hev (near τ hτ ε hlt.1)
  have m := isMidpoint_of_dist_eq (c := γ) (v := v) (show y - e ≤ y + e by linarith)
    fun p hp q hq => hd p ⟨(mem p hp).2, near p hp δ hlt.2.1⟩ q ⟨(mem q hq).2, near q hq δ hlt.2.1⟩
  have m' := isMidpoint_of_dist_eq (c := γ') (v := v') (show y - e ≤ y + e by linarith)
    fun p hp q hq =>
      hd' p ⟨(mem p hp).2, near p hp δ' hlt.2.2⟩ q ⟨(mem q hq).2, near q hq δ' hlt.2.2⟩
  rw [show (y - e + (y + e)) / 2 = y by ring] at m m'
  have ml := (mem (y - e) ⟨le_rfl, by linarith⟩).1
  have mr := (mem (y + e) ⟨by linarith, le_rfl⟩).1
  have mc := (mem y ⟨by linarith, by linarith⟩).1
  exact hcat.dist_midpoint_midpoint_le ml.1 mr.1 ml.2 mr.2 mc.1 mc.2 m m'

/-- A local geodesic inside a set with the midpoint inequality is a geodesic. -/
theorem IsCATZeroSet.dist_eq_of_isLocalGeodesicOn {s : Set X} (hs : IsCATZeroSet s)
    (h : IsLocalGeodesicOn γ v (Icc a b)) (hmem : MapsTo γ (Icc a b) s) {p q : ℝ}
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) : dist (γ p) (γ q) = v * |p - q| := by
  wlog hpq : p ≤ q generalizing p q
  · rw [dist_comm, abs_sub_comm]
    exact this hq hp (le_of_not_ge hpq)
  refine le_antisymm (h.dist_le hp hq) ?_
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  have hmaps : MapsTo (fun u => p + (q - p) * u) (Icc 0 1) (Icc a b) := fun u hu =>
    ⟨by nlinarith [hp.1, hu.1], by nlinarith [hq.2, hu.2]⟩
  have hc := h.comp_affine hmaps
  have hconst : IsLocalGeodesicOn (fun _ => γ p) 0 (Icc (0 : ℝ) 1) := fun _ _ =>
    ⟨1, one_pos, fun _ _ _ _ => by simp⟩
  obtain ⟨δ, hδ, hd⟩ := h p hp
  set u := min (δ / (2 * (q - p))) 1
  have hu : 0 < u := lt_min (div_pos hδ (by linarith)) one_pos
  have hu' : u ≤ 1 := min_le_right _ _
  have h1 := hconst.dist_le_chord hc (t := u) (fun t ht => ⟨s, hs,
    eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun τ hτ => ⟨hmem hp, hmem (hmaps hτ)⟩⟩)
    ⟨hu.le, hu'⟩
  have hball : p + (q - p) * u ∈ ball p δ := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos (sub_pos.2 hlt) hu)]
    have := mul_le_mul_of_nonneg_left (min_le_left (δ / (2 * (q - p))) 1) (sub_pos.2 hlt).le
    rw [show (q - p) * (δ / (2 * (q - p))) = δ / 2 by
      field_simp [(sub_pos.2 hlt).ne']] at this
    linarith
  rw [hd p ⟨hp, mem_ball_self hδ⟩ _ ⟨hmaps ⟨hu.le, hu'⟩, hball⟩,
    sub_add_cancel_left, abs_neg, abs_of_pos (mul_pos (sub_pos.2 hlt) hu)] at h1
  simp only [mul_zero, add_zero, mul_one, dist_self, zero_add, add_sub_cancel] at h1
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
  exact le_of_mul_le_mul_left (by linarith) hu

/-- A chain of least energy among those near a given one is a chain of midpoints. -/
theorem isMidpoint_of_sum_sq_dist_le {p : ℕ → X} {N j : ℕ} {m : X} (hj : j + 1 < N)
    (hm : IsMidpoint m (p j) (p (j + 2)))
    (h : ∑ i ∈ Finset.range N, dist (p i) (p (i + 1)) ^ 2 ≤
      ∑ i ∈ Finset.range N,
        dist (Function.update p (j + 1) m i) (Function.update p (j + 1) m (i + 1)) ^ 2) :
    IsMidpoint (p (j + 1)) (p j) (p (j + 2)) := by
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact Finset.mem_range.2 (by omega)
  have hrest : ∀ i ∈ Finset.range N \ {j, j + 1},
      dist (Function.update p (j + 1) m i) (Function.update p (j + 1) m (i + 1)) ^ 2 =
        dist (p i) (p (i + 1)) ^ 2 := fun i hi => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Function.update_of_ne hi.2.2, Function.update_of_ne (by omega)]
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_congr rfl hrest,
    Finset.sum_pair (Nat.ne_of_lt j.lt_succ_self), Finset.sum_pair (Nat.ne_of_lt j.lt_succ_self),
    Function.update_self, Function.update_of_ne (Nat.ne_of_lt j.lt_succ_self),
    Function.update_of_ne (show j + 1 + 1 ≠ j + 1 by omega), hm.1, hm.2] at h
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle (p j) (p (j + 1)) (p (j + 2))) 2
  have e : dist (p j) (p (j + 1)) = dist (p (j + 1)) (p (j + 2)) :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
  have e' : dist (p j) (p (j + 1)) + dist (p (j + 1)) (p (j + 2)) ≤ dist (p j) (p (j + 2)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
    rw [← e] at ht h ⊢
    nlinarith
  have := dist_triangle (p j) (p (j + 1)) (p (j + 2))
  exact ⟨by linarith, by linarith⟩

/-- **Continuation.** Ends close to those of a local geodesic are joined by a local geodesic,
and this is no further from the given one than its ends are. -/
theorem IsLocalGeodesicOn.exists_near [ProperSpace X]
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r > 0, IsCATZeroSet (ball (γ t) r))
    (hγ : IsLocalGeodesicOn γ v (Icc 0 1)) :
    ∃ η > 0, ∀ x y, dist x (γ 0) ≤ η → dist y (γ 1) ≤ η →
      ∃ c w, IsLocalGeodesicOn c w (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
        ∀ t ∈ Icc (0 : ℝ) 1, dist (c t) (γ t) ≤ max (dist x (γ 0)) (dist y (γ 1)) := by
  obtain ⟨ρ, hρ, hball⟩ :=
    exists_uniform_isCATZeroSet (forall_mem_image.2 hloc)
        (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
  have hv := hγ.speed_nonneg zero_lt_one
  obtain ⟨N, hN1, hvN⟩ : ∃ N : ℕ, 1 ≤ N ∧ v / N ≤ ρ / 8 := by
    refine ⟨max 1 ⌈v / (ρ / 8)⌉₊, le_max_left _ _, ?_⟩
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by positivity)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 hN1
  refine ⟨ρ / 8, by positivity, fun x y hx hy => ?_⟩
  set M := max (dist x (γ 0)) (dist y (γ 1))
  have hM0 : 0 ≤ M := dist_nonneg.trans (le_max_left _ _)
  have hM : M ≤ ρ / 8 := max_le hx hy
  set θ : ℕ → ℝ := fun k => min ((k : ℝ) / N) 1
  have hθ : ∀ k, θ k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hθ' : ∀ k ≤ N, θ k = k / N := fun k hk =>
    min_eq_left ((div_le_one hN).2 (Nat.cast_le.2 hk))
  let q : ℕ → X := fun k => γ (θ k)
  have hq : ∀ k, IsCATZeroSet (closedBall (q k) ρ) := fun k => hball _ (mem_image_of_mem _ (hθ k))
  have hq0 : q 0 = γ 0 := by simp [q, θ]
  have hqN : q N = γ 1 := by simp [q, θ, div_self hN.ne']
  have hqd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k ≤ N, |(k : ℝ) / N - s| ≤ 1 / N →
      dist (q k) (γ s) ≤ ρ / 8 := fun s hs k hk h => by
    refine le_trans ?_ hvN
    rw [div_eq_mul_one_div v]
    exact (hγ.dist_le (hθ k) hs).trans
      (mul_le_mul_of_nonneg_left (by rwa [hθ' k hk]) hv)
  -- chains from `x` to `y` near the old one
  set C : Set (ℕ → X) := univ.pi fun k => if k = 0 then {x} else if k = N then {y} else
    closedBall (q k) M
  have hC : IsCompact C := isCompact_univ_pi fun k => by
    split_ifs <;> first | exact isCompact_singleton | exact isCompact_closedBall _ _
  obtain ⟨p, hpC, hmin⟩ := hC.exists_isMinOn
    (f := fun p => ∑ i ∈ Finset.range N, dist (p i) (p (i + 1)) ^ 2)
    ⟨fun k => if k = 0 then x else if k = N then y else q k, fun k _ => by
      by_cases h0 : k = 0 <;> by_cases h1 : k = N <;> simp_all⟩
    (Continuous.continuousOn (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).dist (continuous_apply (i + 1))).pow 2))
  have hp0 : p 0 = x := by simpa using hpC 0 (mem_univ _)
  have hpN : p N = y := by
    simpa [Nat.one_le_iff_ne_zero.1 hN1] using hpC N (mem_univ _)
  have hpq : ∀ k ≤ N, dist (p k) (q k) ≤ M := fun k hk => by
    have : p k ∈ (if k = 0 then {x} else if k = N then {y} else closedBall (q k) M : Set X) :=
      hpC k (mem_univ _)
    split_ifs at this with h0 h1
    · rw [h0, hp0, hq0]; exact le_max_left _ _
    · rw [h1, hpN, hqN]; exact le_max_right _ _
    · exact mem_closedBall.1 this
  have hmid : ∀ j, j + 2 ≤ N → IsMidpoint (p (j + 1)) (p j) (p (j + 2)) := fun j hj => by
    have near : ∀ i ≤ N, j ≤ i → i ≤ j + 2 → dist (q i) (q (j + 1)) ≤ ρ / 8 :=
      fun i hi h1 h2 => by
        refine hqd _ (hθ _) i hi ?_
        rw [hθ' (j + 1) (by omega), ← sub_div, abs_div, Nat.abs_cast]
        gcongr
        rw [abs_le]
        constructor
        · have : (j : ℝ) ≤ i := by exact_mod_cast h1
          push_cast; linarith
        · have : (i : ℝ) ≤ j + 2 := by exact_mod_cast h2
          push_cast; linarith
    have hmem : ∀ i ≤ N, j ≤ i → i ≤ j + 2 →
        p i ∈ closedBall (q (j + 1)) ρ ∧ q i ∈ closedBall (q (j + 1)) ρ := fun i hi h1 h2 =>
      ⟨mem_closedBall.2 ((dist_triangle _ (q i) _).trans
          ((add_le_add (hpq i hi) (near i hi h1 h2)).trans (by linarith))),
        mem_closedBall.2 ((near i hi h1 h2).trans (by linarith))⟩
    obtain ⟨m, hm, hmm⟩ := (hq (j + 1)).exists_midpoint _ (hmem j (by omega) le_rfl (by omega)).1
      _ (hmem (j + 2) hj (by omega) le_rfl).1
    have hqm : IsMidpoint (q (j + 1)) (q j) (q (j + 2)) := by
      have hab : θ j ≤ θ (j + 2) := by
        rw [hθ' j (by omega), hθ' (j + 2) hj]; gcongr; omega
      have hsub : Icc (θ j) (θ (j + 2)) ⊆ Icc 0 1 := Icc_subset_Icc (hθ j).1 (hθ _).2
      have := isMidpoint_of_dist_eq (c := γ) hab fun u hu w hw =>
        (hq (j + 1)).dist_eq_of_isLocalGeodesicOn (hγ.mono hsub) (fun τ hτ => by
          rw [mem_closedBall, dist_comm]
          refine le_trans (hqd τ (hsub hτ) (j + 1) (by omega) ?_) (by linarith)
          rw [hθ' j (by omega), hθ' (j + 2) hj, mem_Icc, div_le_iff₀ hN, le_div_iff₀ hN] at hτ
          push_cast at hτ ⊢
          rw [show ((j : ℝ) + 1) / N - τ = ((j + 1) - N * τ) / N by field_simp, abs_div,
            Nat.abs_cast]
          gcongr
          rw [abs_le]
          constructor <;> linarith) hu hw
      rwa [show (θ j + θ (j + 2)) / 2 = θ (j + 1) by
        rw [hθ' j (by omega), hθ' (j + 1) (by omega), hθ' (j + 2) hj]; push_cast; ring] at this
    have hmM : dist m (q (j + 1)) ≤ M := by
      have := (hq (j + 1)).dist_midpoint_midpoint_le (hmem j (by omega) le_rfl (by omega)).1
        (hmem (j + 2) hj (by omega) le_rfl).1 (hmem j (by omega) le_rfl (by omega)).2
        (hmem (j + 2) hj (by omega) le_rfl).2 hm (mem_closedBall_self hρ.le) hmm hqm
      linarith [hpq j (by omega), hpq (j + 2) hj]
    refine isMidpoint_of_sum_sq_dist_le (show j + 1 < N by omega) hmm (hmin fun k _ => ?_)
    rcases eq_or_ne k (j + 1) with rfl | hk
    · simpa [show j + 1 ≠ N by omega] using hmM
    · rw [Function.update_of_ne hk]
      exact hpC k (mem_univ _)
  set D := dist (p 0) (p 1)
  have hD : ∀ k < N, dist (p k) (p (k + 1)) = D := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [(hmid k hk).2, ← (hmid k hk).1]
      exact ih (by omega)
  have hD' : D ≤ 3 * ρ / 8 := by
    have h01 : dist (q 0) (q 1) ≤ ρ / 8 := by
      refine hqd _ (hθ 1) 0 (Nat.zero_le N) ?_
      rw [hθ' 1 hN1, ← sub_div, abs_div, Nat.abs_cast]
      norm_num
    linarith [dist_triangle4 (p 0) (q 0) (q 1) (p 1), hpq 0 (Nat.zero_le N), hpq 1 hN1,
      dist_comm (q 1) (p 1)]
  have hσ : ∀ k, ∃ c : ℝ → X, k < N → c 0 = p k ∧ c 1 = p (k + 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (c u) (c w) = D * |u - w| := fun k => by
    by_cases hk : k < N
    · have hmem : p (k + 1) ∈ closedBall (q k) ρ := mem_closedBall.2 (by
        linarith [dist_triangle (p (k + 1)) (p k) (q k), hpq k hk.le, hD k hk,
          dist_comm (p (k + 1)) (p k)])
      obtain ⟨c, h0, h1, -, hc⟩ := exists_segment isClosed_closedBall (hq k).exists_midpoint
        (mem_closedBall.2 ((hpq k hk.le).trans (by linarith))) hmem
      exact ⟨c, fun _ => ⟨h0, h1, by rwa [hD k hk] at hc⟩⟩
    · exact ⟨γ, fun h => absurd h hk⟩
  choose σ hσ using hσ
  let piece : ℝ → ℕ := fun t => min ⌊N * t⌋₊ (N - 1)
  let c : ℝ → X := fun t => σ (piece t) (N * t - piece t)
  -- the pieces fit together
  have hpiece : ∀ t ∈ Icc (0 : ℝ) 1, piece t < N ∧ (N : ℝ) * t - piece t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => by
      refine ⟨by simp only [piece]; omega, ?_⟩
      have h1 : (⌊(N : ℝ) * t⌋₊ : ℝ) ≤ N * t := Nat.floor_le (mul_nonneg hN.le ht.1)
      have h2 : (N : ℝ) * t < ⌊(N : ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
      rcases le_total ⌊(N : ℝ) * t⌋₊ (N - 1) with h | h
      · simp only [piece, min_eq_left h]; constructor <;> linarith
      · simp only [piece, min_eq_right h]
        have : ((N - 1 : ℕ) : ℝ) ≤ ⌊(N : ℝ) * t⌋₊ := Nat.cast_le.2 h
        rw [Nat.cast_sub hN1, Nat.cast_one] at this ⊢
        constructor <;> nlinarith [ht.2]
  have hloc' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → (N : ℝ) * (t - s) < 1 →
      dist (c s) (c t) = N * D * (t - s) := fun s hs t ht hst hlt => by
    obtain ⟨hks, hus⟩ := hpiece s hs
    obtain ⟨hkt, hut⟩ := hpiece t ht
    have hle : piece s ≤ piece t :=
      min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hst hN.le)) le_rfl
    rcases eq_or_lt_of_le hle with he | hlt'
    · show dist (σ _ _) (σ _ _) = _
      rw [← he, (hσ _ hks).2.2 _ hus _ (he ▸ hut), show (N : ℝ) * s - piece s - (N * t - piece s) =
        N * (s - t) by ring, abs_mul, Nat.abs_cast, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      ring
    have hsucc : piece t = piece s + 1 := by
      by_contra hne
      have : (piece s : ℝ) + 2 ≤ piece t := by
        exact_mod_cast (show piece s + 2 ≤ piece t by omega)
      linarith [hus.2, hut.1]
    obtain ⟨a0, a1, ad⟩ := hσ _ hks
    obtain ⟨b0, b1, bd⟩ := hσ _ hkt
    set k := piece s
    have u1 := ad _ hus 1 (right_mem_Icc.2 zero_le_one)
    have u0 := ad 0 (left_mem_Icc.2 zero_le_one) _ hus
    have w0 := bd 0 (left_mem_Icc.2 zero_le_one) _ hut
    have w1 := bd _ hut 1 (right_mem_Icc.2 zero_le_one)
    rw [a1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hus.2)] at u1
    rw [a0, zero_sub, abs_neg, abs_of_nonneg hus.1] at u0
    rw [b0, zero_sub, abs_neg, abs_of_nonneg hut.1, hsucc] at w0
    rw [b1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hut.2), hsucc] at w1
    show dist (σ k _) (σ (piece t) _) = _
    rw [hsucc] at hkt ⊢
    push_cast at u0 u1 w0 w1 ⊢
    have t1 := dist_triangle (σ k (N * s - k)) (p (k + 1)) (σ (k + 1) (N * t - (k + 1)))
    have t2 := dist_triangle4 (p k) (σ k (N * s - k)) (σ (k + 1) (N * t - (k + 1))) (p (k + 1 + 1))
    have hm := hmid k (by omega)
    have hm1 := hm.1
    rw [hD k hks] at hm1
    apply le_antisymm <;> linarith
  have hcgeo : IsLocalGeodesicOn c (N * D) (Icc 0 1) := fun t _ =>
    ⟨1 / (2 * N), by positivity, fun a ha b hb => by
      have hab : (N : ℝ) * |a - b| < 1 := by
        have h1 := mem_ball.1 ha.2
        have h2 := mem_ball.1 hb.2
        rw [Real.dist_eq] at h1 h2
        have h3 : |a - b| < 1 / N := by
          rw [show (1 : ℝ) / N = 1 / (2 * N) + 1 / (2 * N) by field_simp; ring]
          linarith [abs_sub_le a t b, abs_sub_comm b t]
        rw [lt_div_iff₀ hN] at h3
        linarith
      rcases le_total a b with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at hab ⊢
        exact hloc' a ha.1 b hb.1 h hab
      · rw [abs_of_nonneg (sub_nonneg.2 h)] at hab ⊢
        rw [dist_comm]
        exact hloc' b hb.1 a ha.1 h hab⟩
  have hc0 : c 0 = x := by
    simp [c, piece, (hσ 0 (by omega)).1, hp0]
  have hc1 : c 1 = y := by
    simp [c, piece, Nat.cast_sub hN1,
      (hσ (N - 1) (by omega)).2.1, Nat.sub_add_cancel hN1, hpN]
  refine ⟨c, N * D, hcgeo, hc0, hc1, fun t ht => ?_⟩
  have hclose : ∀ τ ∈ Icc (0 : ℝ) 1, dist (c τ) (γ τ) ≤ 5 * ρ / 8 := fun τ hτ => by
    obtain ⟨hk, hu⟩ := hpiece τ hτ
    have h1 : dist (p (piece τ)) (c τ) ≤ D := by
      show dist (p (piece τ)) (σ _ _) ≤ D
      rw [← (hσ _ hk).1, (hσ _ hk).2.2 0 (left_mem_Icc.2 zero_le_one) _ hu, zero_sub, abs_neg,
        abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right dist_nonneg hu.2
    have h2 : dist (q (piece τ)) (γ τ) ≤ ρ / 8 := by
      refine hqd τ hτ _ hk.le ?_
      rw [show (piece τ : ℝ) / N - τ = (piece τ - N * τ) / N by field_simp, abs_div, Nat.abs_cast]
      gcongr
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    linarith [dist_triangle4 (c τ) (p (piece τ)) (q (piece τ)) (γ τ), hpq _ hk.le,
      dist_comm (c τ) (p (piece τ))]
  refine (hcgeo.dist_le_chord hγ (fun τ hτ =>
    ⟨closedBall (γ τ) ρ, hball _ (mem_image_of_mem _ (Ioo_subset_Icc_self hτ)), ?_⟩) ht).trans ?_
  · have hlim : Tendsto (fun u => dist (γ u) (γ τ)) (𝓝 τ) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1
        (hγ.continuousOn.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
    filter_upwards [hlim.eventually (ge_mem_nhds (show (0 : ℝ) < ρ / 8 by positivity)),
      Icc_mem_nhds hτ.1 hτ.2] with u hu hu'
    exact ⟨mem_closedBall.2 (by linarith [dist_triangle (c u) (γ u) (γ τ), hclose u hu']),
      mem_closedBall.2 (by linarith)⟩
  · rw [hc0, hc1]
    calc _ ≤ (1 - t) * M + t * M := add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 ht.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ = M := by ring

end Metric
