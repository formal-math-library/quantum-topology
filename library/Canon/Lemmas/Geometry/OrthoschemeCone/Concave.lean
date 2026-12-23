/-
Concave heights along local geodesics of orthoscheme cones.
-/
import Canon.Lemmas.Geometry.CATZero.Midpoint
import Canon.Lemmas.Geometry.OrthoschemeCone.Apartment
import Mathlib.Analysis.Convex.Function

/-!
# Concave heights along local geodesics

Let `c` be a function on a graded interval such that every chain lies in an apartment in which
`c` counts the places of a set `A`, and in which the join of a flag with `A` depends only on the
flag.  Then the height of `c` is concave along local geodesics of the cone.

At a time `t` the curve is joined to its values at `t - s` and at `t + s` for small `s`.  In the
two apartments the points of `γ t` moved by `l` along the indicators of the sets `A` agree, as
their superlevel sets are joins of those of `γ t` with `A`.  So the path through this point is no
shorter than the geodesic, and the first order in `l` is the midpoint inequality for the height.

## Main results

* `Geometry.OrthoschemeCone.concaveOn_height`: the height is concave along local geodesics.
-/

open Set Function

namespace Geometry.OrthoschemeCone

/-- If two vectors of length `a` move with velocities `u`, `v` and the sum of their lengths does
not drop below `2 a`, then the sum of the products with the velocities is not positive. -/
theorem inner_add_inner_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} {w w' u v : E} (hw : ‖w‖ = a) (hw' : ‖w'‖ = a)
    (h : ∀ l : ℝ, 0 ≤ l → 2 * a ≤ ‖w - l • u‖ + ‖w' - l • v‖) :
    inner ℝ w u + inner ℝ w' v ≤ 0 := by
  have key : ∀ l : ℝ, 0 < l →
      2 * (inner ℝ w u + inner ℝ w' v) ≤ l * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun l hl => by
    have h1 := norm_sub_sq_real w (l • u)
    have h2 := norm_sub_sq_real w' (l • v)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hl.le, mul_pow, hw] at h1
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hl.le, mul_pow, hw'] at h2
    have h3 := pow_le_pow_left₀ (mul_nonneg zero_le_two (hw ▸ norm_nonneg w)) (h l hl.le) 2
    refine le_of_mul_le_mul_left ?_ hl
    nlinarith [sq_nonneg (‖w - l • u‖ - ‖w' - l • v‖)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 + 1 := by positivity
  have := key (ε / (‖u‖ ^ 2 + ‖v‖ ^ 2 + 1)) (div_pos hε hC)
  have := mul_div_cancel₀ ε hC.ne'
  nlinarith [div_pos hε hC]

/-- A continuous function on an interval of reals that is midpoint concave near each time is
concave. -/
theorem concaveOn_of_eventually_midpoint {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I)
    (h : ∀ t ∈ I, ∃ δ > 0, ∀ s, 0 < s → s < δ → t - s ∈ I → t + s ∈ I →
      f (t - s) + f (t + s) ≤ 2 * f t) : ConcaveOn ℝ I f := by
  refine LinearOrder.concaveOn_of_lt hI fun x hx y hy hxy p q hp hq hpq => ?_
  have hsub : Icc x y ⊆ I := hI.ordConnected.out hx hy
  set g : ℝ → ℝ := fun t => f t - ((y - t) / (y - x) * f x + (t - x) / (y - x) * f y)
  have hxy' : y - x ≠ 0 := sub_ne_zero.2 hxy.ne'
  have hg : ContinuousOn g (Icc x y) := (hf.mono hsub).sub (by fun_prop)
  have hnonneg : ∀ t ∈ Icc x y, 0 ≤ g t := by
    by_contra hc
    push Not at hc
    obtain ⟨t, ht, htneg⟩ := hc
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hg
    set S := Icc x y ∩ g ⁻¹' {g m}
    have hS : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    obtain ⟨z, ⟨hz, hgz : g z = g m⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hS
      inter_subset_left).exists_isMaxOn ⟨m, hm, rfl⟩ continuousOn_id
    have hgneg : g z < 0 := hgz.trans_le (hmin ht) |>.trans_lt htneg
    have hxz : x < z := hz.1.lt_of_ne fun e => by
      simp [g, ← e, hxy'] at hgneg
    have hzy : z < y := hz.2.lt_of_ne fun e => by
      simp [g, e, hxy'] at hgneg
    obtain ⟨δ, hδ, hmid⟩ := h z (hsub hz)
    set e := min (δ / 2) (min (z - x) (y - z))
    have he : 0 < e := lt_min (half_pos hδ) (lt_min (by linarith) (by linarith))
    have he1 : e ≤ δ / 2 := min_le_left _ _
    have he2 : e ≤ z - x := (min_le_right _ _).trans (min_le_left _ _)
    have he3 : e ≤ y - z := (min_le_right _ _).trans (min_le_right _ _)
    have hu : z - e ∈ Icc x y := ⟨by linarith, by linarith⟩
    have hw : z + e ∈ Icc x y := ⟨by linarith, by linarith⟩
    have hfz := hmid e he (by linarith) (hsub hu) (hsub hw)
    have hgu : g m ≤ g (z - e) := hmin hu
    have hgw : g m < g (z + e) := (hmin hw).lt_of_ne fun h' => by
      have := hmax (a := z + e) ⟨hw, h'.symm⟩
      simp only [id_eq] at this
      exact absurd this (by simp [he])
    have hlin : g (z - e) + g (z + e) = f (z - e) + f (z + e) - 2 * f z + 2 * g z := by
      simp only [g]
      ring
    linarith
  have ht : p • x + q • y ∈ Icc x y := by
    obtain rfl : q = 1 - p := by linarith
    constructor <;> simp only [smul_eq_mul] <;> nlinarith
  have := hnonneg _ ht
  simp only [g, smul_eq_mul] at this ⊢
  rw [show y - (p * x + q * y) = p * (y - x) by linear_combination y * hpq.symm,
    show p * x + q * y - x = q * (y - x) by linear_combination x * hpq,
    mul_div_cancel_right₀ _ hxy', mul_div_cancel_right₀ _ hxy'] at this
  linarith

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

/-- Every point near `p` lies in a chamber with `p`. -/
theorem exists_forall_joined (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (p : OrthoschemeCone N r a b) : ∃ δ > 0, ∀ q, dist p q < δ → Joined p q := by
  classical
  set s := Finset.univ.filter fun z => z ≠ b ∧ p.weight z ≠ 0
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ z ∈ s, δ ≤ p.weight z := by
    rcases s.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · refine ⟨s.inf' h p.weight, (Finset.lt_inf'_iff h).2 fun z hz => ?_,
        fun z hz => Finset.inf'_le _ hz⟩
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact (p.nonneg z hz.1).lt_of_ne hz.2.symm
  refine ⟨δ / 2, half_pos hδ, fun q hq => ?_⟩
  have hsub : support p.weight ⊆ insert b (support q.weight) := fun z hz => by
    rcases eq_or_ne z b with rfl | hzb
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ fun h0 => ?_
      have hd := abs_weight_sub_le_dist hr hN p q z
      rw [h0, sub_zero] at hd
      linarith [hmin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hzb, hz⟩),
        le_abs_self (p.weight z)]
  refine IsChain.mono (union_subset hsub (subset_insert _ _)) (q.chain.insert fun z hz hne => ?_)
  exact .inr (q.mem z hz).2

/-- The height depends continuously on the point. -/
theorem continuous_height (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (c : P → ℝ) :
    Continuous fun p : OrthoschemeCone N r a b => height c p :=
  continuous_finsetSum _ fun z _ => (continuous_weight hr hN z).mul continuous_const

variable {c : P → ℝ} {k : P → P → P}

/-- At a point joined to two others at equal distances, at the ends of a geodesic through it, the
height is at least the mean of theirs. -/
theorem height_add_height_le (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hc : ∀ C : Set P, IsChain (· ≤ ·) C → (∀ z ∈ C, a < z ∧ z ≤ b) →
      ∃ (β : Finset (Fin N) → P) (A : Finset (Fin N)), IsApartment r a b β ∧ C ⊆ range β ∧
        (∀ B, c (β B) = (A ∩ B).card) ∧
        ∀ B₁ B₂, B₁ ⊆ B₂ → β (B₁ ∪ (A ∩ B₂)) = k (β B₁) (β B₂))
    {y p q : OrthoschemeCone N r a b} {d : ℝ} (hp : Joined y p) (hq : Joined y q)
    (hyp : dist y p = d) (hyq : dist y q = d) (hpq : dist p q = 2 * d) :
    height c p + height c q ≤ 2 * height c y := by
  classical
  have hchain : ∀ {o o' : OrthoschemeCone N r a b}, Joined o o' →
      ∀ z ∈ support o.weight ∪ support o'.weight, a < z ∧ z ≤ b :=
    fun {o o'} _ z hz => hz.elim (o.mem z) (o'.mem z)
  obtain ⟨β, A, hβ, hC, hA, hk⟩ := hc _ hp (hchain hp)
  obtain ⟨β', A', hβ', hC', hA', hk'⟩ := hc _ hq (hchain hq)
  obtain ⟨Y, X, hY, hX, hYX⟩ := hβ.exists_point_eq hr hN hp hC
  obtain ⟨Y', X', hY', hX', hYX'⟩ := hβ'.exists_point_eq hr hN hq hC'
  set U : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun m => if m ∈ A then 1 else 0
  set U' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun m => if m ∈ A' then 1 else 0
  have hlevel : ∀ {Z : EuclideanSpace ℝ (Fin N)} {B : Finset (Fin N)} {l : ℝ}, 0 ≤ l → ∀ s,
      superlevel (Z + l • (WithLp.toLp 2 fun m => if m ∈ B then (1 : ℝ) else 0)) s =
        superlevel Z s ∪ (B ∩ superlevel Z (s - l)) := fun {Z B l} hl s => by
    ext m
    by_cases hm : m ∈ B
    · simp [superlevel, hm, sub_lt_iff_lt_add]
      intro h
      linarith
    · simp [superlevel, hm]
  have hmono : ∀ (Z : EuclideanSpace ℝ (Fin N)) {l : ℝ}, 0 ≤ l → ∀ s,
      superlevel Z s ⊆ superlevel Z (s - l) := fun Z l hl s m hm => by
    simp only [superlevel, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    linarith
  have hmeet : ∀ l : ℝ, 0 ≤ l → hβ.point (Y + l • U) = hβ'.point (Y' + l • U') := fun l hl =>
    hβ.point_eq_of_level_eq hβ' hr hN fun s => by
      rw [hlevel hl, hlevel hl, hk _ _ (hmono Y hl s), hk' _ _ (hmono Y' hl s),
        hβ.level_eq_of_point_eq hβ' hr (hY.trans hY'.symm) s,
        hβ.level_eq_of_point_eq hβ' hr (hY.trans hY'.symm) (s - l)]
  have key : inner ℝ (X - Y) U + inner ℝ (X' - Y') U' ≤ 0 :=
    inner_add_inner_nonpos (a := d) (by rw [norm_sub_rev, hYX, hyp])
      (by rw [norm_sub_rev, hYX', hyq]) fun l hl => by
      rw [← hpq]
      refine (dist_triangle _ (hβ.point (Y + l • U)) _).trans (add_le_add ?_ ?_)
      · rw [← hX, sub_sub]
        exact hβ.dist_point_point_le _ _
      · rw [hmeet l hl, ← hX', dist_comm, sub_sub]
        exact hβ'.dist_point_point_le _ _
  have hinner : ∀ (B : Finset (Fin N)) (Z : EuclideanSpace ℝ (Fin N)),
      inner ℝ Z (WithLp.toLp 2 fun m => if m ∈ B then (1 : ℝ) else 0) = ∑ m ∈ B, Z m :=
    fun B Z => by simp [PiLp.inner_apply, Finset.sum_ite_mem, Finset.univ_inter]
  have e1 : height c p - height c y = inner ℝ (X - Y) U := by
    rw [← hX, ← hY, hβ.height_point hA, hβ.height_point hA, hinner]
    simp
  have e2 : height c q - height c y = inner ℝ (X' - Y') U' := by
    rw [← hX', ← hY', hβ'.height_point hA', hβ'.height_point hA', hinner]
    simp
  linarith

/-- The height is concave along local geodesics of the cone. -/
theorem concaveOn_height (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hc : ∀ C : Set P, IsChain (· ≤ ·) C → (∀ z ∈ C, a < z ∧ z ≤ b) →
      ∃ (β : Finset (Fin N) → P) (A : Finset (Fin N)), IsApartment r a b β ∧ C ⊆ range β ∧
        (∀ B, c (β B) = (A ∩ B).card) ∧
        ∀ B₁ B₂, B₁ ⊆ B₂ → β (B₁ ∪ (A ∩ B₂)) = k (β B₁) (β B₂))
    {γ : ℝ → OrthoschemeCone N r a b} {v : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hγ : Metric.IsLocalGeodesicOn γ v I) : ConcaveOn ℝ I fun t => height c (γ t) := by
  have hcont : ContinuousOn γ I := fun t ht => by
    obtain ⟨δ, hδ, hδ'⟩ := hγ t ht
    refine Metric.continuousWithinAt_iff.2 fun ε hε =>
      ⟨min δ (ε / (|v| + 1)), lt_min hδ (by positivity), fun u hu hut => ?_⟩
    have hu' : u ∈ I ∩ Metric.ball t δ := ⟨hu, hut.trans_le (min_le_left _ _)⟩
    have hv := (lt_div_iff₀ (by positivity : (0 : ℝ) < |v| + 1)).1
      (hut.trans_le (min_le_right _ _))
    rw [hδ' u hu' t ⟨ht, Metric.mem_ball_self hδ⟩, ← Real.dist_eq]
    nlinarith [le_abs_self v, dist_nonneg (x := u) (y := t)]
  refine concaveOn_of_eventually_midpoint hI ((continuous_height hr hN c).comp_continuousOn hcont)
    fun t ht => ?_
  obtain ⟨δ, hδ, hδ'⟩ := hγ t ht
  obtain ⟨η, hη, hη'⟩ := exists_forall_joined hr hN (γ t)
  refine ⟨min δ (η / (|v| + 1)), lt_min hδ (by positivity), fun s hs hsδ hl hr' => ?_⟩
  have hsη := (lt_div_iff₀ (by positivity : (0 : ℝ) < |v| + 1)).1
    (hsδ.trans_le (min_le_right _ _))
  have hsδ' : s < δ := hsδ.trans_le (min_le_left _ _)
  have hmem : ∀ u, |u - t| = s → u ∈ I → u ∈ I ∩ Metric.ball t δ := fun u hu hu' =>
    ⟨hu', by rw [Metric.mem_ball, Real.dist_eq, hu]; exact hsδ'⟩
  have ht' : t ∈ I ∩ Metric.ball t δ := ⟨ht, Metric.mem_ball_self hδ⟩
  have hm₁ := hmem (t - s) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs]) hl
  have hm₂ := hmem (t + s) (by rw [add_sub_cancel_left, abs_of_pos hs]) hr'
  have d₁ : dist (γ t) (γ (t - s)) = v * s := by
    rw [hδ' t ht' _ hm₁, sub_sub_cancel, abs_of_pos hs]
  have d₂ : dist (γ t) (γ (t + s)) = v * s := by
    rw [hδ' t ht' _ hm₂, show t - (t + s) = -s by ring, abs_neg, abs_of_pos hs]
  have hvs : v * s < η := by nlinarith [le_abs_self v]
  refine height_add_height_le hr hN hc (hη' _ (d₁.trans_lt hvs)) (hη' _ (d₂.trans_lt hvs)) d₁ d₂ ?_
  rw [hδ' _ hm₁ _ hm₂, show t - s - (t + s) = -(2 * s) by ring, abs_neg, abs_of_pos (by positivity)]
  ring

end Geometry.OrthoschemeCone
