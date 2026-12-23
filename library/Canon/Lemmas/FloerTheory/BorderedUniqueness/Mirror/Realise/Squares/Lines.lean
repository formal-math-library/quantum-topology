/-
Straight lines along the sides of glued squares.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Structure
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Straight lines of sides

At a point of four corners the side opposite to a side continues it.  The sides met in this way
make a closed smooth curve, along which each side takes one unit of time.

## Main definitions

* `FloerTheory.BorderedUniqueness.SquareGluing.straight`: the continuation of a side.
* `FloerTheory.BorderedUniqueness.SquareGluing.line`: the curve of a side.
* `FloerTheory.BorderedUniqueness.SquareGluing.circle`: the curve as a map of the circle.
* `FloerTheory.BorderedUniqueness.SquareGluing.IsStraightLine`: all its points of corners have four,
  and it crosses itself at none of them.

## Main results

* `FloerTheory.BorderedUniqueness.SquareGluing.isSmoothEmbedding_circle`: the curve is an embedded
  circle.
* `FloerTheory.BorderedUniqueness.SquareGluing.velocity_circle_transverse`: two curves at a point of
  four corners along neighbouring sides are transverse.
-/

noncomputable section

open Set Metric Complex Topology Filter
open scoped Real Manifold ContDiff

namespace FloerTheory.BorderedUniqueness

namespace SquareGluing

variable {Q : Type} (S : SquareGluing Q)

/-- The side opposite at the end of a side. -/
def straight : Equiv.Perm (Q × ZMod 4) :=
  (Function.Involutive.toPerm S.pair S.pair_pair).trans (S.rot.trans S.rot)

theorem straight_apply (s : Q × ZMod 4) : S.straight s = S.rot (S.rot (S.pair s)) :=
  rfl

/-- The curve of a side. -/
def line (s : Q × ZMod 4) (t : ℝ) : S.Space :=
  S.pt (S.side ((S.straight ^ ⌊t⌋) s) ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)

/-- All points of corners of the curve have four corners, and it crosses itself at none of
them. -/
structure IsStraightLine (s : Q × ZMod 4) : Prop where
  /-- Four corners are at each of the points. -/
  order_eq : ∀ n : ℤ, S.order ((S.straight ^ n) s) = 4
  /-- The next side at such a point is not on the curve. -/
  rot_ne : ∀ n n' : ℤ, (S.straight ^ n') s ≠ S.rot ((S.straight ^ n) s)

theorem straight_zpow_succ (s : Q × ZMod 4) (n : ℤ) :
    (S.straight ^ (n + 1)) s = S.straight ((S.straight ^ n) s) := by
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]

/-- The end of a side and the start of its continuation are one point. -/
theorem pt_side_one_straight (s : Q × ZMod 4) :
    S.pt (S.side s ⟨1, right_mem_Icc.2 zero_le_one⟩) = S.pt (S.vert (S.straight s)) := by
  rw [show S.side s ⟨1, right_mem_Icc.2 zero_le_one⟩ = S.vert (s.1, s.2 + 1) from
    S.point_ext rfl (sidePoint_one s.2), S.pt_vert_eq]
  refine ⟨3, ?_⟩
  show (S.rot ^ (3 : ℤ)) (s.1, s.2 + 1) = S.straight s
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, S.straight_apply, pow_succ,
    Equiv.Perm.mul_apply, pow_succ, pow_one, Equiv.Perm.mul_apply, S.rot_apply (s.1, s.2 + 1),
    add_sub_cancel_right]

/-- The curve on the time of one side, ends included. -/
theorem line_eq {s : Q × ZMod 4} {t : ℝ} (n : ℤ) (h : t - n ∈ Icc (0 : ℝ) 1) :
    S.line s t = S.pt (S.side ((S.straight ^ n) s) ⟨t - n, h⟩) := by
  rcases h.2.eq_or_lt with h1 | h1
  · have ht : t = ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    subst ht
    simp only [line, Int.floor_intCast, Int.fract_intCast]
    rw [S.straight_zpow_succ]
    refine ((S.pt_side_one_straight ((S.straight ^ n) s)).symm).trans ?_
    refine congrArg S.pt (congrArg (S.side _) (Subtype.ext ?_))
    push_cast
    ring
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith⟩
    simp only [line, hfl]
    refine congrArg S.pt (congrArg (S.side _) (Subtype.ext ?_))
    show Int.fract t = t - n
    rw [Int.fract, hfl]

theorem line_intCast (s : Q × ZMod 4) (n : ℤ) :
    S.line s n = S.pt (S.vert ((S.straight ^ n) s)) := by
  rw [S.line_eq n (by simp)]
  exact congrArg S.pt (congrArg (S.side _) (Subtype.ext (sub_self _)))

/-- The points of the curve are those of its sides. -/
theorem mem_range_line {s : Q × ZMod 4} {x : S.Space} :
    x ∈ range (S.line s) ↔ ∃ (n : ℤ) (t : Icc (0 : ℝ) 1),
      x = S.pt (S.side ((S.straight ^ n) s) t) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⌊t⌋, _, rfl⟩
  · rintro ⟨n, t, rfl⟩
    refine ⟨n + t, ?_⟩
    rw [S.line_eq n (by simpa only [add_sub_cancel_left] using t.2)]
    exact congrArg S.pt (congrArg (S.side _) (Subtype.ext (add_sub_cancel_left _ _)))

variable [Finite Q]

/-- The number of sides of the curve. -/
def length (s : Q × ZMod 4) : ℕ :=
  Function.minimalPeriod S.straight s

theorem length_pos (s : Q × ZMod 4) : 0 < S.length s :=
  Function.minimalPeriod_pos_of_mem_periodicPts (S.straight.injective.mem_periodicPts s)

omit [Finite Q] in
/-- Steps along the curve agree exactly when they differ by whole turns. -/
theorem straight_zpow_eq_iff (s : Q × ZMod 4) (n n' : ℤ) :
    (S.straight ^ n) s = (S.straight ^ n') s ↔ (S.length s : ℤ) ∣ n - n' := by
  have h : ∀ k : ℤ, (S.straight ^ k) s = s ↔ (S.length s : ℤ) ∣ k := fun k => by
    have := MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := S.straight) (b := s) (n := k)
    simpa only [Equiv.Perm.smul_def, length] using this
  rw [← h (n - n'), sub_eq_neg_add, zpow_add, zpow_neg, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_eq_iff_eq]

omit [Finite Q] in
theorem line_periodic (s : Q × ZMod 4) : Function.Periodic (S.line s) (S.length s) := fun t => by
  simp only [line, Int.floor_add_natCast, Int.fract_add_natCast]
  rw [(S.straight_zpow_eq_iff s (⌊t⌋ + S.length s) ⌊t⌋).2 (by simp)]

omit [Finite Q] in
/-- The branch at a point of four corners is a quarter turn. -/
theorem branch_four (i : ℕ) (w : ℂ) : branch 4 i w = I ^ i * w := by
  rw [branch]
  norm_num
  rw [show (i : ℂ) * ((π : ℂ) / 2) * I = (i : ℂ) * ((π : ℂ) / 2 * I) by ring, exp_nat_mul,
    exp_pi_div_two_mul_I]
  exact Or.inl rfl

omit [Finite Q] in
/-- In the chart at a point of four corners the curve is a straight segment. -/
theorem eventually_line_vert {s c : Q × ZMod 4} {n : ℤ} {j : ℕ} (hj : j < 4)
    (hc : S.order c = 4) (hs : (S.straight ^ n) s = S.rot^[j] c) {r : ℝ} (hr : 0 < r)
    {N : OpenPartialHomeomorph S.Space ℂ}
    (hN : N.source = S.pt '' (⋃ i, S.openDisc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r))
    (hNe : ∀ i, ∀ p ∈ S.disc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r,
      N (S.pt p) = S.vertFun c i p.2.1) :
    ∀ᶠ t : ℝ in 𝓝 (n : ℝ), S.line s t ∈ N.source ∧ N (S.line s t) = I ^ j * (t - n : ℝ) := by
  have key : ∀ (i : Fin (S.order c)) (u : Icc (0 : ℝ) 1), (u : ℝ) < r →
      S.pt (S.side (S.cornerAt c i) u) ∈ N.source ∧
        N (S.pt (S.side (S.cornerAt c i) u)) = I ^ (i : ℕ) * (u : ℝ) := by
    intro i u hu
    have hd : S.side (S.cornerAt c i) u ∈
        S.openDisc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) r := by
      refine ⟨rfl, ?_⟩
      rw [← norm_cornerCoord, S.side_coe, cornerCoord_sidePoint, norm_real, Real.norm_of_nonneg u.2.1]
      exact hu
    refine ⟨hN ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨i, hd⟩), ?_⟩
    rw [hNe i _ (S.openDisc_subset_disc _ _ _ hd), vertFun, S.side_coe, cornerCoord_sidePoint,
      show branch (S.order c) i ((u : ℝ) : ℂ) = branch 4 i ((u : ℝ) : ℂ) by simp [hc],
      branch_four]
  have hδ : 0 < min r 1 := lt_min hr one_pos
  filter_upwards [Ioo_mem_nhds (sub_lt_self (n : ℝ) hδ) (lt_add_of_pos_right (n : ℝ) hδ)] with t ht
  have h1 := min_le_left r 1
  have h2 := min_le_right r 1
  rcases le_or_gt (n : ℝ) t with hle | hlt
  · have hu : t - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rw [S.line_eq n hu, hs]
    exact key ⟨j, hc.symm ▸ hj⟩ ⟨t - n, hu⟩ (by simp only; linarith [ht.2])
  · have hu : t - ((n - 1 : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
      push_cast
      exact ⟨by linarith [ht.1], by linarith⟩
    rw [S.line_eq (n - 1) hu, ← S.pt_side_pair]
    set a := (S.straight ^ (n - 1)) s with ha
    set u : Icc (0 : ℝ) 1 := ⟨t - ((n - 1 : ℤ) : ℝ), hu⟩
    have hp : S.pair a = S.cornerAt c ⟨(j + 2) % 4, hc.symm ▸ Nat.mod_lt _ (by norm_num)⟩ := by
      apply S.rot.injective
      apply S.rot.injective
      have e1 : S.rot (S.rot (S.pair a)) = S.rot^[j] c := by
        rw [← S.straight_apply, ha, ← S.straight_zpow_succ, sub_add_cancel, hs]
      have e2 : S.rot (S.rot (S.rot^[(j + 2) % 4] c)) = S.rot^[j] c := by
        rw [← Function.iterate_succ_apply' S.rot, ← Function.iterate_succ_apply' S.rot,
          ← S.iterate_mod_order c, hc, show ((j + 2) % 4).succ.succ % 4 = j by omega]
      exact e1.trans e2.symm
    have hf : ((flipTime u : Icc (0 : ℝ) 1) : ℝ) = n - t := by
      show 1 - (t - ((n - 1 : ℤ) : ℝ)) = n - t
      push_cast
      ring
    rw [hp]
    obtain ⟨k1, k2⟩ := key ⟨(j + 2) % 4, hc.symm ▸ Nat.mod_lt _ (by norm_num)⟩ (flipTime u)
      (by rw [hf]; linarith [ht.1])
    refine ⟨k1, k2.trans ?_⟩
    rw [hf, show I ^ ((j + 2) % 4) = -(I ^ j) by
      rw [← I_pow_eq_pow_mod, pow_add, I_sq, mul_neg, mul_one]]
    push_cast
    ring

/-- Near each time the curve is a straight segment in an adapted chart. -/
theorem exists_line_chart {s : Q × ZMod 4} (hs : S.IsStraightLine s) (t₀ : ℝ) :
    ∃ (N : OpenPartialHomeomorph S.Space ℂ) (a : ℂ), S.IsAdapted N ∧ a ≠ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 t₀, S.line s t ∈ N.source ∧ N (S.line s t) = a * (t - t₀ : ℝ) := by
  by_cases h0 : Int.fract t₀ = 0
  · have ht : t₀ = ⌊t₀⌋ := by
      rw [Int.fract, sub_eq_zero] at h0
      exact h0
    set c := (S.straight ^ ⌊t₀⌋) s
    obtain ⟨N, hN, hsrc, -, hNe⟩ := S.exists_vert_chart c (r := 1 / 4) (by norm_num) (by norm_num)
    refine ⟨N, 1, hN, one_ne_zero, ?_⟩
    rw [ht]
    simpa using S.eventually_line_vert (j := 0) (by norm_num) (hs.order_eq _) rfl
      (by norm_num : (0 : ℝ) < 1 / 4) hsrc hNe
  · set τ := Int.fract t₀ with hτ
    set n := ⌊t₀⌋
    set a := (S.straight ^ n) s
    have hpos : 0 < τ := (Int.fract_nonneg t₀).lt_of_ne' h0
    have hlt : τ < 1 := Int.fract_lt_one t₀
    set r := min τ (1 - τ) / 3 with hrdef
    have hr : 0 < r := by have := lt_min hpos (sub_pos.2 hlt); linarith
    have hr1 : 2 * r < τ := by linarith [min_le_left τ (1 - τ)]
    have hr2 : 2 * r < 1 - τ := by linarith [min_le_right τ (1 - τ)]
    obtain ⟨N, hN, hsrc, -, hNe⟩ := S.exists_side_chart a hr hr1 hr2
    refine ⟨N, 1, hN, one_ne_zero, ?_⟩
    filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hr) (lt_add_of_pos_right t₀ hr)] with t ht
    have hn : t₀ - n = τ := rfl
    have hu : t - n ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [S.line_eq n hu]
    have hd : S.side a ⟨t - n, hu⟩ ∈ S.openDisc (S.sideSquare a false).1
        (sidePoint (S.sideSquare a false).2 (sideTime τ false)) r := by
      refine ⟨rfl, ?_⟩
      rw [← norm_cornerCoord_sub (S.sideSquare a false).2]
      simp only [S.side_coe, sideSquare, sideTime, cond_false, cornerCoord_sidePoint]
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hsrc ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨false, hd⟩), ?_⟩
    rw [hNe false _ (S.openDisc_subset_disc _ _ _ hd), sideFun, S.side_coe]
    simp only [sideSquare, sideTime, cond_false, cornerCoord_sidePoint]
    rw [← hn]
    push_cast
    ring

/-- The line is a smooth curve. -/
theorem contMDiff_line {s : Q × ZMod 4} (hs : S.IsStraightLine s) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (S.line s) := fun t₀ => by
  obtain ⟨N, a, hN, -, hev⟩ := S.exists_line_chart hs t₀
  have hat : N ∈ atlas ℂ S.Space := mem_atlas_iff.2 hN
  have hmax : N ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S.Space :=
    IsManifold.subset_maximalAtlas hat
  obtain ⟨h1, h2⟩ := hev.self_of_nhds
  have hl : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => a * (t - t₀ : ℝ)) t₀ :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff t₀
  have hsymm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ N.symm (a * (t₀ - t₀ : ℝ)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hmax (h2 ▸ N.map_source h1)
  refine (hsymm.comp t₀ hl).congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  show S.line s t = N.symm (a * (t - t₀ : ℝ))
  rw [← ht.2, N.left_inv ht.1]

/-- An adapted chart read in another has a derivative that is not zero. -/
theorem IsAdapted.hasDerivAt_change {N e : OpenPartialHomeomorph S.Space ℂ} (hN : S.IsAdapted N)
    (he : S.IsAdapted e) {x : S.Space} (hx : x ∈ N.source) (hx' : x ∈ e.source) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (e ∘ N.symm) d (N x) := by
  set T := N.symm.trans e
  have hs : N x ∈ T.source := ⟨N.map_source hx, by
    show N.symm (N x) ∈ e.source
    rwa [N.left_inv hx]⟩
  have h1 := ((differentiableOn_change hN he).differentiableAt (T.open_source.mem_nhds hs)).hasDerivAt
  have ht : T (N x) ∈ (e.symm.trans N).source := by
    have := T.map_source hs
    simpa [T] using this
  have h2 := ((differentiableOn_change he hN).differentiableAt
    ((e.symm.trans N).open_source.mem_nhds ht)).hasDerivAt
  refine ⟨_, fun h0 => ?_, h1⟩
  rw [h0] at h1
  have hc := h2.comp (N x) h1
  have hid : HasDerivAt (fun w => (N ∘ e.symm) ((e ∘ N.symm) w)) 1 (N x) := by
    refine (hasDerivAt_id (N x)).congr_of_eventuallyEq ?_
    filter_upwards [T.open_source.mem_nhds hs] with w hw
    show N (e.symm (e (N.symm w))) = w
    have h' : N.symm w ∈ e.source := hw.2
    have h'' : w ∈ N.target := hw.1
    rw [e.left_inv h', N.right_inv h'']
  exact one_ne_zero ((hid.unique hc).trans (mul_zero _))

/-- The curve read in a chart where it is a straight segment. -/
theorem hasDerivAt_chart_line {s : Q × ZMod 4} {t₀ : ℝ} {a : ℂ}
    {N : OpenPartialHomeomorph S.Space ℂ} (hN : S.IsAdapted N)
    (h : ∀ᶠ t : ℝ in 𝓝 t₀, S.line s t ∈ N.source ∧ N (S.line s t) = a * (t - t₀ : ℝ)) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (chartAt ℂ (S.line s t₀) ∘ N.symm) d 0 ∧
      HasDerivAt (fun t => chartAt ℂ (S.line s t₀) (S.line s t)) (d * a) t₀ := by
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  rw [sub_self, ofReal_zero, mul_zero] at h2
  obtain ⟨d, hd0, hd⟩ := hN.hasDerivAt_change (S := S)
    (mem_atlas_iff.1 (chart_mem_atlas ℂ (S.line s t₀))) h1 (mem_chart_source ℂ _)
  rw [h2] at hd
  refine ⟨d, hd0, hd, ?_⟩
  have hl : HasDerivAt (fun t : ℝ => a * (t - t₀ : ℝ)) a t₀ := by
    have := ((hasDerivAt_id t₀).sub_const t₀).ofReal_comp.const_mul a
    simpa using this
  have hd' : HasDerivAt (chartAt ℂ (S.line s t₀) ∘ N.symm) d (a * (t₀ - t₀ : ℝ)) := by
    simpa using hd
  refine (hd'.comp t₀ hl).congr_of_eventuallyEq ?_
  filter_upwards [h] with t ht
  show _ = chartAt ℂ (S.line s t₀) (N.symm (a * (t - t₀ : ℝ)))
  rw [← ht.2, N.left_inv ht.1]

omit [Finite Q] in
/-- A curve whose derivative in the chart at its point is not zero has a differential that is not
zero. -/
theorem mfderiv_ne_zero_of_hasDerivAt {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] {γ : ℝ → M} {t₀ : ℝ} {v : ℂ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t₀)
    (h : HasDerivAt (fun t => chartAt ℂ (γ t₀) (γ t)) v t₀) (hv : v ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t₀ ≠ 0 := by
  intro h0
  have : IsManifold 𝓘(ℝ, ℂ) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (γ t₀)) (γ t₀) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => chartAt ℂ (γ t₀) (γ t)) t₀ = 0 := by
    have := mfderiv_comp t₀ he hγ
    rw [h0] at this
    exact this.trans (ContinuousLinearMap.comp_zero _)
  rw [mfderiv_eq_fderiv] at hc
  have := h.hasFDerivAt.fderiv
  rw [hc] at this
  have h1 : (0 : ℂ) = (1 : ℝ) • v := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) this
  exact hv (by simpa using h1.symm)

variable {S} in
/-- A straight line has no side together with that side backwards. -/
theorem IsStraightLine.pair_ne {s : Q × ZMod 4} (hs : S.IsStraightLine s) (n n' : ℤ) :
    (S.straight ^ n') s ≠ S.pair ((S.straight ^ n) s) := by
  intro h
  wlog hle : n' ≤ n generalizing n
  · refine this (n + (n' - n) * S.length s) ?_ ?_
    · rw [show (S.straight ^ (n + (n' - n) * S.length s)) s = (S.straight ^ n) s from
        (S.straight_zpow_eq_iff s _ _).2 (by simp)]
      exact h
    · have hL : (1 : ℤ) ≤ S.length s := by exact_mod_cast S.length_pos s
      nlinarith
  set f : ℤ → Q × ZMod 4 := fun k => (S.straight ^ k) s with hf
  have hJ : ∀ k, S.straight (S.pair (f (k + 1))) = S.pair (f k) := fun k => by
    have h4 : S.rot (S.rot (S.rot (S.rot (f (k + 1))))) = f (k + 1) := by
      have := Function.iterate_minimalPeriod (f := S.rot) (x := f (k + 1))
      rw [show Function.minimalPeriod S.rot (f (k + 1)) = 4 from hs.order_eq (k + 1)] at this
      exact this
    rw [S.straight_apply, S.pair_pair]
    have e : f (k + 1) = S.rot (S.rot (S.pair (f k))) := S.straight_zpow_succ s k
    have h4' : S.rot (S.rot (S.rot (S.rot (S.rot (S.rot (S.pair (f k))))))) =
        S.rot (S.rot (S.pair (f k))) := e ▸ h4
    rw [e]
    exact S.rot.injective (S.rot.injective h4')
  have hstep : ∀ j : ℕ, f (n' + j) = S.pair (f (n - j)) := by
    intro j
    induction j with
    | zero => simpa [hf] using h
    | succ j ih =>
      have e1 : f (n' + ((j + 1 : ℕ) : ℤ)) = S.straight (f (n' + j)) := by
        rw [hf, ← S.straight_zpow_succ]
        push_cast
        ring_nf
      have e2 := hJ (n - ((j + 1 : ℕ) : ℤ))
      rw [show n - ((j + 1 : ℕ) : ℤ) + 1 = n - j by push_cast; ring] at e2
      rw [e1, ih, e2]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, n' + j = n - j ∨ n' + j = n - j + 1 :=
    ⟨((n - n' + 1) / 2).toNat, by omega⟩
  have e := hstep j
  rcases hj with hj | hj
  · rw [← hj] at e
    exact S.pair_ne _ e.symm
  · rw [hj] at e
    have e' : f (n - j + 1) = S.rot (S.rot (S.pair (f (n - j)))) := S.straight_zpow_succ s _
    rw [e'] at e
    have h4 : S.order (S.rot (S.rot (S.pair (f (n - j))))) = 4 := e' ▸ hs.order_eq _
    have h2 : Function.IsPeriodicPt S.rot 2 (S.rot (S.rot (S.pair (f (n - j))))) := by
      show S.rot (S.rot _) = _
      rw [e, e]
    have := Function.IsPeriodicPt.minimalPeriod_le (by norm_num) h2
    rw [show Function.minimalPeriod S.rot _ = 4 from h4] at this
    omega

/-- The curve takes equal values only at times that differ by whole turns. -/
theorem line_eq_line {s : Q × ZMod 4} (hs : S.IsStraightLine s) {t u : ℝ}
    (h : S.line s t = S.line s u) : ∃ k : ℤ, t - u = k * S.length s := by
  set f : ℤ → Q × ZMod 4 := fun k => (S.straight ^ k) s with hf
  suffices ht : Int.fract t = Int.fract u ∧ f ⌊t⌋ = f ⌊u⌋ by
    obtain ⟨k, hk⟩ := (S.straight_zpow_eq_iff s _ _).1 ht.2
    refine ⟨k, ?_⟩
    have hk' : (⌊t⌋ : ℝ) - ⌊u⌋ = S.length s * k := by exact_mod_cast hk
    have h1 := ht.1
    simp only [Int.fract] at h1
    linarith
  simp only [line] at h
  set a : Icc (0 : ℝ) 1 := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  set b : Icc (0 : ℝ) 1 := ⟨Int.fract u, Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
  · have ha : S.side (f ⌊t⌋) a = S.vert (f ⌊t⌋) := congrArg (S.side _) (Subtype.ext h0.symm)
    rw [show (S.straight ^ ⌊t⌋) s = f ⌊t⌋ from rfl, ha] at h
    obtain ⟨c', hc', hb⟩ := S.pt_eq_pt_vert.1 h
    rcases (Int.fract_nonneg u).eq_or_lt with h0' | h0'
    · refine ⟨h0.symm.trans h0', ?_⟩
      have hb' : S.side (f ⌊u⌋) b = S.vert (f ⌊u⌋) := congrArg (S.side _) (Subtype.ext h0'.symm)
      obtain rfl : f ⌊u⌋ = c' := S.vert_injective (hb'.symm.trans hb)
      obtain ⟨i, hi, hic⟩ := S.exists_iterate_eq hc'
      rw [show S.order (f ⌊t⌋) = 4 from hs.order_eq _] at hi
      interval_cases i
      · exact hic
      · exact absurd hic.symm (hs.rot_ne _ _)
      · exfalso
        refine hs.pair_ne (⌊t⌋ - 1) ⌊u⌋ ?_
        have e : f ⌊t⌋ = S.rot (S.rot (S.pair (f (⌊t⌋ - 1)))) := by
          have := S.straight_zpow_succ s (⌊t⌋ - 1)
          rwa [sub_add_cancel] at this
        have h4 := Function.iterate_minimalPeriod (f := S.rot) (x := f ⌊t⌋)
        rw [show Function.minimalPeriod S.rot (f ⌊t⌋) = 4 from hs.order_eq _] at h4
        show f ⌊u⌋ = S.pair (f (⌊t⌋ - 1))
        rw [← hic]
        show S.rot (S.rot (f ⌊t⌋)) = _
        apply S.rot.injective
        apply S.rot.injective
        exact h4.trans e
      · refine absurd ?_ (hs.rot_ne ⌊u⌋ ⌊t⌋)
        have h4 := Function.iterate_minimalPeriod (f := S.rot) (x := f ⌊t⌋)
        rw [show Function.minimalPeriod S.rot (f ⌊t⌋) = 4 from hs.order_eq _] at h4
        show f ⌊t⌋ = S.rot (f ⌊u⌋)
        rw [← hic]
        exact h4.symm
    · exact absurd hb (S.side_ne_vert ⟨h0', Int.fract_lt_one u⟩)
  · rcases (S.pt_eq_pt_side ⟨h0, Int.fract_lt_one t⟩).1 h with e | e
    · obtain ⟨e1, e2⟩ := S.side_inj ⟨h0, Int.fract_lt_one t⟩ e
      exact ⟨congrArg Subtype.val e2.symm, e1.symm⟩
    · exact absurd (S.side_inj (flipTime_mem ⟨h0, Int.fract_lt_one t⟩) e).1 (hs.pair_ne _ _)

/-- The curve as a map of the circle; it runs forwards as the angle decreases. -/
def circle (s : Q × ZMod 4) : Circle → S.Space :=
  Manifold.circleDescent fun x => S.line s (-(S.length s / (2 * π)) * x)

omit [Finite Q] in
theorem periodic_circle_aux (s : Q × ZMod 4) :
    Function.Periodic (fun x => S.line s (-(S.length s / (2 * π)) * x)) (2 * π) := fun x => by
  show S.line s _ = S.line s _
  rw [show -(S.length s / (2 * π) : ℝ) * (x + 2 * π) =
    -(S.length s / (2 * π)) * x - (S.length s : ℝ) by field_simp; ring]
  exact (S.line_periodic s).sub_eq _

omit [Finite Q] in
theorem circle_exp (s : Q × ZMod 4) (x : ℝ) :
    S.circle s (Circle.exp x) = S.line s (-(S.length s / (2 * π)) * x) :=
  Manifold.circleDescent_exp (S.periodic_circle_aux s) x

theorem range_circle (s : Q × ZMod 4) : range (S.circle s) = range (S.line s) := by
  rw [circle, Manifold.range_circleDescent (S.periodic_circle_aux s)]
  refine subset_antisymm (range_subset_iff.2 fun _ => mem_range_self _) ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨-(2 * π) / S.length s * t, ?_⟩
  have h : (S.length s : ℝ) ≠ 0 := by exact_mod_cast (S.length_pos s).ne'
  show S.line s _ = _
  congr 1
  field_simp

/-- **The curve is an embedded circle.** -/
theorem isSmoothEmbedding_circle {s : Q × ZMod 4} (hs : S.IsStraightLine s) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (S.circle s) := by
  have hL : (S.length s : ℝ) ≠ 0 := by exact_mod_cast (S.length_pos s).ne'
  set k : ℝ := -(S.length s / (2 * π))
  have hk : k ≠ 0 := neg_ne_zero.2 (div_ne_zero hL (by positivity))
  have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => k * x) :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) ((S.contMDiff_line hs).comp hmul)
    (S.periodic_circle_aux s) (fun x => ?_) fun x y h => ?_
  · obtain ⟨N, a, hN, ha, hev⟩ := S.exists_line_chart hs (k * x)
    obtain ⟨d, hd0, -, hd⟩ := S.hasDerivAt_chart_line hN hev
    refine mfderiv_ne_zero_of_hasDerivAt (v := k • (d * a))
      (((S.contMDiff_line hs).comp hmul).mdifferentiableAt (by simp)) ?_
      (smul_ne_zero hk (mul_ne_zero hd0 ha))
    exact hd.scomp x (by simpa using (hasDerivAt_id x).const_mul k)
  · obtain ⟨i, hi⟩ := S.line_eq_line hs h
    refine ⟨-i, ?_⟩
    field_simp at hi
    push_cast
    linarith

/-- The velocity of the circle in a chart where the curve is straight. -/
theorem velocity_circle {s : Q × ZMod 4} {t₀ : ℝ} {a d : ℂ}
    (hd : HasDerivAt (fun t => chartAt ℂ (S.line s t₀) (S.line s t)) (d * a) t₀) {z : Circle}
    (hz : z = Circle.exp (-(2 * π) / S.length s * t₀)) :
    HeegaardFloer.velocity (S.circle s) z = (-(S.length s / (2 * π)) : ℝ) * (d * a) := by
  have hL : (S.length s : ℝ) ≠ 0 := by exact_mod_cast (S.length_pos s).ne'
  subst hz
  set k : ℝ := -(S.length s / (2 * π)) with hk
  set x₀ : ℝ := -(2 * π) / S.length s * t₀ with hx₀
  have hkx : k * x₀ = t₀ := by rw [hk, hx₀]; field_simp
  rw [HeegaardFloer.velocity, S.circle_exp, ← hk, hkx]
  have he : (fun θ : ℝ => chartAt ℂ (S.line s t₀) (S.circle s (Circle.exp x₀ * Circle.exp θ))) =
      fun θ => chartAt ℂ (S.line s t₀) (S.line s (k * θ + t₀)) := by
    funext θ
    rw [← Circle.exp_add, S.circle_exp, ← hk, mul_add, hkx, add_comm]
  rw [he]
  have hl : HasDerivAt (fun θ : ℝ => k * θ + t₀) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).add_const t₀
  have hd' : HasDerivAt (fun t => chartAt ℂ (S.line s t₀) (S.line s t)) (d * a) (k * 0 + t₀) := by
    simpa using hd
  exact ((hd'.scomp (0 : ℝ) hl).deriv).trans (real_smul)

/-- A time of each point of the circle. -/
theorem exists_circle_time (s : Q × ZMod 4) (z : Circle) :
    ∃ t : ℝ, z = Circle.exp (-(2 * π) / S.length s * t) ∧ S.circle s z = S.line s t := by
  have hL : (S.length s : ℝ) ≠ 0 := by exact_mod_cast (S.length_pos s).ne'
  refine ⟨-(S.length s / (2 * π)) * Complex.arg z, ?_, ?_⟩
  · conv_lhs => rw [← Circle.exp_arg z]
    congr 1
    field_simp
  · conv_lhs => rw [← Circle.exp_arg z]
    rw [S.circle_exp]

/-- The circle has no point where it stops. -/
theorem velocity_circle_ne_zero {s : Q × ZMod 4} (hs : S.IsStraightLine s) (z : Circle) :
    HeegaardFloer.velocity (S.circle s) z ≠ 0 := by
  obtain ⟨t, hz, -⟩ := S.exists_circle_time s z
  obtain ⟨N, a, hN, ha, hev⟩ := S.exists_line_chart hs t
  obtain ⟨d, hd0, -, hd⟩ := S.hasDerivAt_chart_line hN hev
  rw [S.velocity_circle hd hz]
  exact mul_ne_zero (ofReal_ne_zero.2 (neg_ne_zero.2 (div_ne_zero
    (by exact_mod_cast (S.length_pos s).ne') (by positivity)))) (mul_ne_zero hd0 ha)

/-- **Two circles through a point of four corners along neighbouring sides are transverse.** -/
theorem velocity_circle_transverse {s s' c : Q × ZMod 4} {n n' : ℤ} {j j' : ℕ} (hj : j < 4)
    (hj' : j' < 4) (hodd : (j + j') % 2 = 1) (hc : S.order c = 4)
    (hs : (S.straight ^ n) s = S.rot^[j] c) (hs' : (S.straight ^ n') s' = S.rot^[j'] c)
    {z z' : Circle} (hz : z = Circle.exp (-(2 * π) / S.length s * n))
    (hz' : z' = Circle.exp (-(2 * π) / S.length s' * n')) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (S.circle s) z) *
      HeegaardFloer.velocity (S.circle s') z').im ≠ 0 := by
  obtain ⟨N, hN, hsrc, -, hNe⟩ := S.exists_vert_chart c (r := 1 / 4) (by norm_num) (by norm_num)
  have hev := S.eventually_line_vert hj hc hs (by norm_num : (0 : ℝ) < 1 / 4) hsrc hNe
  have hev' := S.eventually_line_vert hj' hc hs' (by norm_num : (0 : ℝ) < 1 / 4) hsrc hNe
  obtain ⟨d, hd0, hdN, hd⟩ := S.hasDerivAt_chart_line hN hev
  obtain ⟨d', -, hdN', hd'⟩ := S.hasDerivAt_chart_line hN hev'
  have hx : S.line s' n' = S.line s n := by
    rw [S.line_intCast, S.line_intCast, hs, hs', S.pt_vert_eq]
    exact S.sameCycle_iterate c j' j
  rw [hx] at hdN'
  rw [hdN'.unique hdN] at hd'
  rw [S.velocity_circle hd hz, S.velocity_circle hd' hz']
  have hL : (S.length s : ℝ) ≠ 0 := by exact_mod_cast (S.length_pos s).ne'
  have hL' : (S.length s' : ℝ) ≠ 0 := by exact_mod_cast (S.length_pos s').ne'
  set k : ℝ := -(S.length s / (2 * π))
  set k' : ℝ := -(S.length s' / (2 * π))
  have e : (starRingEnd ℂ) ((k : ℂ) * (d * I ^ j)) * ((k' : ℂ) * (d * I ^ j')) =
      ((k * k' * normSq d : ℝ) : ℂ) * ((starRingEnd ℂ) (I ^ j) * I ^ j') := by
    simp only [map_mul, conj_ofReal, ofReal_mul, normSq_eq_conj_mul_self]
    ring
  rw [e, im_ofReal_mul]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (normSq_pos.2 hd0).ne') ?_
  · exact neg_ne_zero.2 (div_ne_zero hL (by positivity))
  · exact neg_ne_zero.2 (div_ne_zero hL' (by positivity))
  · interval_cases j <;> interval_cases j' <;> simp [I_pow_three] at hodd ⊢

end SquareGluing

end FloerTheory.BorderedUniqueness

end
