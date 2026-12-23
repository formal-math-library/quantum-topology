/-
Morse functions with a given side as their sublevel.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Glue
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion

/-!
# Ordered functions

A Morse function on a closed three-manifold with a pseudo-gradient is *ordered* when `0` is a
regular value and its low critical points are those where it is negative. Its sublevel is then a
splitting set; conversely every splitting set is such a sublevel, and near a point of its boundary
the function can be prescribed. Of two ordered functions with one sublevel the inside of the one and
the outside of the other fit together.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsOrdered`: ordered functions;
* `FurtherTheory.FloerNaturality.exists_isSplitting_eventuallyEq`: the cut near a point;
* `FurtherTheory.FloerNaturality.exists_isOrdered`: every splitting set is a sublevel;
* `FurtherTheory.FloerNaturality.IsOrdered.exists_inside_outside`: inside and outside fit together.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- The Morse function `f` with pseudo-gradient `X` is its own cut: `0` is a regular value and the
low critical points are those where `f` is negative. -/
structure IsOrdered (f : M → ℝ) (X : M → E3) : Prop where
  morse : IsMorseFunction (𝓡 3) f
  splitting : IsSplitting f X f

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
private theorem mdifferentiableAt {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x :=
  hu.mdifferentiableAt (by simp)

/-- The cut of a splitting may be changed near one of its zeros to any given function with the same
sides there. -/
theorem exists_isSplitting_eventuallyEq {f₀ : M → ℝ} {X : M → E3} {k : M → ℝ}
    (hs : IsSplitting f₀ X k) {κ : M → ℝ} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ) {w : M} (hκw : κ w = 0)
    (hreg : ¬IsCriticalPoint (𝓡 3) κ w) (hside : ∀ᶠ x in 𝓝 w, k x < 0 ↔ κ x < 0) {W : Set M}
    (hW : W ∈ 𝓝 w) :
    ∃ t, IsSplitting f₀ X t ∧ (∀ x, t x < 0 ↔ k x < 0) ∧ t =ᶠ[𝓝 w] κ ∧ ∀ x ∉ W, t =ᶠ[𝓝 x] k := by
  have hk := hs.cut.contMDiff
  have hXs := hs.pseudoGradient.contMDiff_field
  have hkw : k w = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · refine hreg (isCriticalPoint_of_nonneg (mdifferentiableAt hκ w) hκw ?_)
      filter_upwards [hside, hk.continuous.continuousAt.eventually (eventually_gt_nhds hlt)]
        with y h1 h2
      exact not_lt.1 fun h => (h1.2 h).asymm h2
    · exact (hside.self_of_nhds.1 hlt).ne hκw
  have hκX : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) κ w (X w) := by
    obtain ⟨u, hu⟩ : ∃ u : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) κ w u ≠ 0 := by
      by_contra! h
      exact hreg ⟨mdifferentiableAt hκ w, ContinuousLinearMap.ext h⟩
    exact differential_pos_of_neg (mdifferentiableAt hk w) (mdifferentiableAt hκ w) hkw hκw
      (hside.mono fun y hy h => (hy.1 h).le) hu (hs.cut.pos w hkw)
  -- near the point the given function has the same sides
  set O : Set M := {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) κ x (X x)} ∩
    {x | ∀ᶠ y in 𝓝 x, k y < 0 ↔ κ y < 0}
  have hO : IsOpen O := (isOpen_lt continuous_const (continuous_differential_apply hXs hκ)).inter
    isOpen_setOfPred_eventually_nhds
  have hOκ : ∀ x ∈ O, (k x < 0 ↔ κ x < 0) ∧ (k x = 0 ↔ κ x = 0) := fun x ⟨hx, hev⟩ => by
    refine ⟨hev.self_of_nhds, fun h0 => ?_, fun h0 => ?_⟩
    · refine le_antisymm (not_lt.1 fun hlt => ?_)
        (not_lt.1 fun hlt => (hev.self_of_nhds.2 hlt).ne h0)
      refine (hs.cut.pos x h0).ne' (DFunLike.congr_fun
        (isCriticalPoint_of_nonneg (mdifferentiableAt hk x) h0 ?_).2 (X x))
      filter_upwards [hev, hκ.continuous.continuousAt.eventually (eventually_gt_nhds hlt)]
        with y h1 h2
      exact not_lt.1 fun h => (h1.1 h).asymm h2
    · refine le_antisymm (not_lt.1 fun hlt => ?_)
        (not_lt.1 fun hlt => (hev.self_of_nhds.1 hlt).ne h0)
      refine (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) κ x (X x) from hx).ne' (DFunLike.congr_fun
        (isCriticalPoint_of_nonneg (mdifferentiableAt hκ x) h0 ?_).2 (X x))
      filter_upwards [hev, hk.continuous.continuousAt.eventually (eventually_gt_nhds hlt)]
        with y h1 h2
      exact not_lt.1 fun h => (h1.2 h).asymm h2
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (hO.inter isOpen_interior).isClosed_compl (isClosed_singleton (x := w))
    (disjoint_left.2 fun x hx hxw => hx (by
      rw [mem_singleton_iff.1 hxw]
      exact ⟨⟨hκX, hside⟩, mem_interior_iff_mem_nhds.2 hW⟩))
  have hout : ∀ x ∉ O ∩ interior W, ∀ᶠ y in 𝓝 x, ρ y = 0 := eventually_nhdsSet_iff_forall.1 hρ0
  set t : M → ℝ := fun z => k z + ρ z * (κ z - k z)
  have htk : ∀ x ∉ O ∩ interior W, t =ᶠ[𝓝 x] k := fun x hx =>
    (hout x hx).mono fun y hy => by simp [t, hy]
  have hneg : ∀ x, t x < 0 ↔ k x < 0 := fun x => by
    by_cases hx : x ∈ O ∩ interior W
    · obtain ⟨h1, h2⟩ := hOκ x hx.1
      have e : t x = (1 - ρ x) * k x + ρ x * κ x := by simp only [t]; ring
      rw [e]
      refine ⟨fun h => ?_, fun h =>
        convex_Iio (0 : ℝ) h (h1.1 h) (sub_nonneg.2 (hρI x).2) (hρI x).1 (by ring)⟩
      by_contra! h'
      exact h.not_ge (add_nonneg (mul_nonneg (sub_nonneg.2 (hρI x).2) h')
        (mul_nonneg (hρI x).1 (not_lt.1 fun h'' => (h1.2 h'').not_ge h')))
    · rw [(htk x hx).eq_of_nhds]
  have hzero : ∀ x, t x = 0 → k x = 0 := fun x h => by
    by_cases hx : x ∈ O ∩ interior W
    · obtain ⟨h1, h2⟩ := hOκ x hx.1
      have e : t x = (1 - ρ x) * k x + ρ x * κ x := by simp only [t]; ring
      refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ((hneg x).2 hlt).ne h)
      have h3 : 0 < κ x := lt_of_le_of_ne (not_lt.1 fun h' => (h1.2 h').asymm hlt)
        fun h' => hlt.ne' (h2.2 h'.symm)
      have h4 : 0 < (1 - ρ x) * k x + ρ x * κ x :=
        convex_Ioi (0 : ℝ) hlt h3 (sub_nonneg.2 (hρI x).2) (hρI x).1 (by ring)
      exact h4.ne' (e.symm.trans h)
    · rw [← (htk x hx).eq_of_nhds, h]
  refine ⟨t, ⟨hs.pseudoGradient, ⟨hk.add (ρ.contMDiff.mul (hκ.sub hk)), fun x hx => ?_⟩,
    fun p hp => (hneg p).trans (hs.neg_iff p hp)⟩, hneg, ?_, fun x hx =>
      htk x fun h => hx (interior_subset h.2)⟩
  · have hx' := hzero x hx
    by_cases hxO : x ∈ O ∩ interior W
    · refine differential_combo_pos (mdifferentiableAt ρ.contMDiff x) (mdifferentiableAt hk x)
        (mdifferentiableAt hκ x) (hρI x) ?_ (hs.cut.pos x hx') hxO.1.1
      rw [hx', (hOκ x hxO.1).2.1 hx', sub_self, mul_zero]
    · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) t x = _ from (htk x hxO).mfderiv_eq]
      exact hs.cut.pos x hx'
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hρ1 w rfl] with y h
    simp [t, h]

omit [T2Space M] in
/-- **The cut of a splitting is an ordered function near its zeros.** -/
theorem exists_isOrdered_eventuallyEq {f₀ : M → ℝ} (hf₀ : IsMorseFunction (𝓡 3) f₀) {X : M → E3}
    {k : M → ℝ} (hs : IsSplitting f₀ X k) :
    ∃ f, IsOrdered f X ∧ (∀ x, f x < 0 ↔ k x < 0) ∧ ∀ x, k x = 0 → f =ᶠ[𝓝 x] k := by
  have hk := hs.cut.contMDiff
  have hXs := hs.pseudoGradient.contMDiff_field
  have hposf : ∀ x, k x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x (X x) := fun x hx =>
    hs.pseudoGradient.pos x fun hc =>
      hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero x hc) hx
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf₀.1.continuous.abs.add hk.continuous.abs).continuousOn
  have hC' : ∀ x, |f₀ x| + |k x| ≤ C := fun x => (le_abs_self _).trans (hC x trivial)
  have hmorse : ∀ c : ℝ, IsMorseFunction (𝓡 3) fun x => c + f₀ x := fun c =>
    ⟨contMDiff_const.add hf₀.1, fun p hp => by
      simpa using isNondegenerateCriticalPoint_affine
        (hf₀.2 p ((isCriticalPoint_const_add_iff hf₀.1 c p).1 hp)) c one_ne_zero⟩
  have hdc : ∀ (c : ℝ) x, differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => c + f₀ z) x =
      differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x := fun c x =>
    (((hasMFDerivAt_const c x).add (mdifferentiableAt hf₀.1 x).hasMFDerivAt).congr_mfderiv
      (zero_add _)).mfderiv
  obtain ⟨f, hf, -, -, hft, -, htri, hseg⟩ := exists_glued (hmorse (-(C + 1))) (hmorse (C + 1))
    hk hk hXs (fun x hx => ⟨hs.cut.pos x hx, hs.cut.pos x hx, by rw [hdc]; exact hposf x hx, by
      rw [hdc]; exact hposf x hx⟩) (fun x hx => Eventually.of_forall fun y =>
        ⟨fun _ => by linarith [hC' y, le_abs_self (f₀ y), neg_abs_le (k y), abs_nonneg (f₀ y)],
          fun _ => by linarith [hC' y, neg_abs_le (f₀ y), le_abs_self (k y), abs_nonneg (f₀ y)]⟩)
    isClosed_empty (fun x hx => absurd hx (notMem_empty x))
  have hsf : ∀ x, (k x < 0 → f x < 0) ∧ (k x = 0 → f x = 0) ∧ (0 < k x → 0 < f x) := fun x => by
    refine ⟨fun h => ?_, fun h => (hft x h).eq_of_nhds.trans h, fun h => ?_⟩
    · exact (convex_Iio (0 : ℝ)).segment_subset h (show -(C + 1) + f₀ x < 0 by
        linarith [hC' x, le_abs_self (f₀ x), abs_nonneg (k x)]) ((hseg x).1 h.le)
    · exact (convex_Ioi (0 : ℝ)).segment_subset h (show 0 < C + 1 + f₀ x by
        linarith [hC' x, neg_abs_le (f₀ x), abs_nonneg (k x)]) ((hseg x).2 h.le)
  have hneg : ∀ x, f x < 0 ↔ k x < 0 := fun x => ⟨fun h => by
    by_contra! h'
    rcases h'.eq_or_lt with h' | h'
    · exact h.ne ((hsf x).2.1 h'.symm)
    · exact h.asymm ((hsf x).2.2 h'), (hsf x).1⟩
  have hzero : ∀ x, f x = 0 → k x = 0 := fun x h => by
    rcases lt_trichotomy (k x) 0 with h' | h' | h'
    · exact absurd h ((hsf x).1 h').ne
    · exact h'
    · exact absurd h ((hsf x).2.2 h').ne'
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ c : ℝ, f =ᶠ[𝓝 p] fun z => c + f₀ z :=
      fun p hp => by
    rcases htri p with ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact absurd (DFunLike.congr_fun hp.2 (X p)) h.ne'
  have hcrit' : ∀ p, IsCriticalPoint (𝓡 3) f p → IsCriticalPoint (𝓡 3) f₀ p := fun p hp => by
    obtain ⟨c, hc⟩ := hcrit p hp
    exact (isCriticalPoint_const_add_iff hf₀.1 c p).1
      ((isCriticalPoint_iff_of_eventuallyEq hc).1 hp)
  refine ⟨f, ⟨hf, ⟨hXs, fun p hp => hs.pseudoGradient.eq_zero p (hcrit' p hp), fun x hx => ?_⟩,
    ⟨hf.1, fun x hx => ?_⟩, fun p hp => ?_⟩, hneg, hft⟩
  · have key : ∀ c : ℝ, f =ᶠ[𝓝 x] (fun z => c + f₀ z) → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) :=
      fun c hc => by
        rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f x = differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x from
          hc.mfderiv_eq.trans (hdc c x)]
        refine hs.pseudoGradient.pos x fun h => hx ?_
        exact (isCriticalPoint_iff_of_eventuallyEq hc).2
          ((isCriticalPoint_const_add_iff hf₀.1 c x).2 h)
    rcases htri x with ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact key _ h
    · exact key _ h
    · exact h
  · have hx' := hzero x hx
    rcases htri x with ⟨h, -⟩ | ⟨h, -⟩ | h
    · exact absurd hx' h.ne
    · exact absurd hx' h.ne'
    · exact h
  · obtain ⟨c, hc⟩ := hcrit p hp
    rw [hneg, hs.neg_iff p (hcrit' p hp), isLowCritical_iff_of_eventuallyEq hc,
      isLowCritical_const_add_iff hf₀.1]

/-- **Every splitting set is the sublevel of an ordered function**, which near a point of its
boundary is any given function with this sublevel there. -/
theorem exists_isOrdered {f₀ : M → ℝ} (hf₀ : IsMorseFunction (𝓡 3) f₀) {X : M → E3} {k : M → ℝ}
    (hs : IsSplitting f₀ X k) {κ : M → ℝ} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ) {w : M}
    (hκw : κ w = 0) (hreg : ¬IsCriticalPoint (𝓡 3) κ w)
    (hside : ∀ᶠ x in 𝓝 w, k x < 0 ↔ κ x < 0) :
    ∃ f, IsOrdered f X ∧ (∀ x, f x < 0 ↔ k x < 0) ∧ f =ᶠ[𝓝 w] κ := by
  obtain ⟨t, ht, htk, htw, -⟩ := exists_isSplitting_eventuallyEq hs hκ hκw hreg hside univ_mem
  obtain ⟨f, hf, hft, hfe⟩ := exists_isOrdered_eventuallyEq hf₀ ht
  exact ⟨f, hf, fun x => (hft x).trans (htk x), (hfe w (htw.eq_of_nhds.trans hκw)).trans htw⟩

/-- A function which vanishes on the level of a cut and increases along the field there is below a
small multiple of the cut just below the level. -/
theorem exists_le_mul {X : M → E3}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) {k f : M → ℝ}
    (hk : IsFlowCut X k) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfk : ∀ x, k x = 0 → f x = 0 ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x)) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ x, k x = 0 → ∀ᶠ y in 𝓝 x, k y ≤ 0 → f y ≤ c * k y := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hfc := continuous_differential_apply hX hf
  have hkc := continuous_differential_apply hX hk.contMDiff
  obtain ⟨m, hm, hmk⟩ := (isClosed_eq hk.contMDiff.continuous continuous_const).isCompact
    |>.exists_forall_le' hfc.continuousOn fun x (hx : k x = 0) => (hfk x hx).2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hkc.continuousOn
  set c : ℝ := min 1 (m / (2 * (|C| + 1)))
  have hc : 0 < c := lt_min one_pos (by positivity)
  set u : M → ℝ := fun x => f x - c * k x
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hf.sub (contMDiff_const.mul hk.contMDiff)
  have hux : ∀ x, differential (𝓡 3) 𝓘(ℝ, ℝ) u x (X x) = differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) -
      c * differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) := fun x => by
    refine hφ.differential_eq_of_hasDerivAt hu ?_
    have h1 := hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x 0
    have h2 := hφ.hasDerivAt_comp (hk.contMDiff.mdifferentiable (by simp)) x 0
    rw [hφ.map_zero] at h1 h2
    exact h1.sub (h2.const_mul c)
  have hpos : ∀ x, k x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u x (X x) := fun x hx => by
    have h1 := hmk x hx
    have h2 := (le_abs_self _).trans (hC x trivial)
    have h3 : c * (|C| + 1) ≤ m / 2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    have h4 : c * differential (𝓡 3) 𝓘(ℝ, ℝ) k x (X x) ≤ c * (|C| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) hc.le
    rw [hux]
    linarith
  refine ⟨c, hc, min_le_left _ _, fun x hx => ?_⟩
  have hxc : x ∈ IsFlowCut.crossed φ k := ⟨0, by rwa [hφ.map_zero]⟩
  have hT0 : IsFlowCut.crossTime φ k x = 0 := hk.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero])
  obtain ⟨hcn, hTc⟩ := hk.contMDiffAt_crossTime hφ hxc
  have hev : ∀ᶠ p : ℝ × M in 𝓝 ((0 : ℝ), x), 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u (φ p.1 p.2)
      (X (φ p.1 p.2)) := by
    refine ((continuous_differential_apply hX hu).comp hφ.continuous).continuousAt.eventually
      (eventually_gt_nhds ?_)
    show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u (φ 0 x) (X (φ 0 x))
    rw [hφ.map_zero]
    exact hpos x hx
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hδa⟩ := Metric.eventually_nhds_iff.1 hpa
  filter_upwards [hcn, hpb, hTc.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)]
    with y hyc hyb hyT hy0
  rw [Real.dist_eq, hT0, sub_zero] at hyT
  set T := IsFlowCut.crossTime φ k y
  have hT : T ≤ 0 := not_lt.1 fun h => ((hk.pos_iff hφ hyc).2 h).not_ge hy0
  have h0 : k (φ (-T) y) = 0 := IsFlowCut.apply_crossTime hyc
  have hder : ∀ s, HasDerivAt (fun s => u (φ s y)) _ s :=
    hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) y
  have hmono : MonotoneOn (fun s => u (φ s y)) (Icc 0 (-T)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hder s).deriv]
    refine (hab (hδa ?_) hyb).le
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    rw [abs_of_nonpos hT] at hyT
    exact hs.2.trans hyT
  have := hmono (left_mem_Icc.2 (neg_nonneg.2 hT)) (right_mem_Icc.2 (neg_nonneg.2 hT))
    (neg_nonneg.2 hT)
  simp only [hφ.map_zero, u, h0, (hfk _ h0).1, mul_zero, sub_zero] at this
  linarith

/-- **Inside and outside fit together.** Two ordered functions with one sublevel which agree near
`w` are glued to a Morse function with this splitting set, which is the first one near a closed set
in the sublevel and `w`, and the second one near a closed set outside it and `w`. -/
theorem IsOrdered.exists_inside_outside {f₀ f₁ : M → ℝ} {X₀ X₁ : M → E3} (h₀ : IsOrdered f₀ X₀)
    (h₁ : IsOrdered f₁ X₁) (hU : ∀ x, f₀ x < 0 ↔ f₁ x < 0) {w : M} (hw : f₀ =ᶠ[𝓝 w] f₁)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B) (hA0 : ∀ x ∈ A, x ≠ w → f₀ x < 0)
    (hB0 : ∀ x ∈ B, x ≠ w → 0 < f₁ x) :
    ∃ f, IsMorseFunction (𝓡 3) f ∧ (∀ x ∈ A, f =ᶠ[𝓝 x] f₀) ∧ (∀ x ∈ B, f =ᶠ[𝓝 x] f₁) ∧
      IsSplittingSet f {x | f₀ x < 0} := by
  have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x :=
    fun hu x => hu.mdifferentiableAt (by simp)
  have hX := h₁.splitting.pseudoGradient.contMDiff_field
  have hf₀ := h₀.morse.1
  have hf₁ := h₁.morse.1
  -- the first function vanishes on the level of the second one and increases there
  have h01 : ∀ x, f₁ x = 0 → f₀ x = 0 ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₀ x (X₁ x) := fun x hx => by
    have h0 : f₀ x = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ((hU x).1 hlt).ne hx)
      refine (h₁.splitting.cut.pos x hx).ne' (DFunLike.congr_fun
        (isCriticalPoint_of_nonneg (hd hf₁ x) hx ?_).2 (X₁ x))
      filter_upwards [hf₀.continuous.continuousAt.eventually (eventually_gt_nhds hlt)] with y hy
      exact not_lt.1 fun h => ((hU y).2 h).asymm hy
    exact ⟨h0, differential_pos_of_neg (hd hf₁ x) (hd hf₀ x) hx h0
      (Eventually.of_forall fun y hy => ((hU y).2 hy).le) (h₀.splitting.cut.pos x h0).ne'
      (h₁.splitting.cut.pos x hx)⟩
  obtain ⟨c, hc, hc1, hcf⟩ := exists_le_mul hX h₁.splitting.cut hf₀ h01
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 hw
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hOo.isClosed_compl (isClosed_singleton (x := w))
    (disjoint_left.2 fun x hx hxw => hx (by rwa [mem_singleton_iff.1 hxw]))
  obtain ⟨W, hW, hWo, hwW⟩ := eventually_nhds_iff.1
    ((eventually_nhdsSet_iff_forall.1 hρ1 w rfl).and (hOo.eventually_mem hwO))
  -- the function along the surface
  set μ : M → ℝ := fun x => c + (1 - c) * ρ x
  have hμ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ := contMDiff_const.add (contMDiff_const.mul ρ.contMDiff)
  have hμI : ∀ x, 0 < μ x ∧ μ x ≤ 1 := fun x => by
    have := hρI x
    constructor
    · have : 0 ≤ (1 - c) * ρ x := mul_nonneg (by linarith) this.1
      simp only [μ]
      linarith
    · simp only [μ]
      nlinarith [this.2]
  set t : M → ℝ := fun x => μ x * f₁ x
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t := hμ.mul hf₁
  have htX : ∀ x, f₁ x = 0 → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) t x (X₁ x) := fun x hx => by
    obtain ⟨γ, rfl, -, hγ⟩ := exists_curve x (X₁ x)
    rw [(hγ t (hd ht _)).unique ((hγ μ (hd hμ _)).mul (hγ f₁ (hd hf₁ _))), hx, mul_zero, zero_add]
    exact mul_pos (hμI _).1 (h₁.splitting.cut.pos _ hx)
  have hWt : ∀ x ∈ W, f₀ =ᶠ[𝓝 x] t ∧ f₁ =ᶠ[𝓝 x] t := fun x hx => by
    have h1 : f₁ =ᶠ[𝓝 x] t := by
      filter_upwards [hWo.mem_nhds hx] with y hy
      simp [t, μ, (hW y hy).1]
    exact ⟨EventuallyEq.trans (eventually_of_mem (hWo.mem_nhds hx) fun y hy => hO y (hW y hy).2) h1,
      h1⟩
  obtain ⟨f, hf, hfA, hfB, hft, hfw, htri, -⟩ := exists_glued h₀.morse h₁.morse ht hf₁ hX
    (fun x hx => ⟨h₁.splitting.cut.pos x hx, htX x hx, (h01 x hx).2, h₁.splitting.cut.pos x hx⟩)
    (fun x hx => by
      filter_upwards [hcf x hx] with y hy
      refine ⟨fun h => ?_, fun h => mul_le_of_le_one_left h (hμI y).2⟩
      by_cases hyO : y ∈ O
      · rw [hO y hyO]
        exact le_mul_of_le_one_left h (hμI y).2
      · have : ρ y = 0 := (eventually_nhdsSet_iff_forall.1 hρ0 y hyO).self_of_nhds
        simpa [t, μ, this] using hy h)
    ((hA.union hB).sdiff hWo) fun x hx h0 => by
      have hxw : x ≠ w := fun e => hx.2 (e ▸ hwW)
      rcases hx.1 with hxA | hxB
      · exact ((hU x).1 (hA0 x hxA hxw)).ne h0
      · exact (hB0 x hxB hxw).ne' h0
  have hfW : ∀ x ∈ W, f =ᶠ[𝓝 x] f₀ ∧ f =ᶠ[𝓝 x] f₁ := fun x hx => by
    obtain ⟨h1, h2⟩ := hWt x hx
    exact ⟨(hfw x h1 h2).trans h1.symm, (hfw x h1 h2).trans h2.symm⟩
  refine ⟨f, hf, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · by_cases hxW : x ∈ W
    · exact (hfW x hxW).1
    · exact hfA x ⟨.inl hx, hxW⟩ ((hU x).1 (hA0 x hx fun e => hxW (e ▸ hwW)))
  · by_cases hxW : x ∈ W
    · exact (hfW x hxW).2
    · exact hfB x ⟨.inr hx, hxW⟩ (hB0 x hx fun e => hxW (e ▸ hwW))
  · rw [show {x | f₀ x < 0} = {x | f₁ x < 0} from Set.ext hU]
    refine isSplittingSet_of_forall hf hf₁ (fun x hx => ⟨X₁ x, ?_, h₁.splitting.cut.pos x hx⟩)
      fun p hp => ?_
    · rcases htri x with ⟨h, -⟩ | ⟨h, -⟩ | h
      · exact absurd hx h.ne
      · exact absurd hx h.ne'
      · exact h
    · rcases htri p with ⟨h, he⟩ | ⟨h, he⟩ | h
      · rw [isLowCritical_iff_of_eventuallyEq he, ← hU,
          h₀.splitting.neg_iff p ((isCriticalPoint_iff_of_eventuallyEq he).1 hp)]
      · rw [isLowCritical_iff_of_eventuallyEq he,
          h₁.splitting.neg_iff p ((isCriticalPoint_iff_of_eventuallyEq he).1 hp)]
      · exact absurd (DFunLike.congr_fun hp.2 (X₁ p)) h.ne'

end FurtherTheory.FloerNaturality

end
