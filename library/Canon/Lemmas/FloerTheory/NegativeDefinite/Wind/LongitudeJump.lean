/-
Periodic domains of the coarse picture next to the longitude.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Crossing

/-!
# One jump across the longitude

A periodic domain of the lower circles and the coarse picture has one jump across the longitude
between two passages of the meridian, also past the crossings with the lower circles.  So along
the basepoints of a pushed frame, which are on successive sides of the longitude, it changes by
equal steps (Ozsváth and Szabó, Lemma 2.19).

## Main definitions

* `FloerTheory.NegativeDefinite.HasSides`: the values on the two sides of a point of the longitude.

## Main results

* `FloerTheory.NegativeDefinite.exists_longitudeJump`: one jump along the longitude.
* `FloerTheory.NegativeDefinite.exists_step_pushPoint`: equal steps at the basepoints.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- Next to the point `(u, 0)` of the longitude the function `φ` is `p` above it and `m` below
it. -/
def HasSides (F : TriangleFrame S t) (φ : S → ℤ) (u : ℝ) (p m : ℤ) : Prop :=
  ∀ᶠ y in 𝓝 ((u, 0) : ℝ × ℝ),
    (0 < y.2 → φ (F.torus y) = p) ∧ (y.2 < 0 → φ (F.torus y) = m)

variable {F : TriangleFrame S t} {φ : S → ℤ} {u : ℝ} {p m p' m' : ℤ}

/-- The values on the two sides are unique. -/
theorem HasSides.unique (h : HasSides F φ u p m) (h' : HasSides F φ u p' m') : p = p' ∧ m = m' := by
  have hc : Tendsto (fun v : ℝ => ((u, v) : ℝ × ℝ)) (𝓝 0) (𝓝 (u, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  constructor
  · obtain ⟨v, ⟨h₁, h₂⟩, hv⟩ := ((((hc.mono_left nhdsWithin_le_nhds).eventually h).and
      ((hc.mono_left nhdsWithin_le_nhds).eventually h')).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    rw [← h₁.1 hv, ← h₂.1 hv]
  · obtain ⟨v, ⟨h₁, h₂⟩, hv⟩ := ((((hc.mono_left nhdsWithin_le_nhds).eventually h).and
      ((hc.mono_left nhdsWithin_le_nhds).eventually h')).and
        (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
    rw [← h₁.2 hv, ← h₂.2 hv]

/-- The sides repeat with the period. -/
theorem HasSides.sub_int (h : HasSides F φ u p m) (k : ℤ) : HasSides F φ (u - k) p m := by
  have hc : Tendsto (fun y : ℝ × ℝ => (y.1 + k, y.2)) (𝓝 (u - k, 0)) (𝓝 (u, 0)) := by
    have := ((continuous_fst.add (continuous_const (y := (k : ℝ)))).prodMk
      continuous_snd).tendsto ((u - k, 0) : ℝ × ℝ)
    simpa using this
  refine (hc.eventually h).mono fun y hy => ?_
  rwa [show F.torus (y.1 + k, y.2) = F.torus y by simpa using F.torus_periodic y k 0] at hy

/-- A number within less than one half of a number strictly between two integers by a margin is no
integer. -/
theorem ne_intCast_of_abs_sub_lt {u₀ δ x : ℝ} (hδ₁ : δ ≤ u₀) (hδ₂ : δ ≤ 1 - u₀)
    (hx : |x - u₀| < δ) (k : ℤ) : x ≠ k := by
  rintro rfl
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  have a : (0 : ℝ) < k := by linarith
  have b : (k : ℝ) < 1 := by linarith
  have a' : 0 < k := by exact_mod_cast a
  have b' : k < 1 := by exact_mod_cast b
  omega

/-- Near a point of the longitude off the meridian the coarse picture is the longitude. -/
theorem eventually_notMem_coarse (u₀ : ℝ) (hu : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ y in 𝓝 ((u₀, 0) : ℝ × ℝ), y.2 ≠ 0 → F.torus y ∉ circleSet F.coarseSystem := by
  have hr := F.radius_pos
  have hr' := F.radius_lt
  set δ := min (min u₀ (1 - u₀)) F.radius
  have hδ : 0 < δ := lt_min (lt_min hu.1 (sub_pos.2 hu.2)) hr
  have hδr : δ ≤ F.radius := min_le_right _ _
  filter_upwards [ball_mem_nhds ((u₀, 0) : ℝ × ℝ) hδ] with y hy h0
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hy
  refine F.torus_notMem_coarse (mem_cross.2 (Or.inr ⟨0, by simpa using hy.2.trans_le hδr⟩))
    (ne_intCast_of_abs_sub_lt ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) hy.1) fun k hk => h0 ?_
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hy.2
  have a : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
  have b : (k : ℝ) < 1 := by linarith
  have a' : -1 < k := by exact_mod_cast a
  have b' : k < 1 := by exact_mod_cast b
  rw [hk, show k = 0 by omega, Int.cast_zero]

/-- Next to a point of the longitude off the meridian, a split function is one function continuous
off the lower circles plus a constant on each side. -/
theorem exists_halfValues (hs : IsSplit (circleSet F.lower) (circleSet F.coarseSystem) φ)
    {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (U : Set S) (f : S → ℤ) (cp cm : ℤ), IsOpen U ∧ F.torus (u₀, 0) ∈ U ∧
      ContinuousOn f (U \ circleSet F.lower) ∧
      ∀ᶠ y in 𝓝 ((u₀, 0) : ℝ × ℝ), F.torus y ∈ U ∧ (F.torus y ∉ circleSet F.lower →
        (0 < y.2 → φ (F.torus y) = f (F.torus y) + cp) ∧
        (y.2 < 0 → φ (F.torus y) = f (F.torus y) + cm)) := by
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := hs (F.torus (u₀, 0))
  have hT : ∀ᶠ y in 𝓝 ((u₀, 0) : ℝ × ℝ), F.torus y ∈ U ∧ y ∈ cross F.radius ∧
      (y.2 ≠ 0 → F.torus y ∉ circleSet F.coarseSystem) := by
    have hmem := F.longitude_mem_cross u₀
    exact ((F.torus_isLocalDiffeomorphAt _ hmem).contMDiffAt.continuousAt.eventually_mem
      (hU.mem_nhds hpU)).and (((mem_cross.1 hmem).elim
        (fun ⟨k, hk⟩ => ((continuous_fst.sub continuous_const).abs.tendsto
          ((u₀, 0) : ℝ × ℝ)).eventually (eventually_lt_nhds hk) |>.mono fun y hy =>
            mem_cross.2 (Or.inl ⟨k, hy⟩))
        fun ⟨k, hk⟩ => ((continuous_snd.sub continuous_const).abs.tendsto
          ((u₀, 0) : ℝ × ℝ)).eventually (eventually_lt_nhds hk) |>.mono fun y hy =>
            mem_cross.2 (Or.inr ⟨k, hy⟩)).and (eventually_notMem_coarse u₀ hu))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hT
  have hcont : ContinuousOn (fun y => g (F.torus y))
      (ball ((u₀, 0) : ℝ × ℝ) δ ∩ {y | y.2 ≠ 0}) :=
    hg.comp (fun y hy => (F.torus_isLocalDiffeomorphAt _
      (hball y hy.1).2.1).contMDiffAt.continuousAt.continuousWithinAt)
      fun y hy => ⟨(hball y hy.1).1, (hball y hy.1).2.2 hy.2⟩
  have hup : IsPreconnected (ball ((u₀, 0) : ℝ × ℝ) δ ∩ {y | 0 < y.2}) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt (f := fun y : ℝ × ℝ => y.2)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).isPreconnected
  have hdown : IsPreconnected (ball ((u₀, 0) : ℝ × ℝ) δ ∩ {y | y.2 < 0}) :=
    ((convex_ball _ _).inter (convex_halfSpace_lt (f := fun y : ℝ × ℝ => y.2)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).isPreconnected
  have hδ' : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; linarith
  have hin : ∀ v : ℝ, |v| < δ → ((u₀, v) : ℝ × ℝ) ∈ ball ((u₀, 0) : ℝ × ℝ) δ := fun v hv => by
    simp [Prod.dist_eq, hv]
  refine ⟨U, f, g (F.torus (u₀, δ / 2)), g (F.torus (u₀, -(δ / 2))), hU, hpU, hf,
    Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun y hy => ⟨(hball y hy).1, fun hA => ?_⟩⟩⟩
  constructor <;> intro hv
  · rw [hfg _ ⟨(hball y hy).1, fun h => h.elim hA ((hball y hy).2.2 hv.ne')⟩]
    exact congrArg _ (eq_of_continuousOn_of_isPreconnected hcont hup
      (fun z hz => ⟨hz.1, (show 0 < z.2 from hz.2).ne'⟩) ⟨hy, hv⟩
      ⟨hin _ hδ', half_pos hδ⟩)
  · rw [hfg _ ⟨(hball y hy).1, fun h => h.elim hA ((hball y hy).2.2 hv.ne)⟩]
    exact congrArg _ (eq_of_continuousOn_of_isPreconnected hcont hdown
      (fun z hz => ⟨hz.1, (show z.2 < 0 from hz.2).ne⟩) ⟨hy, hv⟩
      ⟨hin _ (by rwa [abs_neg]), neg_neg_of_pos (half_pos hδ)⟩)

/-- The points of the longitude off the meridian that lie on lower circles are isolated. -/
theorem eventually_notMem_lower (hac : IsClosed (circleSet F.lower))
    (hchart : ∀ x ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      ∃ c, IsCrossingChart univ (circleSet F.lower) (circleSet F.coarseSystem) x c)
    (u₀ : ℝ) : ∀ᶠ u in 𝓝[≠] u₀, F.torus (u, 0) ∉ circleSet F.lower := by
  have hT : ∀ u : ℝ, ContinuousAt (fun v : ℝ => F.torus (v, 0)) u := fun u =>
    (F.torus_isLocalDiffeomorphAt _
      (F.longitude_mem_cross u)).contMDiffAt.continuousAt.comp
        (f := fun v : ℝ => ((v, 0) : ℝ × ℝ)) (by fun_prop)
  by_cases h0 : F.torus (u₀, 0) ∈ circleSet F.lower
  swap
  · exact nhdsWithin_le_nhds ((hT u₀).eventually_mem (hac.isOpen_compl.mem_nhds h0))
  have hlon : ∀ u : ℝ, F.torus (u, 0) ∈ circleSet F.coarseSystem := fun u => by
    rw [F.circleSet_coarseSystem, F.circleSet_coreLongitude]
    exact Or.inr (Or.inr ⟨u, rfl⟩)
  obtain ⟨c, hc⟩ := hchart _ ⟨h0, hlon u₀⟩
  obtain ⟨e, het, he0, heAB, -⟩ := exists_chart_of_isCrossingChart_univ hc
  have hsrc : F.torus (u₀, 0) ∈ e.source := he0 ▸ e.map_target (by simp [het])
  filter_upwards [nhdsWithin_le_nhds ((hT u₀).eventually_mem (e.open_source.mem_nhds hsrc)),
    nhdsWithin_le_nhds (ball_mem_nhds u₀ one_pos), self_mem_nhdsWithin] with u hu hu1 hne hA
  have hz : e (F.torus (u, 0)) ∈ ball (0 : ℂ) 1 := het ▸ e.map_source hu
  obtain ⟨hiA, hiB⟩ := heAB _ hz
  rw [e.left_inv hu] at hiA hiB
  have hzero : e (F.torus (u, 0)) = 0 := Complex.ext (hiB.1 (hlon u)) (hiA.1 hA)
  have heq : F.torus (u, 0) = F.torus (u₀, 0) := by rw [← he0, ← hzero, e.left_inv hu]
  obtain ⟨⟨k, hk⟩, -⟩ := F.torus_injective _ (F.longitude_mem_cross u) _
    (F.longitude_mem_cross u₀) heq
  dsimp only at hk
  rw [Real.ball_eq_Ioo, mem_Ioo] at hu1
  have hk0 : k = 0 := by
    have a : (k : ℝ) < 1 := by linarith
    have b : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have a' : k < 1 := by exact_mod_cast a
    have b' : -1 < k := by exact_mod_cast b
    omega
  subst hk0
  exact hne (show u = u₀ by simpa [sub_eq_zero] using hk)

/-- **One jump along the longitude.**  Between two passages of the meridian a function that
splits along the lower circles and the coarse picture has at all points off the lower circles the
same difference between the two sides. -/
theorem exists_longitudeJump (hac : IsClosed (circleSet F.lower))
    (hchart : ∀ x ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      ∃ c, IsCrossingChart univ (circleSet F.lower) (circleSet F.coarseSystem) x c)
    (hs : IsSplit (circleSet F.lower) (circleSet F.coarseSystem) φ) :
    ∃ N : ℤ, ∀ u ∈ Ioo (0 : ℝ) 1, F.torus (u, 0) ∉ circleSet F.lower →
      ∃ m, HasSides F φ u (m + N) m := by
  have hloc : ∀ u₀ : Ioo (0 : ℝ) 1, ∃ N : ℤ, ∀ᶠ u in 𝓝 (u₀ : ℝ),
      F.torus (u, 0) ∉ circleSet F.lower → ∃ m, HasSides F φ u (m + N) m := fun u₀ => by
    obtain ⟨U, f, cp, cm, hU, -, hf, hev⟩ := exists_halfValues hs u₀.2
    refine ⟨cp - cm, ?_⟩
    have hline : Tendsto (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (𝓝 (u₀ : ℝ))
        (𝓝 ((u₀ : ℝ), (0 : ℝ))) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [hline.eventually hev.eventually_nhds] with u hu hA
    obtain ⟨hxU, -⟩ := hu.self_of_nhds
    have hW : IsOpen (U \ circleSet F.lower) := hU.sdiff hac
    have hconst : ∀ᶠ y in 𝓝 ((u, 0) : ℝ × ℝ), F.torus y ∉ circleSet F.lower ∧
        f (F.torus y) = f (F.torus (u, 0)) :=
      (F.torus_isLocalDiffeomorphAt _
        (F.longitude_mem_cross u)).contMDiffAt.continuousAt.eventually
        ((hac.isOpen_compl.eventually_mem hA).and
          ((hf.continuousAt (hW.mem_nhds ⟨hxU, hA⟩)).preimage_mem_nhds
            ((isOpen_discrete {f (F.torus (u, 0))}).mem_nhds rfl)))
    refine ⟨f (F.torus (u, 0)) + cm, ?_⟩
    filter_upwards [hu, hconst] with y hy hyc
    obtain ⟨h₁, h₂⟩ := hy.2 hyc.1
    exact ⟨fun hv => by rw [h₁ hv, hyc.2]; ring, fun hv => by rw [h₂ hv, hyc.2]⟩
  choose N hN using hloc
  have hconst : IsLocallyConstant N := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_eventually_nhds.2 (hN u₀))] with u₁ h₁
    have hoff := eventually_notMem_lower hac hchart (u₁ : ℝ)
    obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ :=
      (((h₁.and (hN u₁)).filter_mono nhdsWithin_le_nhds).and hoff).exists
    obtain ⟨m₀, hm₀⟩ := hu₁ hu
    obtain ⟨m₁, hm₁⟩ := hu₂ hu
    have := hm₀.unique hm₁
    omega
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  refine ⟨N ⟨1 / 2, by norm_num⟩, fun u hu hA => ?_⟩
  rw [hconst.apply_eq_of_preconnectedSpace ⟨1 / 2, by norm_num⟩ ⟨u, hu⟩]
  exact (hN ⟨u, hu⟩).self_of_nhds hA

variable [RiemannSurface S] [CompactSpace S] {a : ℕ} {w : ℝ}

/-- **Equal steps along the basepoints.**  A periodic domain of the pushed lower circles and the
coarse picture grows from each basepoint of the annulus to the next by its one jump across the
longitude. -/
theorem exists_step_pushPoint (h : IsPush F a w) (ha : 0 < a) {k : ℕ} (hk : k ≤ a) {b : Set S}
    (hφ : IsPeriodicDomain univ (circleSet (h.frame ha hk).lower)
      (circleSet (h.frame ha hk).coarseSystem) b φ) :
    ∃ N : ℤ, (∀ u ∈ Ioo (0 : ℝ) 1, F.torus (u, 0) ∉ circleSet (h.frame ha hk).lower →
        ∃ m, HasSides (h.frame ha hk) φ u (m + N) m) ∧
      ∀ j ≤ a, φ (pushPoint F w a j) = φ (pushPoint F w a 0) + j * N := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set G := h.frame ha hk
  have hac : IsClosed (circleSet G.lower) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (G.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hbc : IsClosed (circleSet G.coarseSystem) := by
    rw [TriangleFrame.coarseSystem, circleSet_snoc]
    exact (isClosed_iUnion_of_finite fun i => (isCompact_range
      (G.isSmoothEmbedding_meridianSystem i).isEmbedding.continuous).isClosed).union
        (isCompact_range G.isSmoothEmbedding_longitude.isEmbedding.continuous).isClosed
  obtain ⟨Q, K, circ, lo, hi, ch, q, -, hfar⟩ :=
    G.exists_coarseFarData finite_empty (empty_subset _)
  have hchart : ∀ x ∈ circleSet G.lower ∩ circleSet G.coarseSystem,
      ∃ c, IsCrossingChart univ (circleSet G.lower) (circleSet G.coarseSystem) x c :=
    fun x hx => ⟨_, hfar.chart x hx⟩
  obtain ⟨N, hN⟩ :=
    exists_longitudeJump hac hchart (isSplit_of_isPeriodicDomain hac hbc hchart hφ)
  refine ⟨N, hN, fun j hj => ?_⟩
  induction j with
  | zero => simp
  | succ i ih =>
    have hi : i < a := hj
    suffices φ (pushPoint F w a (i + 1)) = φ (pushPoint F w a i) + N by
      rw [this, ih hi.le]
      push_cast
      ring
    obtain ⟨s₀, hs₀, heq, -, honly⟩ := h.exists_crossing_parameter ha isFlatGraph_zero hi
    obtain ⟨hl₁, hl₂⟩ := pushLevel_spec hi.le ha
    obtain ⟨hl₁', hl₂'⟩ := pushLevel_spec (show i + 1 ≤ a from hi) ha
    rw [← pushPath_level F w (show i + 1 ≤ a from hi) ha, ← pushPath_level F w hi.le ha]
    set p := pushLevel a i
    set q := pushLevel a (i + 1)
    have hsub : Icc p q ⊆ Icc (-(1 / 2)) 0 := Icc_subset_Icc hl₁.1 hl₁'.2
    set y : ℝ → ℝ × ℝ := fun s => (w * (2 + s), F.radius / 2 + pushTurns a s - (i + 1 : ℝ))
      with hy
    have hyc : Continuous y := (continuous_const.mul (continuous_const.add continuous_id)).prodMk
      ((continuous_const.add (contDiff_pushTurns a).continuous).sub continuous_const)
    have hpath : ∀ s, pushPath F w a s = G.torus (y s) := fun s =>
      F.torus_eq_of_sub ⟨0, by simp [hy]⟩ ⟨(i + 1 : ℤ), by simp [hy]⟩
    have hy₀ : y s₀ = (w * (2 + s₀), 0) := by simp [hy, heq]
    have hIoo : ∀ s ∈ Icc p q, w * (2 + s) ∈ Ioo (0 : ℝ) 1 := fun s hs => by
      obtain ⟨hI, habs, -⟩ := h.coordinate_mem (hsub hs)
      exact ⟨by linarith [hI.1, h.pos],
        by linarith [le_abs_self (w * (2 + s)), F.radius_lt]⟩
    have hs₀A : G.torus (w * (2 + s₀), 0) ∉ circleSet G.lower := fun hm =>
      h.pushPath_notMem (hsub (Ioo_subset_Icc_self hs₀))
        (Or.inl (show pushPath F w a s₀ ∈ circleSet G.lower by rwa [hpath, hy₀]))
    obtain ⟨m, hm⟩ := hN _ (hIoo _ (Ioo_subset_Icc_self hs₀)) hs₀A
    -- the path misses the picture but at the crossing
    have hoff : ∀ s ∈ Icc p q, s ≠ s₀ →
        pushPath F w a s ∉ circleSet G.lower ∪ circleSet G.coarseSystem := by
      rintro s hs hne (hm | hm)
      · exact h.pushPath_notMem (hsub hs) (Or.inl hm)
      · obtain ⟨-, -, hcr⟩ := h.coordinate_mem (hsub hs)
        refine F.torus_notMem_coarse (hcr _) (fun n hn => ?_) (fun n hn => hne (honly s hs n ?_))
          (show pushPath F w a s ∈ circleSet F.coarseSystem from hm)
        · exact ne_intCast_of_abs_sub_lt (u₀ := w * (2 + s)) (δ := min (w * (2 + s))
            (1 - w * (2 + s))) (min_le_left _ _) (min_le_right _ _)
            (by simpa using ⟨(hIoo s hs).1, (hIoo s hs).2⟩) n hn
        · simpa using hn
    have hreg : ∀ x ∈ (circleSet G.lower ∪ circleSet G.coarseSystem)ᶜ,
        ∀ z ∈ connectedComponentIn (circleSet G.lower ∪ circleSet G.coarseSystem)ᶜ x,
          φ z = φ x := by
      have := hφ.1
      rwa [← compl_eq_univ_sdiff] at this
    have hpc : ∀ {x z : ℝ}, p ≤ x → x ≤ z → z ≤ q → s₀ ∉ Icc x z →
        φ (pushPath F w a z) = φ (pushPath F w a x) := fun hx hxz hz hne =>
      eq_of_path_notMem hreg (fun s hs => (h.continuousAt_pushPath
        (hsub ⟨hx.trans hs.1, hs.2.trans hz⟩)).continuousWithinAt) hxz
        fun s hs => hoff s ⟨hx.trans hs.1, hs.2.trans hz⟩ fun e => hne (e ▸ hs)
    have hv : ∀ s, (y s).2 = F.radius / 2 + pushTurns a s - (i + 1 : ℝ) := fun s => rfl
    have hne0 : ∀ s ∈ Icc p q, (y s).2 = 0 → s = s₀ := fun s hs h0 =>
      honly s hs (i + 1) (by rw [hv] at h0; push_cast; linarith)
    have hr := F.radius_pos
    have hr' := F.radius_lt
    have hneg : ∀ s ∈ Ico p s₀, (y s).2 < 0 := by
      intro s hs
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc hs.1 (f := fun σ => (y σ).2)
        (continuous_snd.comp hyc).continuousOn (show (0 : ℝ) ∈ Icc (y p).2 (y s).2 from
          ⟨by rw [hv, hl₂]; linarith, hcon⟩)
      exact (hσ.2.trans_lt hs.2).ne (hne0 σ ⟨hσ.1, by linarith [hσ.2, hs.2, hs₀.2]⟩ e)
    have hpos : ∀ s ∈ Ioc s₀ q, 0 < (y s).2 := by
      intro s hs
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc hs.2 (f := fun σ => (y σ).2)
        (continuous_snd.comp hyc).continuousOn (show (0 : ℝ) ∈ Icc (y s).2 (y q).2 from
          ⟨hcon, by rw [hv, hl₂']; push_cast; linarith⟩)
      exact (hs.1.trans_le hσ.1).ne' (hne0 σ ⟨by linarith [hσ.1, hs.1, hs₀.1], hσ.2⟩ e)
    rw [HasSides, ← hy₀] at hm
    have hev : ∀ᶠ s in 𝓝 s₀, (0 < (y s).2 → φ (pushPath F w a s) = m + N) ∧
        ((y s).2 < 0 → φ (pushPath F w a s) = m) :=
      ((hyc.tendsto s₀).eventually hm).mono fun s hs => by rwa [hpath]
    obtain ⟨x, ⟨hx₁, hx₂⟩, hx⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hs₀.1)).exists
    obtain ⟨z, ⟨hz₁, hz₂⟩, hz⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hs₀.2)).exists
    rw [hpc (x := z) (by linarith [hz.1, hs₀.1]) hz.2.le le_rfl
        (fun hh => by linarith [hh.1, hz.1]),
      ← hpc (x := p) (z := x) le_rfl hx.1.le (by linarith [hx.2, hs₀.2])
        (fun hh => by linarith [hh.2, hx.2]),
      hz₁ (hpos z ⟨hz.1, hz.2.le⟩), hx₂ (hneg x ⟨hx.1.le, hx.2⟩)]

end FloerTheory.NegativeDefinite

end
