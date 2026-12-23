import Canon.Lemmas.HigherFusion.Ribbon.Bun.TwoSidedWalls
import Canon.Lemmas.Topology.StepwiseGluing

/-!
# Walls with two sides have a projection and a height

Near a wall with two sides the coordinates of a space over the parameters give a projection to the
wall and a height.  Projections in different coordinates are joined by convex combinations, chart by
chart.

## Main results

* `HigherFusion.IsTwoSidedAtlas.exists_extension`: the extension over one chart.
* `HigherFusion.IsTwoSidedAtlas.exists_isProjectionAt`: the projection.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace HigherFusion

open MapClass

variable {T ι : Type} [TopologicalSpace T] {D : MapClass T} {P : ParameterSpace}
  {base : T → P.Point} {wall : Set T} {U : ι → Set T} {t : ι → T → Fin 3 → ℝ}
  {κ : ι → (Fin 3 → ℝ) × P.Point → T} {y : T} {i : ι} {f g : T → T × ℝ}

/-- The sign and the absolute value of a convex combination of numbers with the same sign. -/
theorem sign_convex {a b r : ℝ} (h : SignType.sign a = SignType.sign b) (hr : r ∈ Icc 0 1) :
    SignType.sign (r * a + (1 - r) * b) = SignType.sign b ∧
      |r * a + (1 - r) * b| = r * |a| + (1 - r) * |b| := by
  have h1 : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < r * a + (1 - r) * b := by
    rcases hr.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 ha) (mul_nonneg h1 hb.le)
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have ha : a < 0 := sign_eq_neg_one_iff.1 (h.trans (sign_neg hb))
    have h2 := pos (neg_pos.2 ha) (neg_pos.2 hb)
    have h3 : r * a + (1 - r) * b < 0 := by linarith
    rw [sign_neg h3, sign_neg hb, abs_of_neg h3, abs_of_neg ha, abs_of_neg hb]
    exact ⟨rfl, by ring⟩
  · have ha : a = 0 := sign_eq_zero_iff.1 (h.trans (hb ▸ sign_zero))
    simp [ha, hb]
  · have ha : 0 < a := sign_eq_one_iff.1 (h.trans (sign_pos hb))
    have h3 := pos ha hb
    rw [sign_pos h3, sign_pos hb, abs_of_pos h3, abs_of_pos ha, abs_of_pos hb]
    exact ⟨rfl, rfl⟩

/-- A projection near a point depends only on the map near the point. -/
theorem IsProjectionAt.congr (hf : IsProjectionAt D base wall U t f y)
    (hD : ∀ k, ∀ c ∈ D k, ContinuousOn c.2 c.1) (hfg : f =ᶠ[𝓝 y] g) :
    IsProjectionAt D base wall U t g y where
  continuousAt := hf.continuousAt.congr (hfg.mono fun _ h => congrArg Prod.fst h)
  eventually_mem := by
    filter_upwards [hf.eventually_mem, hfg] with z hz hz'
    rwa [← hz']
  isSmoothNear i hi := (hf.isSmoothNear i hi).congr hD (hfg.mono fun z hz => by
    rw [straighten, straighten, hz])
  exists_le i hi := by
    obtain ⟨ε, hε, h⟩ := hf.exists_le i hi
    refine ⟨ε, hε, ?_⟩
    filter_upwards [h, hfg] with z hz hz'
    rwa [← hz']

namespace IsTwoSidedAtlas

/-- The new coordinates give back the projection and the height. -/
theorem eventually_eq_of_straighten (h : IsTwoSidedAtlas D base wall U t κ)
    (hf : IsProjectionAt D base wall U t f y) (hy : y ∈ U i) (hyw : y ∈ wall) :
    ∀ᶠ z in 𝓝 y, (κ i (Function.update (straighten (t i) f z) 2 0, base z),
      |straighten (t i) f z 2|) = f z := by
  have hfy : (f y).1 = y := congrArg Prod.fst (hf.eventually_mem.self_of_nhds.2.2.2 hyw)
  filter_upwards [hf.eventually_mem, (h.isOpen i).eventually_mem hy,
    hf.continuousAt.eventually (hfy.symm ▸ (h.isOpen i).eventually_mem hy)] with z hz hzU hz'
  refine Prod.ext ?_ ?_
  · change κ i _ = _
    rw [straighten, Function.update_idem, ← (h.mem_wall i _ hz').1 hz.1, Function.update_eq_self,
      ← hz.2.1, h.left_inv i _ hz']
  · change |straighten (t i) f z 2| = _
    rw [straighten, Function.update_self, abs_mul, abs_of_nonneg hz.2.2.1]
    by_cases h0 : t i z 2 = 0
    · rw [hz.2.2.2 ((h.mem_wall i z hzU).2 h0), mul_zero]
    · rcases lt_or_gt_of_ne h0 with h1 | h1
      · simp [sign_neg h1]
      · simp [sign_pos h1]

/-- **Convex combinations.**  A projection near a point may be changed towards the one that is given
by the coordinates. -/
theorem isProjectionAt_convex [FiniteDimensional ℝ P.Vec] (h : IsTwoSidedAtlas D base wall U t κ)
    (hf : IsProjectionAt D base wall U t f y) (hy : y ∈ U i) (hyw : y ∈ wall) {φ : T → ℝ}
    (hφ : D.IsSmoothNear φ y) (h01 : ∀ z, φ z ∈ Icc 0 1) {v : T → Fin 3 → ℝ}
    (hv : ∀ z, v z = φ z • straighten (t i) f z + (1 - φ z) • t i z) :
    IsProjectionAt D base wall U t
      (fun z => (κ i (Function.update (v z) 2 0, base z), |v z 2|)) y := by
  have hst := h.eventually_straighten hf hy
  obtain ⟨ε, hε, hε'⟩ := hf.exists_le i hy
  have hv2 (z : T) : v z 2 = φ z * straighten (t i) f z 2 + (1 - φ z) * t i z 2 :=
    congrFun (hv z) 2
  refine h.isProjectionAt hy hyw (v := v) (ε := min ε 1) ?_ ?_ ?_ (lt_min hε one_pos) ?_
  · obtain rfl : v = fun z => φ z • straighten (t i) f z + (1 - φ z) • t i z := funext hv
    refine (hφ.prodMk ((hf.isSmoothNear i hy).prodMk (h.isSmoothNear i y hy))).comp
      (Φ := fun x : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 • x.2.1 + (1 - x.1) • x.2.2)
      (.of_forall fun z => ?_)
    exact ((contDiff_fst.smul contDiff_snd.fst).add
      ((contDiff_const.sub contDiff_fst).smul contDiff_snd.snd)).contDiffAt
  · filter_upwards [hst] with z hz hzw
    rw [hv, hz.1 hzw, ← add_smul, add_sub_cancel, one_smul]
  · filter_upwards [hst] with z hz
    rw [hv2, (sign_convex hz.2 (h01 z)).1]
  · filter_upwards [hst, hε', hf.eventually_mem] with z hz hz' hz2
    have h2 : ε * |t i z 2| ≤ |straighten (t i) f z 2| := by
      rw [straighten, Function.update_self, abs_mul, abs_of_nonneg hz2.2.2.1]
      rcases lt_trichotomy (t i z 2) 0 with h1 | h1 | h1
      · simpa [sign_neg h1] using hz'
      · simp [h1]
      · simpa [sign_pos h1] using hz'
    rw [hv2, (sign_convex hz.2 (h01 z)).2]
    have h3 := mul_le_mul_of_nonneg_left h2 (h01 z).1
    have h4 := mul_le_mul_of_nonneg_right (min_le_left ε 1) (abs_nonneg (t i z 2))
    have h5 := mul_le_mul_of_nonneg_right (min_le_right ε 1) (abs_nonneg (t i z 2))
    have h6 := mul_le_mul_of_nonneg_left h4 (h01 z).1
    have h7 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 (h01 z).2)
    linarith

open Classical in
/-- **Extension over a chart.**  A projection near the points of a closed set can be changed outside
it so that it is also a projection near the points of a compact part of a chart. -/
theorem exists_extension [FiniteDimensional ℝ P.Vec] [T2Space T]
    (h : IsTwoSidedAtlas D base wall U t κ) {K L L' : Set T} (hK : IsClosed K) (hL' : IsCompact L')
    (hLL' : L ⊆ interior L') (hU : L' ⊆ U i)
    (hf : ∀ y ∈ K, ∀ᶠ z in 𝓝 y, z ∈ wall → IsProjectionAt D base wall U t f z) :
    ∃ g, (∀ y ∈ K ∪ L, ∀ᶠ z in 𝓝 y, z ∈ wall → IsProjectionAt D base wall U t g z) ∧
      EqOn g f K := by
  let E : Type := (Fin 3 → ℝ) × P.Vec
  let q (z : T) : E := (t i z, P.vec (base z))
  have hq : ∀ y ∈ U i, ContinuousAt q y := fun y hy => h.continuousAt_vec hy
  have hqi : InjOn q (U i) := fun y hy z hz e => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    rw [← h.left_inv i y hy, ← h.left_inv i z hz, h1,
      Function.LeftInverse.injective P.retract_vec h2]
  let O : Set T := {y | ∀ᶠ z in 𝓝 y, z ∈ wall → IsProjectionAt D base wall U t f z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun y hy => eventually_eventually_nhds.2 hy
  have hqc : ContinuousOn q L' := fun y hy => (hq y (hU hy)).continuousWithinAt
  have hA : IsCompact (q '' (L' ∩ K)) := (hL'.inter_right hK).image_of_continuousOn
    (hqc.mono inter_subset_left)
  have hB : IsCompact (q '' (L' \ O)) := (hL'.diff hO).image_of_continuousOn
    (hqc.mono sdiff_subset)
  have hAB : Disjoint (q '' (L' \ O)) (q '' (L' ∩ K)) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
    exact hy.2 (hqi (hU hz.1) (hU hy.1) e ▸ hf z hz.2)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨Φ, hΦB, hΦA, hΦ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hB.isClosed hA.isClosed hAB
  let v (z : T) : Fin 3 → ℝ := Φ (q z) • straighten (t i) f z + (1 - Φ (q z)) • t i z
  let g₁ (z : T) : T × ℝ := (κ i (Function.update (v z) 2 0, base z), |v z 2|)
  let g (z : T) : T × ℝ := if z ∈ L' ∧ Φ (q z) ≠ 1 then g₁ z else f z
  have hg {z : T} (hz : Φ (q z) = 1) : g z = f z := if_neg fun h => h.2 hz
  have hgf : ∀ y ∈ K, g =ᶠ[𝓝 y] f := fun y hy => by
    by_cases hyL : y ∈ L'
    · have h1 : q y ∈ q '' (L' ∩ K) := ⟨y, ⟨hyL, hy⟩, rfl⟩
      filter_upwards [(hq y (hU hyL)).eventually (hΦA.filter_mono (nhds_le_nhdsSet h1))] with z hz
        using hg hz
    · filter_upwards [hL'.isClosed.isOpen_compl.mem_nhds hyL] with z hz using
        if_neg fun h => hz h.1
  refine ⟨g, fun y hy => ?_, fun y hy => (hgf y hy).self_of_nhds⟩
  by_cases hyK : y ∈ K
  · filter_upwards [hf y hyK, eventually_eventually_nhds.2 (hgf y hyK)] with z hz hz' hzw
    exact (hz hzw).congr h.continuousOn (hz'.mono fun _ h => h.symm)
  have hyL : y ∈ interior L' := hLL' (hy.resolve_left hyK)
  by_cases hyO : y ∈ O
  · filter_upwards [isOpen_interior.mem_nhds hyL, hyO] with z hzL hz hzw
    have hzU : z ∈ U i := hU (interior_subset hzL)
    have hqs : D.IsSmoothNear (fun z => Φ (q z)) z :=
      ((h.isSmoothNear i z hzU).prodMk h.isSmoothNear_base).comp (Φ := Φ)
        (.of_forall fun _ => Φ.contMDiff.contDiff.contDiffAt)
    refine (h.isProjectionAt_convex (hz hzw) hzU hzw hqs (fun _ => hΦ _) (v := v)
      fun _ => rfl).congr h.continuousOn ?_
    filter_upwards [isOpen_interior.mem_nhds hzL, h.eventually_eq_of_straighten (hz hzw) hzU hzw]
      with z' hz' e
    by_cases h1 : Φ (q z') = 1
    · rw [hg h1, ← e]
      simp only [v, h1, one_smul, sub_self, zero_smul, add_zero]
    · exact (if_pos ⟨interior_subset hz', h1⟩).symm
  · have h1 : q y ∈ q '' (L' \ O) := ⟨y, ⟨interior_subset hyL, hyO⟩, rfl⟩
    have h0 : ∀ᶠ z in 𝓝 y, Φ (q z) = 0 := (hq y (hU (interior_subset hyL))).eventually
      (hΦB.filter_mono (nhds_le_nhdsSet h1))
    filter_upwards [isOpen_interior.mem_nhds hyL, eventually_eventually_nhds.2 h0] with z hzL hz hzw
    have hzU : z ∈ U i := hU (interior_subset hzL)
    refine (h.isProjectionAt hzU hzw (h.isSmoothNear i z hzU) (.of_forall fun _ _ => rfl)
      (.of_forall fun _ => rfl) one_pos (.of_forall fun _ => (one_mul _).le)).congr
        h.continuousOn ?_
    filter_upwards [isOpen_interior.mem_nhds hzL, hz] with z' hz' e
    refine Eq.trans ?_ (if_pos ⟨interior_subset hz', by rw [e]; exact zero_ne_one⟩).symm
    simp only [g₁, v, e, zero_smul, sub_zero, one_smul, zero_add]

/-- **There is a projection to the wall with a height.** -/
theorem exists_isProjectionAt [FiniteDimensional ℝ P.Vec] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] (h : IsTwoSidedAtlas D base wall U t κ) :
    ∃ f : T → T × ℝ, ∀ i, ∀ y ∈ U i, y ∈ wall → IsProjectionAt D base wall U t f y := by
  have h1 (y : T) (hy : y ∈ ⋃ i, U i) : ∃ L : Set T, L ∈ 𝓝 y ∧ IsCompact L ∧
      ∃ i L', IsCompact L' ∧ L ⊆ interior L' ∧ L' ⊆ U i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨L', hL', hyL', hU⟩ := exists_compact_subset (h.isOpen i) hi
    obtain ⟨L, hL, hyL, hLL'⟩ := exists_compact_subset isOpen_interior hyL'
    exact ⟨L, mem_interior_iff_mem_nhds.1 hyL, hL, i, L', hL', hLL', hU⟩
  choose! L hyL hL i L' hL' hLL' hU using h1
  obtain ⟨s, hsU, hs, hsL⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun y => interior (L y)) (s := ⋃ i, U i) fun y hy =>
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hyL y hy))
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun z => (z, 0), fun i y hy _ => ?_⟩
    simpa using hsL (mem_iUnion_of_mem i hy)
  obtain ⟨x, rfl⟩ := hs.exists_eq_range hne
  have hx (n : ℕ) : x n ∈ ⋃ i, U i := hsU (mem_range_self n)
  have : Nonempty (T × ℝ) := ⟨(x 0, 0)⟩
  obtain ⟨f, hf⟩ := exists_forall_of_extend (L := fun n => L (x n))
    (p := fun (f : T → T × ℝ) y => ∀ᶠ z in 𝓝 y, z ∈ wall → IsProjectionAt D base wall U t f z)
    (fun {f g y} hfg hf => by
      filter_upwards [hf, eventually_eventually_nhds.2 hfg] with z hz hz' hzw
      exact (hz hzw).congr h.continuousOn hz') fun n f hf => by
    obtain ⟨g, hg, hgf⟩ := h.exists_extension (K := ⋃ k < n, L (x k)) (f := f)
      ((finite_lt_nat n).isClosed_biUnion fun k _ => (hL _ (hx k)).isClosed) (hL' _ (hx n))
        (hLL' _ (hx n)) (hU _ (hx n)) fun y hy => by
          obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
          exact hf k hk y hy
    refine ⟨g, fun k hk y hy => hg y ?_, fun k hk => hgf.mono fun y hy => mem_iUnion₂.2 ⟨k, hk, hy⟩⟩
    rcases hk.lt_or_eq with hk | rfl
    · exact Or.inl (mem_iUnion₂.2 ⟨k, hk, hy⟩)
    · exact Or.inr hy
  refine ⟨f, fun i y hy hyw => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.1 (hsL (mem_iUnion_of_mem i hy))
  exact (hf n y hn).self_of_nhds hyw

end IsTwoSidedAtlas

end HigherFusion

end
