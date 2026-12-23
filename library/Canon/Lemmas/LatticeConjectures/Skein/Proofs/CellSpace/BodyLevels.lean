import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarBodyFamily

/-!
# The bodies of the levels in a drawn ribbon graph

At each level from `5 / 8` to `11 / 16` the bodies of the vertices and of the edges of a drawing
form a compact set with an open part. These sets grow with the level, and a point of the closed
one is outside the open one exactly when it lies on an outer face of one of the boxes.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.IsMouth`: the open mouths in the box of a vertex.

## Main results

* `LatticeConjectures.Skein.ThickGraph.vertexMap_bodyPoint_notMem`,
  `LatticeConjectures.Skein.ThickGraph.bandMap_bandPoint_notMem`: the outer faces.
* `LatticeConjectures.Skein.ThickGraph.exists_level`: every point is on an outer face of one
  level or in the lowest body.
-/

open Set CombinatorialMapB Filter Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The levels have an interval below each of them but the lowest. -/
theorem Ico_subset_bodyLevels {h : ℝ} (hh : h ∈ bodyLevels) : Ico (5 / 8) h ⊆ bodyLevels :=
  fun _ hk => ⟨hk.1, hk.2.le.trans hh.2⟩

/-- A point of an open body of a vertex is in the closed body of a lower level. -/
theorem exists_lower_bodySet {h : ℝ} (hh : h ∈ bodyLevels) (h58 : 5 / 8 < h) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ bodySetOpen h) : ∃ k ∈ Ico (5 / 8) h, p ∈ bodySet k := by
  obtain ⟨hx, hy, hz, ht⟩ := hp
  have hne : (𝓝[Ico (5 / 8) h] h).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h58.ne]
    exact right_mem_Icc.2 h58.le
  have htend : Tendsto (fun k => bodyTop k p.2.2) (𝓝[Ico (5 / 8) h] h)
      (𝓝 (bodyTop h p.2.2)) := by
    have hc := continuousOn_bodyTop (h, p.2.2) ⟨hh, (abs_lt.1 hz).1.le, (abs_lt.1 hz).2.le⟩
    refine Tendsto.comp (g := fun q : ℝ × ℝ => bodyTop q.1 q.2) (f := fun k => (k, p.2.2)) hc ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (continuous_id.prodMk continuous_const).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hz)] with k hk hk'
      exact ⟨Ico_subset_bodyLevels hh hk, (abs_lt.1 hk').1.le, (abs_lt.1 hk').2.le⟩
  have hid : Tendsto (fun k : ℝ => k) (𝓝[Ico (5 / 8) h] h) (𝓝 h) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto bodyMargin (𝓝[Ico (5 / 8) h] h) (𝓝 (bodyMargin h)) :=
    ((continuous_id.sub continuous_const).tendsto h).comp hid
  obtain ⟨k, hk, h₁, h₂, h₃, h₄⟩ := ((eventually_mem_nhdsWithin).and
    ((((tendsto_const_nhds.add hm).eventually_const_lt hx).and
      (((tendsto_const_nhds.add hm).neg.eventually_lt_const hy).and
        ((hid.eventually_const_lt hz).and (htend.eventually_const_lt ht)))))).exists
  exact ⟨k, hk, h₁.le, h₂.le, h₃.le, h₄.le⟩

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ)

/-- A point in an open mouth in the coordinates of the box of the vertex `v`. -/
def IsMouth (v : V) (c : ℝ × ℝ × ℝ) : Prop :=
  c.2.1 = 1 ∧ |c.2.2| < 1 ∧ ∃ d, Γ.vert d = v ∧ |c.1 - legPosition Γ G.base d| < 7 / 32

variable {G} {h h' : ℝ}

/-- The box of a vertex is drawn continuously at each level. -/
theorem continuousOn_vertexPoint (v : V) :
    ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => G.vertexMap v (bodyPoint a.1 a.2))
      (bodyLevels ×ˢ bodyBox) :=
  (G.vertexMap_positive v).contDiffOn.continuousOn.comp
    (continuousOn_bodyPoint.mono (prod_mono Subset.rfl (subset_univ _)))
    fun a ha => bodySet_subset_vertexDom ha.1
      ((image_bodyPoint ha.1).1 ▸ mem_image_of_mem (bodyPoint a.1) ha.2)

/-- The box of an edge is drawn continuously at each level. -/
theorem continuousOn_edgePoint (e : E) :
    ContinuousOn (fun a : ℝ × ℝ × ℝ × ℝ => G.bandMap e (bandPoint a.1 a.2))
      (bodyLevels ×ˢ bandBox) :=
  (G.bandMap_positive e).contDiffOn.continuousOn.comp
    (continuousOn_bandPoint.mono (prod_mono Subset.rfl (subset_univ _)))
    fun a ha => bandSet_subset_bandDom ha.1
      ((image_bandPoint ha.1).1 ▸ mem_image_of_mem (bandPoint a.1) ha.2)

/-- The closed body is the image of the boxes. -/
theorem mem_closedBodyAt_iff (hh : h ∈ bodyLevels) {p : ℝ × ℝ × ℝ} :
    p ∈ G.closedBodyAt h ↔
      (∃ v, ∃ c ∈ bodyBox, G.vertexMap v (bodyPoint h c) = p) ∨
        ∃ e, ∃ c ∈ bandBox, G.bandMap e (bandPoint h c) = p := by
  simp only [G.closedBodyAt_eq hh, mem_union, mem_iUnion, ← (image_bodyPoint hh).1,
    ← (image_bandPoint hh).1, image_image, mem_image]

/-- The inner points of the box of an edge with the open sides at its ends are in the body. -/
theorem bandMap_bandPoint_mem (hh : h ∈ bodyLevels) (e : E) {c : ℝ × ℝ × ℝ}
    (hτ : c.1 ∈ Icc (0 : ℝ) 1) (hu : |c.2.1| < 7 / 8) (hζ : |c.2.2| < 1) :
    G.bandMap e (bandPoint h c) ∈ G.bodyAt h := by
  have hh' := bodyLevels_subset hh
  have hz := abs_lt.1 hζ
  obtain ⟨hr₁, hr₂⟩ := bodyRise_mem hh' ⟨hz.1.le, hz.2.le⟩
  obtain ⟨τ₀, τ₁⟩ := hτ
  rw [G.bodyAt_eq hh]
  refine Or.inr (mem_iUnion.2 ⟨e, _, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩)
  · simp only [bandPoint]; nlinarith
  · simp only [bandPoint]; nlinarith
  · exact (image_band_across hh).2.2.subset (mem_image_of_mem _ (abs_lt.1 hu))
  · exact (image_bodyHeight hh').2.subset (mem_image_of_mem _ hz)

/-- An open mouth is in the body. -/
theorem vertexMap_bodyPoint_mem (hh : h ∈ bodyLevels) {v : V} {c : ℝ × ℝ × ℝ}
    (hc : G.IsMouth v c) : G.vertexMap v (bodyPoint h c) ∈ G.bodyAt h := by
  obtain ⟨x, y, ζ⟩ := c
  obtain ⟨rfl : y = 1, hζ, d, rfl, hx⟩ := hc
  obtain ⟨hx₁, hx₂⟩ := abs_lt.1 hx
  dsimp only at hζ hx₁ hx₂
  have hζ' : ζ ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.1 hζ).1.le, (abs_lt.1 hζ).2.le⟩
  rcases (Γ.edge_eq_iff d (G.tail (Γ.edge d))).1 (G.edge_tail _).symm with ht | ht
  · set u := -4 * (x - legPosition Γ G.base d) with hu
    have hu' : |u| < 7 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    have := G.bandMap_bandPoint_tail hh (u := u) ⟨by linarith, by linarith⟩ hζ' (Γ.edge d)
    rw [ht, show legPosition Γ G.base d - u / 4 = x by rw [hu]; ring] at this
    rw [← this]
    exact bandMap_bandPoint_mem hh _ ⟨le_rfl, zero_le_one⟩ hu' hζ
  · set u := 4 * (x - legPosition Γ G.base d) with hu
    have hu' : |u| < 7 / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
    have := G.bandMap_bandPoint_head hh (u := u) ⟨by linarith, by linarith⟩ hζ' (Γ.edge d)
    rw [ht, Γ.flip_flip, show legPosition Γ G.base d + u / 4 = x by rw [hu]; ring] at this
    rw [← this]
    exact bandMap_bandPoint_mem hh _ ⟨zero_le_one, le_rfl⟩ hu' hζ

/-- The inner points of the box of a vertex are in the body. -/
theorem vertexMap_bodyPoint_mem_of_open (hh : h ∈ bodyLevels) (v : V) {c : ℝ × ℝ × ℝ}
    (hc : c ∈ bodyBoxOpen) : G.vertexMap v (bodyPoint h c) ∈ G.bodyAt h := by
  rw [G.bodyAt_eq hh]
  exact Or.inl (mem_iUnion.2
    ⟨v, _, (image_bodyPoint hh).2.subset (mem_image_of_mem _ hc), rfl⟩)

/-- The faces of the box of a vertex off the open mouths are outside the body. -/
theorem vertexMap_bodyPoint_notMem (hh : h ∈ bodyLevels) {v : V} {c : ℝ × ℝ × ℝ}
    (hc : c ∈ bodyBox) (hopen : c ∉ bodyBoxOpen) (hmouth : ¬ G.IsMouth v c) :
    G.vertexMap v (bodyPoint h c) ∉ G.bodyAt h := by
  have hh' := bodyLevels_subset hh
  have hdom : bodyPoint h c ∈ vertexDom :=
    bodySet_subset_vertexDom hh ((image_bodyPoint hh).1 ▸ mem_image_of_mem _ hc)
  rw [G.bodyAt_eq hh]
  rintro (hp | hp)
  · obtain ⟨w, q, hq, hwq⟩ := mem_iUnion.1 hp
    have hqdom : q ∈ vertexDom :=
      bodySet_subset_vertexDom hh ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
    obtain rfl : w = v := by
      by_contra hne
      exact Set.disjoint_left.1 (G.vertexMap_disjoint hne) (mem_image_of_mem _ hqdom)
        (hwq ▸ mem_image_of_mem _ hdom)
    obtain rfl := (G.vertexMap_positive w).injOn hqdom hdom hwq
    obtain ⟨c', hc', hcc'⟩ := (image_bodyPoint hh).2.symm.subset hq
    exact hopen (injOn_bodyPoint hh ⟨Ioo_subset_Icc_self hc'.1, Ioo_subset_Icc_self hc'.2.1,
      Ioo_subset_Icc_self hc'.2.2⟩ hc hcc' ▸ hc')
  obtain ⟨e, q, hq, heq⟩ := mem_iUnion.1 hp
  obtain ⟨x, y, ζ⟩ := c
  obtain ⟨hx, hy, hζ⟩ := hc
  dsimp only at hx hy hζ
  obtain ⟨hr₁, hr₂⟩ := bodyRise_mem hh' hζ
  have hqd := bandSlab_subset_bandDom hh hq
  obtain ⟨⟨hq₁, hq₁'⟩, hu, hz⟩ := hq
  obtain ⟨d, hd, hxu, hzd, hyd⟩ : ∃ d, Γ.vert d = v ∧
      |(bodyPoint h (x, y, ζ)).1 - legPosition Γ G.base d| < (7 / 8 + bodyMargin h) / 4 ∧
      (bodyPoint h (x, y, ζ)).2.2 ∈ Ioo (-h) h ∧ 1 < (bodyPoint h (x, y, ζ)).2.1 := by
    rcases G.overlap e q hqd v _ hdom heq with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · rw [G.bandMap_start e q hqd hlt] at heq
      have he := (G.vertexMap_positive _).injOn ?_ hdom heq
      · refine ⟨G.tail e, rfl, ?_, ?_, ?_⟩ <;> rw [← he]
        · exact abs_lt.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
        · exact hz
        · dsimp only; linarith
      · have hpos : legPosition Γ G.base (G.tail e) ∈ Icc (-1 : ℝ) 1 := by
          unfold legPosition; split_ifs <;> norm_num
        exact ⟨⟨by linarith [hqd.2.1.2, hpos.1], by linarith [hqd.2.1.1, hpos.2]⟩,
          ⟨by linarith, by linarith⟩, hqd.2.2⟩
    · rw [G.bandMap_end e q hqd hlt] at heq
      have he := (G.vertexMap_positive _).injOn ?_ hdom heq
      · refine ⟨Γ.flip (G.tail e), rfl, ?_, ?_, ?_⟩ <;> rw [← he]
        · exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · exact hz
        · dsimp only; linarith
      · have hpos : legPosition Γ G.base (Γ.flip (G.tail e)) ∈ Icc (-1 : ℝ) 1 := by
          unfold legPosition; split_ifs <;> norm_num
        exact ⟨⟨by linarith [hqd.2.1.1, hpos.1], by linarith [hqd.2.1.2, hpos.2]⟩,
          ⟨by linarith, by linarith⟩, hqd.2.2⟩
  obtain ⟨m₀, m₁⟩ := bodyMargin_mem hh
  simp only [bodyPoint] at hxu hzd hyd
  have hpos3 := legPosition_mem_three (Γ := Γ) G.base d
  have hpos : legPosition Γ G.base d ∈ Icc (-1 : ℝ) 1 := by
    unfold legPosition; split_ifs <;> norm_num
  have hzopen : ζ ∈ Ioo (-1 : ℝ) 1 := by
    obtain ⟨hone, hneg⟩ := bodyHeight_one hh'
    refine ⟨hζ.1.lt_of_ne ?_, hζ.2.lt_of_ne ?_⟩ <;> rintro rfl <;> linarith [hzd.1, hzd.2]
  have hxopen : x ∈ Ioo (-(15 / 8) : ℝ) (15 / 8) := by
    obtain ⟨a, b⟩ := bodyAcross_side h y
    obtain ⟨c₁, c₂⟩ := abs_lt.1 hxu
    refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩ <;> rintro rfl <;>
      linarith [hpos.1, hpos.2]
  have hy1 : y = 1 := by
    by_contra hne
    refine hopen ⟨hxopen, ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne hne⟩, hzopen⟩
    rintro rfl
    rw [(bodyAlong_ends h _).1] at hyd
    linarith
  subst hy1
  refine hmouth ⟨rfl, abs_lt.2 hzopen, d, hd, ?_⟩
  have hmono := strictMono_bodyAcross hh 1
  have hedge : ∀ ξ : ℝ, |ξ| ≤ 7 / 32 → bodyAcross h 1 (legPosition Γ G.base d + ξ) =
      legPosition Γ G.base d + ξ + bodyMargin h * legTent ξ := fun ξ hξ =>
    bodyAcross_mouth h hpos3 hξ
  have e₁ := hedge (7 / 32) (by norm_num)
  have e₂ := hedge (-(7 / 32)) (by norm_num)
  norm_num [legTent] at e₁ e₂
  obtain ⟨c₁, c₂⟩ := abs_lt.1 hxu
  refine abs_lt.2 ⟨?_, ?_⟩
  · by_contra hle
    have := hmono.monotone (show x ≤ legPosition Γ G.base d + -(7 / 32) by
      linarith [not_lt.1 hle])
    linarith
  · by_contra hle
    have := hmono.monotone (show legPosition Γ G.base d + 7 / 32 ≤ x by linarith [not_lt.1 hle])
    linarith

/-- The outer faces of the box of an edge are outside the body. -/
theorem bandMap_bandPoint_notMem (hh : h ∈ bodyLevels) (e : E) {c : ℝ × ℝ × ℝ}
    (hc : c ∈ bandBox) (hface : |c.2.1| = 7 / 8 ∨ |c.2.2| = 1) :
    G.bandMap e (bandPoint h c) ∉ G.bodyAt h := by
  have hh' := bodyLevels_subset hh
  have hset := (image_bandPoint hh).1.subset (mem_image_of_mem (bandPoint h) hc)
  have hdom := bandSet_subset_bandDom hh hset
  obtain ⟨τ, u, ζ⟩ := c
  obtain ⟨hτ, hu, hζ⟩ := hc
  dsimp only at hτ hu hζ hface
  have hcrit : (bandPoint h (τ, u, ζ)).2.1 ∉
        Ioo (-(7 / 8 + bodyMargin h)) (7 / 8 + bodyMargin h) ∨
      (bandPoint h (τ, u, ζ)).2.2 ∉ Ioo (-h) h := by
    rcases hface with hf | hf
    · refine Or.inl fun hmem => ?_
      obtain ⟨hm, -, hopen⟩ := image_band_across hh
      obtain ⟨u', hu', he⟩ := hopen.symm.subset hmem
      obtain rfl := hm.injective he
      exact (abs_lt.2 hu').ne hf
    · refine Or.inr fun hmem => ?_
      obtain ⟨ζ', hζ', he⟩ := (image_bodyHeight hh').2.symm.subset hmem
      obtain rfl := (strictMonoOn_bodyHeight hh').injOn (Ioo_subset_Icc_self hζ') hζ he
      exact (abs_lt.2 hζ').ne hf
  rw [G.bodyAt_eq hh]
  rintro (hp | hp)
  · obtain ⟨v, q, hq, hvq⟩ := mem_iUnion.1 hp
    obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hq
    have hqdom : q ∈ vertexDom :=
      bodySet_subset_vertexDom hh ⟨hq₁.le, hq₂.le, hq₃.le, hq₄.le⟩
    obtain ⟨-, hzle, hτ₀, hτ₁⟩ := hset
    have hT := bodyTop_mem hh' (abs_le.1 hzle)
    rcases G.overlap e _ hdom v q hqdom hvq.symm with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · rw [G.bandMap_start e _ hdom hlt] at hvq
      have he := (G.vertexMap_positive _).injOn hqdom ?_ hvq
      · rw [he] at hq₄
        dsimp only at hq₄
        linarith
      · have hpos : legPosition Γ G.base (G.tail e) ∈ Icc (-1 : ℝ) 1 := by
          unfold legPosition; split_ifs <;> norm_num
        exact ⟨⟨by linarith [hdom.2.1.2, hpos.1], by linarith [hdom.2.1.1, hpos.2]⟩,
          ⟨by linarith [hT.1], by linarith⟩, hdom.2.2⟩
    · rw [G.bandMap_end e _ hdom hlt] at hvq
      have he := (G.vertexMap_positive _).injOn hqdom ?_ hvq
      · rw [he] at hq₄
        dsimp only at hq₄
        linarith
      · have hpos : legPosition Γ G.base (Γ.flip (G.tail e)) ∈ Icc (-1 : ℝ) 1 := by
          unfold legPosition; split_ifs <;> norm_num
        exact ⟨⟨by linarith [hdom.2.1.1, hpos.1], by linarith [hdom.2.1.2, hpos.2]⟩,
          ⟨by linarith [hT.1], by linarith⟩, hdom.2.2⟩
  · obtain ⟨e', q, hq, heq⟩ := mem_iUnion.1 hp
    have hqd := bandSlab_subset_bandDom hh hq
    obtain rfl : e' = e := by
      by_contra hne
      exact Set.disjoint_left.1 (G.bandMap_disjoint hne) (mem_image_of_mem _ hqd)
        (heq ▸ mem_image_of_mem _ hdom)
    obtain rfl := (G.bandMap_positive e').injOn hqd hdom heq
    exact hcrit.elim (fun h => h hq.2.1) fun h => h hq.2.2

/-- A point of the open body of a level above the lowest is in a lower closed body. -/
theorem exists_lower_level (hh : h ∈ bodyLevels) (h58 : 5 / 8 < h) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ G.bodyAt h) : ∃ k ∈ Ico (5 / 8) h, p ∈ G.closedBodyAt k := by
  rw [G.bodyAt_eq hh] at hp
  rcases hp with hp | hp
  · obtain ⟨v, q, hq, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨k, hk, hq'⟩ := exists_lower_bodySet hh h58 hq
    refine ⟨k, hk, ?_⟩
    rw [G.closedBodyAt_eq (Ico_subset_bodyLevels hh hk)]
    exact Or.inl (mem_iUnion.2 ⟨v, q, hq', rfl⟩)
  · obtain ⟨e, q, ⟨hq₁, hu, hz⟩, rfl⟩ := mem_iUnion.1 hp
    set r := max (5 / 8) (max |q.2.2| (|q.2.1| - 1 / 4)) with hr
    have hlt : r < h := by
      refine max_lt h58 (max_lt (abs_lt.2 hz) ?_)
      have := abs_lt.2 hu
      simp only [bodyMargin] at this
      linarith
    set k := (r + h) / 2 with hk
    have hr₁ : 5 / 8 ≤ r := le_max_left _ _
    have hr₂ : |q.2.2| ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have hr₃ : |q.2.1| - 1 / 4 ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hkI : k ∈ Ico (5 / 8) h := ⟨by linarith, by linarith⟩
    have hkL := Ico_subset_bodyLevels hh hkI
    refine ⟨k, hkI, bodyAt_subset_closedBodyAt (bodyLevels_subset hkL) ?_⟩
    rw [G.bodyAt_eq hkL]
    refine Or.inr (mem_iUnion.2 ⟨e, q, ⟨hq₁, abs_lt.1 ?_, abs_lt.1 (by linarith)⟩, rfl⟩)
    simp only [bodyMargin]
    linarith

/-- **Every point of a closed body is in the lowest one or outside the open one of a level up to
it whose closed body holds it.** -/
theorem exists_level [Finite V] [Finite E] (hh : h ∈ bodyLevels) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ G.closedBodyAt h) :
    ∃ k ∈ Icc (5 / 8) h, p ∈ G.closedBodyAt k ∧ (k = 5 / 8 ∨ p ∉ G.bodyAt k) := by
  have hcV : ∀ v, IsCompact (Prod.fst '' (Icc (5 / 8 : ℝ) h ×ˢ bodyBox ∩
      (fun a : ℝ × ℝ × ℝ × ℝ => G.vertexMap v (bodyPoint a.1 a.2)) ⁻¹' {p})) := fun v => by
    have hK : IsCompact (Icc (5 / 8 : ℝ) h ×ˢ bodyBox) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    exact (hK.of_isClosed_subset (((continuousOn_vertexPoint v).mono
      (prod_mono (fun k hk => ⟨hk.1, hk.2.trans hh.2⟩) Subset.rfl)).preimage_isClosed_of_isClosed
        hK.isClosed isClosed_singleton) inter_subset_left).image continuous_fst
  have hcE : ∀ e, IsCompact (Prod.fst '' (Icc (5 / 8 : ℝ) h ×ˢ bandBox ∩
      (fun a : ℝ × ℝ × ℝ × ℝ => G.bandMap e (bandPoint a.1 a.2)) ⁻¹' {p})) := fun e => by
    have hK : IsCompact (Icc (5 / 8 : ℝ) h ×ˢ bandBox) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    exact (hK.of_isClosed_subset (((continuousOn_edgePoint e).mono
      (prod_mono (fun k hk => ⟨hk.1, hk.2.trans hh.2⟩) Subset.rfl)).preimage_isClosed_of_isClosed
        hK.isClosed isClosed_singleton) inter_subset_left).image continuous_fst
  let S : Set ℝ := {k | k ∈ Icc (5 / 8) h ∧ p ∈ G.closedBodyAt k}
  have hS : IsCompact S := by
    convert IsCompact.union (isCompact_iUnion hcV) (isCompact_iUnion hcE) using 1
    ext k
    simp only [S, mem_ofPred_eq, mem_union, mem_iUnion, mem_image, mem_inter_iff, mem_prod,
      mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hk, hmem⟩
      exact ((mem_closedBodyAt_iff ⟨hk.1, hk.2.trans hh.2⟩).1 hmem).imp
        (fun ⟨v, c, hc, he⟩ => ⟨v, (k, c), ⟨⟨hk, hc⟩, he⟩, rfl⟩)
        (fun ⟨e, c, hc, he⟩ => ⟨e, (k, c), ⟨⟨hk, hc⟩, he⟩, rfl⟩)
    · rintro (⟨v, a, ⟨⟨hk, hc⟩, he⟩, rfl⟩ | ⟨e, a, ⟨⟨hk, hc⟩, he⟩, rfl⟩)
      · exact ⟨hk, (mem_closedBodyAt_iff ⟨hk.1, hk.2.trans hh.2⟩).2 (Or.inl ⟨v, _, hc, he⟩)⟩
      · exact ⟨hk, (mem_closedBodyAt_iff ⟨hk.1, hk.2.trans hh.2⟩).2 (Or.inr ⟨e, _, hc, he⟩)⟩
  have hne : S.Nonempty := ⟨h, ⟨hh.1, le_rfl⟩, hp⟩
  obtain ⟨⟨hk, hmem⟩, hleast⟩ := hS.isLeast_sInf hne
  refine ⟨sInf S, hk, hmem, ?_⟩
  rcases hk.1.eq_or_lt with he | hlt
  · exact Or.inl he.symm
  refine Or.inr fun hopen => ?_
  obtain ⟨k, hk', hpk⟩ := exists_lower_level ⟨hk.1, hk.2.trans hh.2⟩ hlt hopen
  exact (not_le.2 hk'.2) (hleast ⟨⟨hk'.1, hk'.2.le.trans hk.2⟩, hpk⟩)

end ThickGraph

end LatticeConjectures.Skein
