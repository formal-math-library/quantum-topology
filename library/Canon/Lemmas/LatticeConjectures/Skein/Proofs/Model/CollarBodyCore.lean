/-
The bodies inside the collar and the core of a drawn thickened ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarBody
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Compression

/-!
# The bodies and the core

The compression of the region keeps each body, every point of a body is joined to the core inside
the body, and the core joins the two ends of each edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.mapsTo_compress_bodyAt`: compression keeps the bodies.
* `LatticeConjectures.Skein.ThickGraph.exists_isPreconnected_bodyAt`: a body is joined to the core.
* `LatticeConjectures.Skein.ThickGraph.exists_isPreconnected_core`: the core joins the ends of
  each edge with its middle.
-/

open CombinatorialMapB Set Function RibbonGraphB Real
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The rounded side reaches further where it is lower. -/
theorem sideReach_le_of_abs_le {h a b : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (he : |sideHeight h b| ≤ |sideHeight h a|) :
    sideReach h a ≤ sideReach h b := by
  wlog ha₀ : a ≤ 0 generalizing a
  · have := this (a := -a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by rwa [sideHeight, sideHeight, roll_neg, squash_neg, abs_neg, ← sideHeight, ← sideHeight])
      (by linarith [not_le.1 ha₀])
    rwa [sideReach, roll_neg, ← sideReach] at this
  wlog hb₀ : b ≤ 0 generalizing b
  · have := this (b := -b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      (by rwa [sideHeight, sideHeight, roll_neg, squash_neg, abs_neg, ← sideHeight, ← sideHeight])
      (by linarith [not_le.1 hb₀])
    rwa [sideReach, sideReach, roll_neg, ← sideReach, ← sideReach] at this
  have hρ := height_pos hh
  have hnn : ∀ {c : ℝ}, c ≤ 0 → 0 ≤ sideHeight h c := fun {c} hc => by
    rw [sideHeight, ← squash_zero]
    refine strictMono_squash.monotone (mul_nonneg hρ.le (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩))
    · linarith [(turning_mem_Icc c).1, pi_pos]
    · rw [← turning_zero]; exact monotone_turning hc
  rw [abs_of_nonneg (hnn hb₀), abs_of_nonneg (hnn ha₀), sideHeight, sideHeight,
    strictMono_squash.le_iff_le] at he
  simp only [roll] at he
  have hcos := le_of_mul_le_mul_left he hρ
  have hT : turning a ≤ turning b := le_of_not_gt fun hlt =>
    (cos_lt_cos_of_nonneg_of_le_pi (turning_mem_Icc b).1 (turning_mem_Icc a).2 hlt).not_ge hcos
  have hab : a ≤ b := (strictMonoOn_turning.le_iff_le ha hb).1 hT
  have hs : sin (turning a) ≤ sin (turning b) := by
    refine sin_le_sin_of_le_of_le_pi_div_two (by linarith [(turning_mem_Icc a).1, pi_pos]) ?_ hT
    rw [← turning_zero]
    exact monotone_turning hb₀
  refine add_le_add le_rfl (strictMono_squash.monotone ?_)
  simp only [roll]
  nlinarith [mul_le_mul_of_nonneg_left hs hρ.le]

/-- The compression of a vertex chart keeps the part of each body in it. -/
theorem mapsTo_vertexShrink_bodyVertexDom {ε h : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    MapsTo (vertexShrink ε t) (bodyVertexDom h) (bodyVertexDom h) := by
  rintro p ⟨hx, hy, a, ha, hz, hya⟩
  have hW : (1 : ℝ) ≤ bodyWidth h := by simp only [bodyWidth]; linarith [(bodySpread_mem hh).1]
  have hk := flattenFactor_pos h₀ hε t
  have hk' := (flattenFactor_mem hε t).2
  have hzb := abs_lt.1 (abs_sideHeight_lt hh ha)
  obtain ⟨b, hb, hbe⟩ := exists_sideHeight_eq hh (z := flattenFactor ε t * p.2.2)
    (mul_mem_Ioo hk hk' (by rw [hz]; exact hzb))
  have hle : sideReach h a ≤ sideReach h b := by
    refine sideReach_le_of_abs_le hh (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) ?_
    rw [hbe, hz, abs_mul, abs_of_pos hk]
    exact mul_le_of_le_one_left (abs_nonneg _) hk'
  have hpos := five_quarters_lt_sideReach hh (Ioo_subset_Icc_self hb)
  obtain ⟨hn, hp⟩ := pullHeight_bounds t p.1 p.2.1
  refine ⟨pullAcross_mem h₀ hε hW hx t, ?_, b, hb, hbe.symm, ?_⟩
  · simp only [vertexShrink]
    rcases lt_or_ge p.2.1 0 with h' | h'
    · exact hy.trans_le (hn h').1
    · exact lt_of_lt_of_le (by simp only [bodyBottom]; linarith [(bodySpread_mem hh).1]) (hp h').1
  · simp only [vertexShrink]
    rcases lt_or_ge p.2.1 0 with h' | h'
    · linarith [(hn h').2]
    · linarith [(hp h').2]

/-- The part of a body in a vertex chart is the image of a box. -/
theorem bodyVertexDom_eq_image {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    bodyVertexDom h =
      bodyParam h '' (Ioo (-bodyWidth h) (bodyWidth h) ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 1) := by
  have hlow : ∀ {a : ℝ}, a ∈ Ioo (-1 : ℝ) 1 → bodyBottom h < sideReach h a := fun ha => by
    have := five_quarters_lt_sideReach hh (Ioo_subset_Icc_self ha)
    simp only [bodyBottom]; linarith [(bodySpread_mem hh).1]
  ext p
  constructor
  · rintro ⟨hx, hy, a, ha, hz, hya⟩
    have hb := hlow ha
    refine ⟨(p.1, a, (p.2.1 - bodyBottom h) / (sideReach h a - bodyBottom h)), ⟨hx, ha,
      div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ hz.symm)
    simp only [bodyParam]
    field_simp [(sub_pos.2 hb).ne']
    ring
  · rintro ⟨⟨x, a, s⟩, ⟨hx, ha, hs₀, hs₁⟩, rfl⟩
    have hb := hlow ha
    dsimp only at hs₀ hs₁
    refine ⟨hx, ?_, a, ha, rfl, ?_⟩ <;> simp only [bodyParam] <;> nlinarith

/-- The part of a body in a vertex chart is connected. -/
theorem isPreconnected_bodyVertexDom {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    IsPreconnected (bodyVertexDom h) := by
  rw [bodyVertexDom_eq_image hh]
  refine (((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPreconnected.image _
    (Continuous.continuousOn ?_))
  obtain ⟨c₁, c₂⟩ := continuous_side h
  have hs : Continuous fun c : ℝ × ℝ × ℝ => c.2.2 := continuous_snd.comp continuous_snd
  have ha : Continuous fun c : ℝ × ℝ × ℝ => c.2.1 := continuous_fst.comp continuous_snd
  exact continuous_fst.prodMk ((((continuous_const.sub hs).mul continuous_const).add
    (hs.mul (c₂.comp ha))).prodMk (c₁.comp ha))

/-- The middle of a band lies in the core of the band. -/
theorem bandMiddle_mem : ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) ∈ bandCoreDom :=
  ⟨by constructor <;> norm_num, by constructor <;> norm_num, by constructor <;> norm_num⟩

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {G : ThickGraph Γ}

/-- The compression keeps each body. -/
theorem mapsTo_compress_bodyAt {ε h : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1) (hh : h ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : MapsTo (G.compress ε t) (G.bodyAt h) (G.bodyAt h) :=
  G.mapsTo_compress h₀ hε (bodyVertexDom_subset hh) (bodyBandDom_subset hh)
    (mapsTo_vertexShrink_bodyVertexDom h₀ hε hh t) fun _ hq => bandShrink_mem h₀ hε hq t

/-- Every point of a body is joined to the core inside the body. -/
theorem exists_isPreconnected_bodyAt {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ G.bodyAt h) :
    ∃ S ⊆ G.bodyAt h, IsPreconnected S ∧ y ∈ S ∧ (S ∩ G.core).Nonempty := by
  have hbox : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ vertexCoreDom :=
    ⟨by constructor <;> norm_num, by constructor <;> norm_num, by constructor <;> norm_num⟩
  rcases hy with hy | hy <;> obtain ⟨i, hy⟩ := mem_iUnion.1 hy
  · refine ⟨_, fun _ hw => Or.inl (mem_iUnion.2 ⟨i, hw⟩),
      (isPreconnected_bodyVertexDom hh).image _
        ((G.vertexMap_positive i).contDiffOn.continuousOn.mono (bodyVertexDom_subset hh)), hy,
      G.vertexMap i (0, 0, 0), mem_image_of_mem _ ⟨⟨?_, ?_⟩, ?_, ?_⟩, G.vertexMap_mem_core hbox⟩
    · simp only [bodyWidth]; linarith [(bodySpread_mem hh).1]
    · simp only [bodyWidth]; linarith [(bodySpread_mem hh).1]
    · simp only [bodyBottom]; linarith [(bodySpread_mem hh).1]
    · obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh (z := 0)
        ⟨by linarith [hh.1], hh.1⟩
      exact ⟨a, ha, hae.symm, lt_trans (by norm_num)
        (five_quarters_lt_sideReach hh (Ioo_subset_Icc_self ha))⟩
  · refine ⟨_, fun _ hw => Or.inr (mem_iUnion.2 ⟨i, hw⟩),
      ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPreconnected.image _
        ((G.bandMap_positive i).contDiffOn.continuousOn.mono (bodyBandDom_subset hh)), hy,
      G.bandMap i (1 / 2, 0, 0), mem_image_of_mem _ ?_, G.bandMap_mem_core bandMiddle_mem⟩
    exact ⟨by constructor <;> norm_num,
      ⟨by simp only [bodyBreadth]; linarith [(bodySpread_mem hh).1],
      by simp only [bodyBreadth]; linarith [(bodySpread_mem hh).1]⟩,
      ⟨by linarith [hh.1], hh.1⟩⟩

/-- The core joins the two ends of each edge with its middle. -/
theorem exists_isPreconnected_core (G : ThickGraph Γ) (d : D) :
    ∃ S ⊆ G.core, IsPreconnected S ∧ G.vertexMap (Γ.vert d) '' vertexCoreDom ⊆ S ∧
      G.vertexMap (Γ.vert (Γ.flip d)) '' vertexCoreDom ⊆ S ∧
      G.bandMap (Γ.edge d) '' bandCoreDom ⊆ S := by
  set e := Γ.edge d
  set A := fun v => G.vertexMap v '' vertexCoreDom
  set B := G.bandMap e '' bandCoreDom
  have hA : ∀ v, IsPreconnected (A v) := fun v =>
    ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPreconnected.image _
      ((G.vertexMap_positive v).contDiffOn.continuousOn.mono vertexCoreDom_subset)
  have hB : IsPreconnected B :=
    ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPreconnected.image _
      ((G.bandMap_positive e).contDiffOn.continuousOn.mono bandCoreDom_subset)
  have hpos : ∀ c : D, legPosition Γ G.base c ∈ Icc (-1 : ℝ) 1 := fun c => by
    unfold legPosition; split_ifs <;> norm_num
  have hin : ∀ c : D, ((legPosition Γ G.base c, 9 / 8, 0) : ℝ × ℝ × ℝ) ∈ vertexCoreDom := fun c =>
    ⟨⟨by linarith [(hpos c).1], by linarith [(hpos c).2]⟩, by constructor <;> norm_num,
      by constructor <;> norm_num⟩
  have hmid : ∀ s ∈ Ioo (0 : ℝ) 1, ((s, 0, 0) : ℝ × ℝ × ℝ) ∈ bandCoreDom := fun s hs =>
    ⟨hs, by constructor <;> norm_num, by constructor <;> norm_num⟩
  have h₁ : (A (Γ.vert (G.tail e)) ∩ B).Nonempty := by
    refine ⟨_, mem_image_of_mem _ (hin (G.tail e)), (1 / 32, 0, 0),
      hmid _ (by constructor <;> norm_num), ?_⟩
    rw [G.bandMap_start e _ (bandCoreDom_subset (hmid _ (by constructor <;> norm_num)))
      (by norm_num)]
    norm_num
  have h₂ : (B ∩ A (Γ.vert (Γ.flip (G.tail e)))).Nonempty := by
    refine ⟨_, ⟨(31 / 32, 0, 0), hmid _ (by constructor <;> norm_num), ?_⟩,
      mem_image_of_mem _ (hin (Γ.flip (G.tail e)))⟩
    rw [G.bandMap_end e _ (bandCoreDom_subset (hmid _ (by constructor <;> norm_num)))
      (by norm_num)]
    norm_num
  refine ⟨A (Γ.vert (G.tail e)) ∪ B ∪ A (Γ.vert (Γ.flip (G.tail e))), ?_, ?_, ?_, ?_,
    subset_union_right.trans subset_union_left⟩
  · rintro w ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    exacts [G.vertexMap_mem_core hp, G.bandMap_mem_core hp, G.vertexMap_mem_core hp]
  · exact ((hA _).union' h₁ hB).union'
      (h₂.mono (inter_subset_inter_left _ subset_union_right)) (hA _)
  all_goals
    rcases (Γ.edge_eq_iff d (G.tail e)).1 (G.edge_tail e).symm with hd | hd <;>
      first
      | (rw [hd]; exact subset_union_left.trans subset_union_left)
      | (rw [hd, Γ.flip_flip]; exact subset_union_right)
      | (rw [hd]; exact subset_union_right)

end ThickGraph

end LatticeConjectures.Skein
