/-
The rounded bodies inside the collar of a drawn thickened ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarLoop

/-!
# The bodies inside the collar

For a level `h` the body of level `h` is the slab of height `h` about the drawn surface, cut flat
at the far sides and rounded between the legs along the roll of radius `height h`. The collars
meet it exactly in their points of height below `h`, and the closure of a body lies in every
higher one.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.bodyAt`: the body of a level.
* `LatticeConjectures.Skein.ThickGraph.closedBodyAt`: a compact set between it and the higher
  ones.
* `LatticeConjectures.Skein.ThickGraph.collarBody`: the body of level `5 / 8`.

## Main results

* `LatticeConjectures.Skein.ThickGraph.core_subset_bodyAt`: the bodies contain the core.
* `LatticeConjectures.Skein.ThickGraph.isCompact_closedBodyAt`,
  `LatticeConjectures.Skein.ThickGraph.closedBodyAt_subset_bodyAt`: the margins.
-/

open CombinatorialMapB Set RibbonGraphB Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The height of the body of level `h` at a parameter of its rounded side. -/
def sideHeight (h a : ℝ) : ℝ :=
  squash (roll (height h) a).2

/-- The reach of the body of level `h` at a parameter of its rounded side. -/
def sideReach (h a : ℝ) : ℝ :=
  1 + squash (roll (height h) a).1

/-- The growth of the flat sides of a body with its level: it increases strictly, is small, and is
`h - 5 / 8` between the levels `5 / 8` and `11 / 16`. -/
def bodySpread (h : ℝ) : ℝ :=
  max ((h - 5 / 8) / 16) (min (h - 5 / 8) (h / 16 + 5 / 256))

/-- The half width of the body of level `h` in a vertex chart. -/
def bodyWidth (h : ℝ) : ℝ :=
  15 / 8 + bodySpread h

/-- The lower end of the body of level `h` in a vertex chart. -/
def bodyBottom (h : ℝ) : ℝ :=
  -(3 / 4 + bodySpread h)

/-- The half width of the body of level `h` in an edge chart. -/
def bodyBreadth (h : ℝ) : ℝ :=
  7 / 8 + bodySpread h

/-- The part of the body of level `h` in a vertex chart. -/
def bodyVertexDom (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (-bodyWidth h) (bodyWidth h) ∧ bodyBottom h < p.2.1 ∧
    ∃ a ∈ Ioo (-1 : ℝ) 1, p.2.2 = sideHeight h a ∧ p.2.1 < sideReach h a}

/-- The part of the body of level `h` in an edge chart. -/
def bodyBandDom (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-bodyBreadth h) (bodyBreadth h) ×ˢ Ioo (-h) h

/-- The point of the closed body of level `h` in a vertex chart with given parameters. -/
def bodyParam (h : ℝ) (c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (c.1, (1 - c.2.2) * bodyBottom h + c.2.2 * sideReach h c.2.1, sideHeight h c.2.1)

/-- The closed part of the body of level `h` in a vertex chart. -/
def closedVertexDom (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  bodyParam h '' (Icc (-bodyWidth h) (bodyWidth h) ×ˢ Icc (-1) 1 ×ˢ Icc 0 1)

/-- The middle of the closed body of level `h` in an edge chart. -/
def closedBandDom (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (1 / 16) (15 / 16) ×ˢ Icc (-bodyBreadth h) (bodyBreadth h) ×ˢ Icc (-h) h

/-- The growth of the flat sides increases strictly. -/
theorem strictMono_bodySpread : StrictMono bodySpread := fun h h' hlt =>
  max_lt_max (by linarith) (min_lt_min (by linarith) (by linarith))

/-- The growth of the flat sides is small. -/
theorem bodySpread_mem {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    bodySpread h ∈ Ioo (-1 / 25 : ℝ) (1 / 12) := by
  refine ⟨lt_max_of_lt_left (by linarith [hh.1]), max_lt (by linarith [hh.2]) ?_⟩
  exact min_lt_of_right_lt (by linarith [hh.2])

/-- Between the levels `5 / 8` and `11 / 16` the growth of the flat sides is linear. -/
theorem bodySpread_eq {h : ℝ} (hh : h ∈ Icc (5 / 8 : ℝ) (11 / 16)) :
    bodySpread h = h - 5 / 8 := by
  rw [bodySpread, min_eq_left (by linarith [hh.2]), max_eq_right (by linarith [hh.1])]

/-- The rounded side varies continuously. -/
theorem continuous_side (h : ℝ) : Continuous (sideHeight h) ∧ Continuous (sideReach h) := by
  have hs : Continuous squash := (contDiff_squash (n := 0)).continuous
  have ht : Continuous turning := (contDiff_turning (n := 0)).continuous
  constructor
  · exact hs.comp (continuous_const.mul (continuous_cos.comp ht))
  · exact continuous_const.add (hs.comp ((continuous_const.sub (continuous_id.pow 2)).add
      (continuous_const.mul (continuous_sin.comp ht))))

/-- The rounded side starts beyond `5 / 4`. -/
theorem five_quarters_lt_sideReach {h a : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (-1 : ℝ) 1) :
    5 / 4 < sideReach h a := by
  have h₁ : squash 1 = 1 / 2 := by
    rw [squash, arctan_one]
    field_simp
    norm_num
  have h₂ : (1 : ℝ) ≤ (roll (height h) a).1 := by
    have := le_roll_fst (height_pos hh).le a
    nlinarith [ha.1, ha.2]
  have := strictMono_squash.monotone h₂
  unfold sideReach
  linarith

/-- A level below the top is met by the rounded side. -/
theorem exists_sideHeight_eq {h z : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (-h) h) :
    ∃ a ∈ Ioo (-1 : ℝ) 1, sideHeight h a = z := by
  have e₁ : sideHeight h (-1) = h := by
    rw [sideHeight, roll_of_le le_rfl, squash_height ⟨by linarith [hh.1], hh.2⟩]
  have e₂ : sideHeight h 1 = -h := by
    rw [sideHeight, roll_of_ge le_rfl, squash_neg, squash_height ⟨by linarith [hh.1], hh.2⟩]
  exact intermediate_value_Ioo' (by norm_num) (continuous_side h).1.continuousOn
    (by rw [e₁, e₂]; exact hz)

/-- The rounded side stays within its level. -/
theorem abs_sideHeight_le {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (a : ℝ) : |sideHeight h a| ≤ h := by
  have hρ := height_pos hh
  have hb := abs_le.1 (abs_cos_le_one (turning a))
  have he := squash_height (r := h) ⟨by linarith [hh.1], hh.2⟩
  rw [abs_le]
  constructor
  · have := strictMono_squash.monotone (show -height h ≤ (roll (height h) a).2 by
      simp only [roll]; nlinarith)
    rw [squash_neg, he] at this
    exact this
  · have := strictMono_squash.monotone (show (roll (height h) a).2 ≤ height h by
      simp only [roll]; nlinarith)
    rw [he] at this
    exact this

/-- Strictly inside, the rounded side is strictly below its level. -/
theorem abs_sideHeight_lt {h a : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (-1 : ℝ) 1) :
    |sideHeight h a| < h := by
  have hρ := height_pos hh
  have he := squash_height (r := h) ⟨by linarith [hh.1], hh.2⟩
  have h₁ : 0 < turning a := by
    rw [← turning_of_le (le_refl (-1 : ℝ))]
    exact strictMonoOn_turning (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self ha) ha.1
  have h₂ : turning a < π := by
    rw [← turning_of_ge (le_refl (1 : ℝ))]
    exact strictMonoOn_turning (Ioo_subset_Icc_self ha) (right_mem_Icc.2 (by norm_num)) ha.2
  have hc₁ : cos (turning a) < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h₂.le h₁
  have hc₂ : -1 < cos (turning a) := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h₁.le le_rfl h₂
  rw [abs_lt]
  constructor
  · have := strictMono_squash (show -height h < (roll (height h) a).2 by
      simp only [roll]; nlinarith)
    rw [squash_neg, he] at this
    exact this
  · have := strictMono_squash (show (roll (height h) a).2 < height h by
      simp only [roll]; nlinarith)
    rw [he] at this
    exact this

/-- Below a higher rounded side is the lower one. -/
theorem sideReach_lt {h h' a a' : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h' ∈ Ioo (0 : ℝ) 1)
    (hlt : h < h') (he : sideHeight h a = sideHeight h' a') :
    sideReach h a < sideReach h' a' := by
  have hρ : height h < height h' := by
    rw [← strictMono_squash.lt_iff_lt, squash_height ⟨by linarith [hh.1], hh.2⟩,
      squash_height ⟨by linarith [hh'.1], hh'.2⟩]
    exact hlt
  exact add_lt_add_of_le_of_lt le_rfl (strictMono_squash
    (roll_fst_lt (height_pos hh) hρ (strictMono_squash.injective he)))

/-- The part of a body in a vertex chart lies in the chart. -/
theorem bodyVertexDom_subset {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    bodyVertexDom h ⊆ vertexDom := by
  rintro p ⟨⟨h₁, h₂⟩, h₃, a, ha, hz, hy⟩
  have hb := abs_lt.1 (abs_sideHeight_lt hh ha)
  have hr := (squash_mem_Ioo (roll (height h) a).1).2
  simp only [bodyWidth, bodyBottom, sideReach] at h₁ h₂ h₃ hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [hh.1, hh.2, (bodySpread_mem hh).1, (bodySpread_mem hh).2]

/-- The part of a body in an edge chart lies in the chart. -/
theorem bodyBandDom_subset {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : bodyBandDom h ⊆ bandDom :=
  have hb : bodyBreadth h ≤ 1 := by
    simp only [bodyBreadth]; linarith [(bodySpread_mem hh).2]
  prod_mono Subset.rfl (prod_mono (Ioo_subset_Ioo (by linarith) hb)
    (Ioo_subset_Ioo (by linarith [hh.2]) hh.2.le))

/-- The part of a body in a vertex chart is open. -/
theorem isOpen_bodyVertexDom {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : IsOpen (bodyVertexDom h) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hx, hb, a, ha, hz, hy⟩
  obtain ⟨l, hl, hla, hlr⟩ : ∃ l, l ∈ Ioo (-1 : ℝ) 1 ∧ l < a ∧
      ∀ b ∈ Icc l a, (p.2.1 + sideReach h a) / 2 < sideReach h b := by
    have := ((continuous_side h).2.continuousAt (x := a)).eventually_mem
      (isOpen_Ioi.mem_nhds (show (p.2.1 + sideReach h a) / 2 < sideReach h a by linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨max ((a - 1) / 2) (a - ε / 2), ⟨?_, ?_⟩, ?_, fun b hb => hball ?_⟩
    · exact lt_max_of_lt_left (by linarith [ha.1])
    · exact max_lt (by linarith [ha.2]) (by linarith [ha.2])
    · exact max_lt (by linarith [ha.1]) (by linarith)
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hb.1, hb.2, le_max_right ((a - 1) / 2) (a - ε / 2)]
  obtain ⟨u, hu, hau, hur⟩ : ∃ u, u ∈ Ioo (-1 : ℝ) 1 ∧ a < u ∧
      ∀ b ∈ Icc a u, (p.2.1 + sideReach h a) / 2 < sideReach h b := by
    have := ((continuous_side h).2.continuousAt (x := a)).eventually_mem
      (isOpen_Ioi.mem_nhds (show (p.2.1 + sideReach h a) / 2 < sideReach h a by linarith))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨min ((a + 1) / 2) (a + ε / 2), ⟨?_, ?_⟩, ?_, fun b hb => hball ?_⟩
    · exact lt_min (by linarith [ha.1]) (by linarith [ha.1])
    · exact min_lt_of_left_lt (by linarith [ha.2])
    · exact lt_min (by linarith [ha.2]) (by linarith)
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hb.1, hb.2, min_le_right ((a + 1) / 2) (a + ε / 2)]
  have hanti : ∀ {b c : ℝ}, b ∈ Icc (-1 : ℝ) 1 → c ∈ Icc (-1 : ℝ) 1 → b < c →
      sideHeight h c < sideHeight h b := fun {b c} hb hc hbc =>
    strictMono_squash (mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi
      (turning_mem_Icc b).1 (turning_mem_Icc c).2 (strictMonoOn_turning hb hc hbc))
      (height_pos hh))
  have hzl := hanti (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self ha) hla
  have hzu := hanti (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hu) hau
  have hnhds : {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-bodyWidth h) (bodyWidth h) ∧
      q.2.1 ∈ Ioo (bodyBottom h) ((p.2.1 + sideReach h a) / 2) ∧
      q.2.2 ∈ Ioo (sideHeight h u) (sideHeight h l)} ∈ 𝓝 p := by
    refine (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ?_
    exact ⟨hx, ⟨hb, by linarith⟩, by rw [hz]; exact ⟨hzu, hzl⟩⟩
  refine Filter.mem_of_superset hnhds fun q ⟨h₁, h₂, h₃⟩ => ?_
  obtain ⟨b, hb, hbe⟩ := intermediate_value_Ioo' (hla.trans hau).le
    (continuous_side h).1.continuousOn h₃
  refine ⟨h₁, h₂.1, b, ⟨hl.1.trans hb.1, hb.2.trans hu.2⟩, hbe.symm, h₂.2.trans ?_⟩
  rcases le_total b a with hba | hba
  · exact hlr b ⟨hb.1.le, hba⟩
  · exact hur b ⟨hba, hb.2.le⟩

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) {L : PlaquetteCurves Γ P}

/-- The body of level `h`. -/
def bodyAt (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (⋃ v, G.vertexMap v '' bodyVertexDom h) ∪ ⋃ e, G.bandMap e '' bodyBandDom h

/-- The body inside the loops of radius one. -/
def collarBody : Set (ℝ × ℝ × ℝ) :=
  G.bodyAt (5 / 8)

/-- The closed body of level `h`. -/
def closedBodyAt (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (⋃ v, G.vertexMap v '' closedVertexDom h) ∪ ⋃ e, G.bandMap e '' closedBandDom h

variable {G}

/-- A body is open. -/
theorem isOpen_bodyAt {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : IsOpen (G.bodyAt h) :=
  (isOpen_iUnion fun v => (G.vertexMap_positive v).isOpen_image isOpen_vertexDom
      (isOpen_bodyVertexDom hh) (bodyVertexDom_subset hh)).union
    (isOpen_iUnion fun e => (G.bandMap_positive e).isOpen_image isOpen_bandDom
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)) (bodyBandDom_subset hh))

/-- A body lies in the region. -/
theorem bodyAt_subset_region {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) : G.bodyAt h ⊆ G.region :=
  union_subset_union (iUnion_mono fun _ => image_mono (bodyVertexDom_subset hh))
    (iUnion_mono fun _ => image_mono (bodyBandDom_subset hh))

/-- The core lies in every body of level at least a quarter. -/
theorem core_subset_bodyAt {h : ℝ} (hh : h ∈ Ico (1 / 4 : ℝ) 1) : G.core ⊆ G.bodyAt h := by
  have hh' : h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], hh.2⟩
  refine union_subset_union (iUnion_mono fun v => image_mono ?_)
    (iUnion_mono fun e => image_mono ?_)
  · rintro p ⟨hx, hy, hz⟩
    obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh' (z := p.2.2)
      ⟨by linarith [hz.1, hh.1], by linarith [hz.2, hh.1]⟩
    refine ⟨⟨?_, ?_⟩, ?_, a, ha, hae.symm,
      hy.2.trans (five_quarters_lt_sideReach hh' (Ioo_subset_Icc_self ha))⟩ <;>
      simp only [bodyWidth, bodyBottom] <;>
      linarith [hx.1, hx.2, hy.1, (bodySpread_mem hh').1]
  · have hb : (3 / 4 : ℝ) ≤ bodyBreadth h := by
      simp only [bodyBreadth]; linarith [(bodySpread_mem hh').1]
    exact prod_mono Subset.rfl (prod_mono (Ioo_subset_Ioo (by linarith) hb)
      (Ioo_subset_Ioo (by linarith [hh.1]) hh.1))

/-- The closed part of a body in a vertex chart lies in every higher body. -/
theorem closedVertexDom_subset {h h' : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h' ∈ Ioo (0 : ℝ) 1)
    (hlt : h < h') : closedVertexDom h ⊆ bodyVertexDom h' := by
  rintro _ ⟨⟨x, a, s⟩, ⟨⟨hx₁, hx₂⟩, ha, hs₀, hs₁⟩, rfl⟩
  have hz := abs_le.1 (abs_sideHeight_le hh a)
  obtain ⟨a', ha', he⟩ := exists_sideHeight_eq hh' (z := sideHeight h a)
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hr := sideReach_lt hh hh' hlt he.symm
  have hb : bodyBottom h < sideReach h a := by
    have := five_quarters_lt_sideReach hh ha
    simp only [bodyBottom]; linarith [(bodySpread_mem hh).1]
  dsimp only at hx₁ hx₂ ha hs₀ hs₁
  refine ⟨⟨?_, ?_⟩, ?_, a', ha', he.symm, ?_⟩
  · simp only [bodyParam, bodyWidth] at hx₁ ⊢; linarith [strictMono_bodySpread hlt]
  · simp only [bodyParam, bodyWidth] at hx₂ ⊢; linarith [strictMono_bodySpread hlt]
  · simp only [bodyParam]
    have : bodyBottom h' < bodyBottom h := by
      simp only [bodyBottom]; linarith [strictMono_bodySpread hlt]
    nlinarith
  · simp only [bodyParam]
    nlinarith

/-- The middle of a closed body in an edge chart lies in every higher body. -/
theorem closedBandDom_subset {h h' : ℝ} (hlt : h < h') : closedBandDom h ⊆ bodyBandDom h' :=
  have hb : bodyBreadth h < bodyBreadth h' :=
    add_lt_add_of_le_of_lt le_rfl (strictMono_bodySpread hlt)
  prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (prod_mono
    (Icc_subset_Ioo (by linarith) hb) (Icc_subset_Ioo (by linarith) (by linarith)))

/-- A closed body lies in every higher body. -/
theorem closedBodyAt_subset_bodyAt {h h' : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (hh' : h' ∈ Ioo (0 : ℝ) 1) (hlt : h < h') : G.closedBodyAt h ⊆ G.bodyAt h' :=
  union_subset_union (iUnion_mono fun _ => image_mono (closedVertexDom_subset hh hh' hlt))
    (iUnion_mono fun _ => image_mono (closedBandDom_subset hlt))

/-- A closed body is compact. -/
theorem isCompact_closedBodyAt [Finite V] [Finite E] {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    IsCompact (G.closedBodyAt h) := by
  have hh' : (h + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hlt : h < (h + 1) / 2 := by linarith [hh.2]
  refine (isCompact_iUnion fun v => ?_).union (isCompact_iUnion fun e => ?_)
  · refine IsCompact.image_of_continuousOn ?_ ((G.vertexMap_positive v).contDiffOn.continuousOn.mono
      ((closedVertexDom_subset hh hh' hlt).trans (bodyVertexDom_subset hh')))
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image ?_
    obtain ⟨c₁, c₂⟩ := continuous_side h
    have hs : Continuous fun c : ℝ × ℝ × ℝ => c.2.2 := continuous_snd.comp continuous_snd
    have ha : Continuous fun c : ℝ × ℝ × ℝ => c.2.1 := continuous_fst.comp continuous_snd
    exact continuous_fst.prodMk ((((continuous_const.sub hs).mul continuous_const).add
      (hs.mul (c₂.comp ha))).prodMk (c₁.comp ha))
  · exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      ((G.bandMap_positive e).contDiffOn.continuousOn.mono
        ((closedBandDom_subset hlt).trans (bodyBandDom_subset hh')))

/-- A body lies in its closed body. -/
theorem bodyAt_subset_closedBodyAt {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    G.bodyAt h ⊆ G.closedBodyAt h := by
  have key : ∀ {x y z a : ℝ}, x ∈ Icc (-bodyWidth h) (bodyWidth h) → bodyBottom h ≤ y →
      a ∈ Icc (-1 : ℝ) 1 → z = sideHeight h a → y ≤ sideReach h a →
      (x, y, z) ∈ closedVertexDom h := by
    intro x y z a hx hy ha hz hya
    have hb : bodyBottom h < sideReach h a := by
      have := five_quarters_lt_sideReach hh ha
      simp only [bodyBottom]; linarith [(bodySpread_mem hh).1]
    refine ⟨(x, a, (y - bodyBottom h) / (sideReach h a - bodyBottom h)), ⟨hx, ha,
      div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    simp only [bodyParam, hz]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    field_simp [(sub_pos.2 hb).ne']
    ring
  rintro w (hw | hw)
  · obtain ⟨v, p, ⟨hx, hb, a, ha, hz, hy⟩, rfl⟩ := mem_iUnion.1 hw
    exact Or.inl (mem_iUnion.2 ⟨v, mem_image_of_mem _
      (key (Ioo_subset_Icc_self hx) hb.le (Ioo_subset_Icc_self ha) hz hy.le)⟩)
  · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 hw
    have hqb := bodyBandDom_subset hh hq
    obtain ⟨⟨hq₁, hq₂⟩, hu, hz⟩ := hq
    obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh hz
    have hreach := five_quarters_lt_sideReach hh (Ioo_subset_Icc_self ha)
    have hpos : ∀ d : D, legPosition Γ G.base d ∈ Icc (-1 : ℝ) 1 := fun d => by
      unfold legPosition; split_ifs <;> norm_num
    by_cases h₁ : q.1 < 1 / 16
    · refine Or.inl (mem_iUnion.2 ⟨Γ.vert (G.tail e), ?_⟩)
      rw [G.bandMap_start e q hqb (by linarith)]
      refine mem_image_of_mem _
        (key ⟨?_, ?_⟩ ?_ (Ioo_subset_Icc_self ha) hae.symm (by linarith)) <;>
        simp only [bodyWidth, bodyBottom, bodyBreadth] at hu ⊢ <;>
        linarith [hu.1, hu.2, (hpos (G.tail e)).1, (hpos (G.tail e)).2,
          (bodySpread_mem hh).1, (bodySpread_mem hh).2]
    · by_cases h₂ : 15 / 16 < q.1
      · refine Or.inl (mem_iUnion.2 ⟨Γ.vert (Γ.flip (G.tail e)), ?_⟩)
        rw [G.bandMap_end e q hqb (by linarith)]
        refine mem_image_of_mem _
          (key ⟨?_, ?_⟩ ?_ (Ioo_subset_Icc_self ha) hae.symm (by linarith)) <;>
          simp only [bodyWidth, bodyBottom, bodyBreadth] at hu ⊢ <;>
          linarith [hu.1, hu.2, (hpos (Γ.flip (G.tail e))).1, (hpos (Γ.flip (G.tail e))).2,
            (bodySpread_mem hh).1, (bodySpread_mem hh).2]
      · exact Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _
          ⟨⟨not_lt.1 h₁, not_lt.1 h₂⟩, Ioo_subset_Icc_self hu, Ioo_subset_Icc_self hz⟩⟩)

/-- A body increases with its level. -/
theorem bodyAt_mono {h h' : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (hh' : h' ∈ Ioo (0 : ℝ) 1)
    (hle : h ≤ h') : G.bodyAt h ⊆ G.bodyAt h' := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (bodyAt_subset_closedBodyAt hh).trans (closedBodyAt_subset_bodyAt hh hh' hlt)
  · exact subset_rfl

/-- The closure of a body lies in its closed body. -/
theorem closure_bodyAt_subset [Finite V] [Finite E] {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    closure (G.bodyAt h) ⊆ G.closedBodyAt h :=
  closure_minimal (bodyAt_subset_closedBodyAt hh) (isCompact_closedBodyAt hh).isClosed

end ThickGraph

end LatticeConjectures.Skein
