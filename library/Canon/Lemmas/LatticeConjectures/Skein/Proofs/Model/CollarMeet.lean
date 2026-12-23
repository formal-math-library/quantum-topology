/-
Where the collars of a drawn thickened ribbon graph meet its bodies.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarBody
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarInjective

/-!
# Where the collars meet the bodies

A point of a collar lies in the body of a level exactly when its height is below the level, and
in the closed body, or the closure of the body, exactly when its height is at most the level. In
particular collars of height at least a quarter avoid the core.

## Main results

* `LatticeConjectures.Skein.ThickGraph.collarTube_mem_bodyAt_iff`: collars and bodies.
* `LatticeConjectures.Skein.ThickGraph.collarTube_mem_closedBodyAt_iff`,
  `LatticeConjectures.Skein.ThickGraph.collarTube_mem_closure_bodyAt_iff`: collars and closed
  bodies.
* `LatticeConjectures.Skein.ThickGraph.collarTube_notMem_core`: collars avoid the core.
-/

open CombinatorialMapB Set RibbonGraphB Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

omit [DecidableEq D] in
/-- A sheet sign keeps the size of a height. -/
theorem abs_sheetSign_mul {mid : E → Bool → ℕ} {corner : D → ℕ} (x : Γ.SidePoint mid corner)
    (r : ℝ) : |sheetSign x * r| = |r| := by
  rcases sheetSign_cases x with e | e <;> simp [e]

/-- A point of a vertex chart as high as a level is outside the body of that level. -/
theorem vertexMap_notMem_bodyAt {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {v : V} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ vertexDom) (hz : h ≤ |p.2.2|) : G.vertexMap v p ∉ G.bodyAt h := by
  rintro (hw | hw)
  · obtain ⟨v', p', hp', he⟩ := mem_iUnion.1 hw
    obtain ⟨-, rfl⟩ := vertexMap_inj G (bodyVertexDom_subset hh hp') hp he
    obtain ⟨-, -, a, ha, hza, -⟩ := hp'
    rw [hza] at hz
    linarith [abs_sideHeight_lt hh ha]
  · obtain ⟨e, q, hq, he⟩ := mem_iUnion.1 hw
    obtain ⟨d, -, -, -, hzq, -⟩ := eq_of_bandMap_eq_vertexMap G (bodyBandDom_subset hh hq) hp he
    rw [hzq] at hz
    linarith [abs_lt.2 hq.2.2]

/-- A point of an edge chart as high as a level is outside the body of that level. -/
theorem bandMap_notMem_bodyAt {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) {e : E} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ bandDom) (hz : h ≤ |q.2.2|) : G.bandMap e q ∉ G.bodyAt h := by
  rintro (hw | hw)
  · obtain ⟨v, p, hp, he⟩ := mem_iUnion.1 hw
    obtain ⟨d, -, -, -, hzq, -⟩ :=
      eq_of_bandMap_eq_vertexMap G hq (bodyVertexDom_subset hh hp) he.symm
    obtain ⟨-, -, a, ha, hza, -⟩ := hp
    rw [← hzq, hza] at hz
    linarith [abs_sideHeight_lt hh ha]
  · obtain ⟨e', q', hq', he⟩ := mem_iUnion.1 hw
    obtain ⟨-, rfl⟩ := G.bandMap_inj (bodyBandDom_subset hh hq') hq he
    linarith [abs_lt.2 hq'.2.2]

/-- A chord meets a body exactly below its level. -/
theorem chordPiece_mem_bodyAt_iff {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (x : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ} (hw : q.1 ∈ Icc (-2 : ℝ) 2)
    (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) :
    G.chordPiece L x q ∈ G.bodyAt h ↔ q.2.1 < h := by
  let := Fintype.ofFinite D
  have habs : |(G.chordCoord L x q).2.2| = q.2.1 := by
    rw [chordCoord, abs_sheetSign_mul, abs_of_pos hr.1]
  constructor
  · intro hm
    by_contra hlt
    exact vertexMap_notMem_bodyAt hh (chordCoord_mem x hr ht) (by rw [habs]; exact not_lt.1 hlt) hm
  · intro hlt
    refine Or.inl (mem_iUnion.2 ⟨Γ.vert x.1, mem_image_of_mem _ ?_⟩)
    obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh (z := (G.chordCoord L x q).2.2)
      (abs_lt.1 (by rw [habs]; exact hlt))
    have ho := abs_lt.1 (abs_offset_lt x ht (G := G))
    have hg := (G.collarGap_spec L).2.1
    have hX := abs_le.1 (abs_arch_fst_sub_le (G.chordMiddle L x) (G.chordRadius L x q.2.2)
      (G.chordSlope L x) q.1)
    have hxa := G.pointAcross_mem x
    have hxb := G.pointAcross_mem (L.chord x)
    have hR : |G.chordRadius L x q.2.2| ≤
        |(G.pointAcross (L.chord x) - G.pointAcross x) / 2| + G.collarGap L / 8 := by
      unfold chordRadius
      linarith [abs_add_le ((G.pointAcross (L.chord x) - G.pointAcross x) / 2)
        (sheetSign x * G.collarWidth L * q.2.2), abs_offset_lt x ht (G := G)]
    have hY : (arch (G.chordMiddle L x) (G.chordRadius L x q.2.2) (G.chordSlope L x) q.1).2 ≤
        2 := by
      have h' := arch_snd_le (m := G.chordMiddle L x) (w := q.1)
        (chordSlope_mul_radius x (Ioo_subset_Icc_self ht) (G := G)).1.le
      nlinarith [hw.1, hw.2]
    have hroll : 2 < (roll (height h) a).1 := by
      have h' := le_roll_fst (height_pos hh).le a
      nlinarith [ha.1, ha.2]
    refine ⟨?_, ?_, a, ha, hae.symm, ?_⟩
    · rcases abs_cases ((G.pointAcross (L.chord x) - G.pointAcross x) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;>
        rw [e] at hR <;> unfold chordMiddle at hX <;> constructor <;>
        simp only [chordCoord, chordMiddle, bodyWidth] <;>
        linarith [hxa.1, hxa.2, hxb.1, hxb.2, (bodySpread_mem hh).1]
    · have := (squash_mem_Ioo
        (arch (G.chordMiddle L x) (G.chordRadius L x q.2.2) (G.chordSlope L x) q.1).2).1
      simp only [chordCoord, bodyBottom]
      linarith [(bodySpread_mem hh).1]
    · simp only [chordCoord, sideReach]
      exact add_lt_add_of_le_of_lt le_rfl (strictMono_squash (hY.trans_lt hroll))

/-- A loop round a corner runs along the rounded side of its height. -/
theorem cornerCoord_eq (y : Γ.SidePoint L.mid L.corner) (q : ℝ × ℝ × ℝ) :
    G.cornerCoord L y q = (G.placeAt L y q.2.2,
      sideReach q.2.1 (sheetSign y * rollTime q.1),
      sideHeight q.2.1 (sheetSign y * rollTime q.1)) := by
  rcases sheetSign_cases y with e | e
  · simp [cornerCoord, sideReach, sideHeight, e]
  · simp [cornerCoord, sideReach, sideHeight, e, roll_neg, squash_neg]

/-- A gap meets a body exactly below its level. -/
theorem gapPiece_mem_bodyAt_iff {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (y : Γ.SidePoint L.mid L.corner) {q : ℝ × ℝ × ℝ} (hw : q.1 ∈ window)
    (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) :
    G.gapPiece L y q ∈ G.bodyAt h ↔ q.2.1 < h := by
  let := Fintype.ofFinite D
  have ho := abs_lt.1 (abs_offset_lt y ht (G := G))
  obtain ⟨hg, hg', -, hfar, -⟩ := G.collarGap_spec L
  rcases Bool.eq_false_or_eq_true y.2.1 with hc | hc
  · rw [gapPiece, if_pos hc]
    have hmem := cornerCoord_mem (G := G) y (q := q) ht
    have hpa := G.pointAcross_mem y
    rw [cornerCoord_eq] at hmem ⊢
    set v := sheetSign y * rollTime q.1
    constructor
    · rintro (hm | hm)
      · obtain ⟨v', p', hp', he⟩ := mem_iUnion.1 hm
        obtain ⟨-, rfl⟩ := vertexMap_inj G (bodyVertexDom_subset hh hp') hmem he
        obtain ⟨-, -, a, ha, hza, hya⟩ := hp'
        dsimp only at hza hya
        by_contra hlt
        rcases (not_lt.1 hlt).lt_or_eq with hl | hl
        · exact absurd (sideReach_lt hh hr hl hza.symm) hya.not_gt
        · subst hl
          have he' := strictMono_squash.injective hza
          simp only [roll] at he'
          have hT := injOn_cos (turning_mem_Icc v) (turning_mem_Icc a)
            (mul_left_cancel₀ (height_pos hh).ne' he')
          have hl₀ : turning (-1) < turning a :=
            strictMonoOn_turning (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self ha) ha.1
          have hl₁ : turning a < turning 1 :=
            strictMonoOn_turning (Ioo_subset_Icc_self ha) (right_mem_Icc.2 (by norm_num)) ha.2
          have hv₀ : v ∈ Icc (-1 : ℝ) 1 := by
            constructor
            · by_contra h0
              exact hl₀.not_ge (hT ▸ monotone_turning (not_le.1 h0).le)
            · by_contra h0
              exact hl₁.not_ge (hT ▸ monotone_turning (not_le.1 h0).le)
          rw [strictMonoOn_turning.injOn hv₀ (Ioo_subset_Icc_self ha) hT] at hya
          exact lt_irrefl _ hya
      · obtain ⟨e, q', hq', he⟩ := mem_iUnion.1 hm
        obtain ⟨d, hd, -, hlt, -⟩ :=
          eq_of_bandMap_eq_vertexMap G (bodyBandDom_subset hh hq') hmem he
        have h₁ := hfar y d hc hd
        simp only [placeAt] at hlt
        exfalso
        rcases le_abs.1 h₁ with h₃ | h₃ <;> linarith [(abs_lt.1 hlt).1, (abs_lt.1 hlt).2]
    · intro hlt
      obtain ⟨a, ha, hae⟩ := exists_sideHeight_eq hh (z := sideHeight q.2.1 v)
        (abs_lt.1 ((abs_sideHeight_le hr v).trans_lt hlt))
      refine Or.inl (mem_iUnion.2 ⟨Γ.vert y.1, mem_image_of_mem _ ⟨?_, ?_, a, ha, hae.symm,
        sideReach_lt hr hh hlt hae.symm⟩⟩)
      · constructor <;> simp only [placeAt, bodyWidth] <;>
          linarith [hpa.1, hpa.2, (bodySpread_mem hh).1]
      · have := (squash_mem_Ioo (roll (height q.2.1) v).1).1
        simp only [bodyBottom, sideReach]
        linarith [(bodySpread_mem hh).1]
  · rw [gapPiece, if_neg (by simp [hc])]
    have hmem := edgeCoord_mem (G := G) hc hw hr ht
    have habs : |(G.edgeCoord L y q).2.2| = q.2.1 := by
      rw [edgeCoord, abs_sheetSign_mul, abs_of_pos hr.1]
    constructor
    · intro hm
      by_contra hlt
      exact bandMap_notMem_bodyAt hh hmem (by rw [habs]; exact not_lt.1 hlt) hm
    · intro hlt
      refine Or.inr (mem_iUnion.2 ⟨Γ.edge y.1, mem_image_of_mem _ ⟨hmem.1, ?_, ?_⟩⟩)
      · have hp := abs_lt.1 (G.abs_pointAcross_sub_lt hc)
        simp only [edgeCoord, placeAt, bodyBreadth]
        split_ifs <;> constructor <;> linarith [(bodySpread_mem hh).1]
      · exact abs_lt.1 (by rw [habs]; exact hlt)

/-- A collar meets a body exactly below its level. -/
theorem collarTube_mem_bodyAt_iff {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) (p : P) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ collarDom) : G.collarTube L p q ∈ G.bodyAt h ↔ q.2.1 < h := by
  obtain ⟨-, hr, ht⟩ := hq
  have hm := loopOffset_mem q.1
  simp only [collarTube]
  split_ifs with h₁
  · exact chordPiece_mem_bodyAt_iff hh _ (q := (loopOffset q.1, q.2)) ⟨hm.1, h₁.le⟩ hr ht
  · exact gapPiece_mem_bodyAt_iff hh _ (q := (loopOffset q.1, q.2))
      ⟨by linarith, by linarith [hm.2]⟩ hr ht

/-- A collar of height at least a quarter avoids the core. -/
theorem collarTube_notMem_core (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ collarDom)
    (hr : 1 / 4 ≤ q.2.1) : G.collarTube L p q ∉ G.core := fun hc =>
  lt_irrefl _ ((collarTube_mem_bodyAt_iff hq.2.1 p hq).1 (core_subset_bodyAt ⟨hr, hq.2.1.2⟩ hc))

/-- A collar meets the closure of a body exactly up to its level. -/
theorem collarTube_mem_closure_bodyAt_iff [Finite V] [Finite E] {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ collarDom) :
    G.collarTube L p q ∈ closure (G.bodyAt h) ↔ q.2.1 ≤ h := by
  constructor
  · intro hm
    by_contra hlt
    have hh' : (h + q.2.1) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hh.1, hq.2.1.1], by linarith [hh.2, hq.2.1.2]⟩
    have := (collarTube_mem_bodyAt_iff hh' p hq).1
      (closedBodyAt_subset_bodyAt hh hh' (by linarith) (closure_bodyAt_subset hh hm))
    linarith
  · intro hle
    obtain ⟨θ, r, t⟩ := q
    obtain ⟨-, hr, ht⟩ := hq
    dsimp only at hr ht hle
    rcases hle.lt_or_eq with hlt | rfl
    · exact subset_closure ((collarTube_mem_bodyAt_iff hh p (q := (θ, r, t))
        ⟨trivial, hr, ht⟩).2 hlt)
    have hc : ContinuousAt (fun s : ℝ => G.collarTube L p (θ, s, t)) r :=
      ContinuousAt.comp (f := fun s : ℝ => (θ, s, t)) (g := G.collarTube L p)
        (isPositiveAt_collarTube p (q := (θ, r, t)) ⟨trivial, hr, ht⟩).1.continuousAt
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
    refine mem_closure_of_tendsto (hc.continuousWithinAt (s := Iio r)) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hr.1)] with s hs hs'
    exact (collarTube_mem_bodyAt_iff hh p (q := (θ, s, t))
      ⟨trivial, ⟨hs', hs.trans hr.2⟩, ht⟩).2 hs

/-- A collar meets a closed body exactly up to its level. -/
theorem collarTube_mem_closedBodyAt_iff [Finite V] [Finite E] {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ collarDom) :
    G.collarTube L p q ∈ G.closedBodyAt h ↔ q.2.1 ≤ h := by
  refine ⟨fun hm => ?_, fun hle =>
    closure_bodyAt_subset hh ((collarTube_mem_closure_bodyAt_iff hh p hq).2 hle)⟩
  by_contra hlt
  have hh' : (h + q.2.1) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hh.1, hq.2.1.1], by linarith [hh.2, hq.2.1.2]⟩
  have := (collarTube_mem_bodyAt_iff hh' p hq).1
    (closedBodyAt_subset_bodyAt hh hh' (by linarith) hm)
  linarith

end LatticeConjectures.Skein.ThickGraph
