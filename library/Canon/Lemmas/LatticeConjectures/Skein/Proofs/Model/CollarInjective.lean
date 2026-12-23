/-
The loops on the collar of a thickened ribbon graph do not meet.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarLoop

/-!
# The loops on the collar do not meet

The values of the collars tell apart plaquettes, times up to the period, heights and offsets: the
arches over chords without crossings are disjoint, the strands in the bands keep their places,
and the rolls round the corners keep theirs.

## Main results

* `LatticeConjectures.Skein.ThickGraph.chordPiece_injective`: chords do not meet.
* `LatticeConjectures.Skein.ThickGraph.chordPiece_ne_gapPiece`: chords and gaps do not meet.
* `LatticeConjectures.Skein.ThickGraph.gapPiece_injective`: gaps do not meet.
* `LatticeConjectures.Skein.ThickGraph.collarTube_eq_iff`: when two values of collars agree.
-/

open CombinatorialMapB Set Function RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

omit [DecidableEq D] in
/-- A signed height determines sheet and height. -/
theorem eq_of_sheetSign_mul_eq {mid : E → Bool → ℕ} {corner : D → ℕ}
    {x x' : Γ.SidePoint mid corner} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : sheetSign x * r = sheetSign x' * r') : x'.2.2.1 = x.2.2.1 ∧ r = r' := by
  cases e : x.2.2.1 <;> cases e' : x'.2.2.1 <;>
    simp [sheetSign, e, e'] at h ⊢ <;> linarith

omit [DecidableEq D] in
/-- Points of one sheet have one sign. -/
theorem sheetSign_eq {mid : E → Bool → ℕ} {corner : D → ℕ} {x x' : Γ.SidePoint mid corner}
    (h : x'.2.2.1 = x.2.2.1) : sheetSign x' = sheetSign x := by
  simp only [sheetSign, h]

/-- Where an edge chart meets a vertex chart, the point is on a leg near that end. -/
theorem eq_of_bandMap_eq_vertexMap (G : ThickGraph Γ) {e : E} {v : V} {q p : ℝ × ℝ × ℝ}
    (hq : q ∈ bandDom) (hp : p ∈ vertexDom) (h : G.bandMap e q = G.vertexMap v p) :
    ∃ d, Γ.vert d = v ∧ Γ.edge d = e ∧ |p.1 - legPosition Γ G.base d| < 1 / 4 ∧ p.2.2 = q.2.2 ∧
      (d = G.tail e ∧ q.1 < 1 / 4 ∧ p.2.1 = 1 + 4 * q.1 ∨
        d = Γ.flip (G.tail e) ∧ 3 / 4 < q.1 ∧ p.2.1 = 1 + 4 * (1 - q.1)) := by
  obtain ⟨⟨hq1, hq2⟩, hu, hz⟩ := hq
  rcases G.overlap e q ⟨⟨hq1, hq2⟩, hu, hz⟩ v p hp h with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
  · have he := h.symm.trans (G.bandMap_start e q ⟨⟨hq1, hq2⟩, hu, hz⟩ hlt)
    have hmem : (legPosition Γ G.base (G.tail e) - q.2.1 / 4, 1 + 4 * q.1, q.2.2) ∈ vertexDom := by
      have hl := legPosition_mem Γ G.base (G.tail e)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩ <;> simp only <;> linarith [hu.1, hu.2, hl.1, hl.2]
    obtain rfl := (vertexMap_inj G hp hmem he).2
    refine ⟨_, rfl, G.edge_tail e, ?_, rfl, Or.inl ⟨rfl, hlt, rfl⟩⟩
    rw [abs_lt]; constructor <;> simp only <;> linarith [hu.1, hu.2]
  · have he := h.symm.trans (G.bandMap_end e q ⟨⟨hq1, hq2⟩, hu, hz⟩ hlt)
    have hmem : (legPosition Γ G.base (Γ.flip (G.tail e)) + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) ∈
        vertexDom := by
      have hl := legPosition_mem Γ G.base (Γ.flip (G.tail e))
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz⟩ <;> simp only <;> linarith [hu.1, hu.2, hl.1, hl.2]
    obtain rfl := (vertexMap_inj G hp hmem he).2
    refine ⟨_, rfl, ?_, ?_, rfl, Or.inr ⟨rfl, hlt, rfl⟩⟩
    · rw [← G.edge_tail e]
      exact (((Γ.edge_eq_iff _ _).2 (Or.inr rfl)).symm).trans (by rw [G.edge_tail])
    · rw [abs_lt]; constructor <;> simp only <;> linarith [hu.1, hu.2]

/-- The chords of the curves do not meet, nor come back. -/
theorem chordPiece_injective {x x' : Γ.SidePoint L.mid L.corner} (hne : x' ≠ L.chord x)
    {q q' : ℝ × ℝ × ℝ} (hr : q.2.1 ∈ Ioo (0 : ℝ) 1) (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1)
    (hr' : q'.2.1 ∈ Ioo (0 : ℝ) 1) (ht' : q'.2.2 ∈ Ioo (-1 : ℝ) 1)
    (h : G.chordPiece L x q = G.chordPiece L x' q') : x = x' ∧ q = q' := by
  have := Fintype.ofFinite D
  obtain ⟨hv, hc⟩ :=
    (vertexMap_inj G (chordCoord_mem x hr ht) (chordCoord_mem x' hr' ht') h).imp_left Eq.symm
  simp only [chordCoord, Prod.mk.injEq, add_right_inj] at hc
  obtain ⟨hX, hY, hz⟩ := hc
  obtain ⟨hs, hrr⟩ := eq_of_sheetSign_mul_eq hr.1 hr'.1 hz
  have harch : arch (G.chordMiddle L x) (G.chordRadius L x q.2.2) (G.chordSlope L x) q.1 =
      arch (G.chordMiddle L x') (G.chordRadius L x' q'.2.2) (G.chordSlope L x') q'.1 :=
    Prod.ext hX (strictMono_squash.injective hY)
  obtain ⟨hκ, hK⟩ := chordSlope_mul_radius x (Ioo_subset_Icc_self ht) (G := G)
  obtain ⟨hκ', hK'⟩ := chordSlope_mul_radius x' (Ioo_subset_Icc_self ht') (G := G)
  by_cases hx : x = x'
  · subst hx
    obtain ⟨hR, hw⟩ := arch_injective hκ hκ' harch
    simp only [chordRadius, add_right_inj] at hR
    exact ⟨rfl, Prod.ext hw (Prod.ext hrr (mul_left_cancel₀ (mul_ne_zero
      (by rcases sheetSign_cases x with e | e <;> simp [e]) (G.collarWidth_pos L).1.ne') hR))⟩
  · exfalso
    obtain ⟨hg, -, hsep, -⟩ := G.collarGap_spec L
    have hwide : ∀ (z : Γ.SidePoint L.mid L.corner) {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
        |(|G.chordRadius L z t| - |(G.pointAcross (L.chord z) - G.pointAcross z) / 2|)| <
          G.collarGap L / 8 := fun z t hzt =>
      lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) (by
        simpa [chordRadius] using abs_offset_lt z hzt (G := G))
    have h₁ := abs_lt.1 (hwide x ht)
    have h₂ := abs_lt.1 (hwide x' ht')
    have h2g : 2 < G.collarDepth L * (G.collarGap L / 2) := by
      rw [collarDepth]; field_simp; norm_num
    rcases G.chord_spans L hsep hv hs (Ne.symm hx) hne with hd | hd | hd
    · exact arch_ne_of_disjoint (by simp only [chordMiddle]; linarith) harch
    · exact arch_ne_of_nested hK hK' (half_pos hg) h2g (by simp only [chordMiddle]; linarith) harch
    · exact arch_ne_of_nested hK' hK (half_pos hg) h2g
        (by simp only [chordMiddle]; rw [abs_sub_comm]; linarith) harch.symm

/-- A chord meets no gap. -/
theorem chordPiece_ne_gapPiece {x x' : Γ.SidePoint L.mid L.corner} (hne : x' ≠ L.chord x)
    {q q' : ℝ × ℝ × ℝ} (hw : q.1 ∈ Ico (-2 : ℝ) 2) (hr : q.2.1 ∈ Ioo (0 : ℝ) 1)
    (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) (hw' : q'.1 ∈ Ico (2 : ℝ) (21 / 10))
    (hr' : q'.2.1 ∈ Ioo (0 : ℝ) 1) (ht' : q'.2.2 ∈ Ioo (-1 : ℝ) 1) :
    G.chordPiece L x q ≠ G.gapPiece L (L.chord x') q' := by
  intro h
  set Y := (arch (G.chordMiddle L x) (G.chordRadius L x q.2.2) (G.chordSlope L x) q.1).2 with hYdef
  have hY : Y ≤ 2 := by
    have h' := arch_snd_le (m := G.chordMiddle L x) (w := q.1)
      (chordSlope_mul_radius x (Ioo_subset_Icc_self ht) (G := G)).1.le
    nlinarith [hw.1, hw.2]
  have hwin : ∀ {w : ℝ}, w ∈ Icc (2 : ℝ) (21 / 10) → w ∈ window := fun hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hw'' : q'.1 ∈ window := hwin ⟨hw'.1, hw'.2.le⟩
  obtain ⟨w', r', t'⟩ := q'
  dsimp only at hw' hr' ht' hw''
  have hw2 : w' = 2 := by
    by_contra hw2
    have hlt : 2 < w' := lt_of_le_of_ne hw'.1 (Ne.symm hw2)
    rw [gapPiece] at h
    split_ifs at h with hc
    · obtain ⟨-, hp⟩ := vertexMap_inj G (chordCoord_mem x hr ht)
        (cornerCoord_mem _ ht') h
      simp only [chordCoord, cornerCoord, Prod.mk.injEq, add_right_inj] at hp
      have hY' : Y = (roll (height r') (rollTime w')).1 := strictMono_squash.injective hp.2.1
      have hle := le_roll_fst (height_pos hr').le (rollTime w')
      have h₁ := strictMonoOn_rollTime (hwin ⟨le_rfl, by norm_num⟩) hw'' hlt
      have h₂ := strictMonoOn_rollTime hw'' (hwin ⟨by norm_num, le_rfl⟩) hw'.2
      rw [rollTime_of_le (w := 2) (by norm_num)] at h₁
      rw [rollTime_of_ge (w := 21 / 10) (by norm_num)] at h₂
      norm_num at h₁ h₂
      have hs : √2 * √2 = 2 := mul_self_sqrt zero_le_two
      nlinarith
    · have hc' : (L.chord x').2.1 = false := by simpa using hc
      obtain ⟨d, -, -, -, -, hd⟩ := eq_of_bandMap_eq_vertexMap G
        (edgeCoord_mem (G := G) (q := (w', r', t')) hc' hw'' hr' ht') (chordCoord_mem x hr ht)
        h.symm
      have hS := strictMono_squash.monotone hY
      have h₁ := strictMonoOn_bandTime (hwin ⟨le_rfl, by norm_num⟩) hw'' hlt
      have h₂ := strictMonoOn_bandTime hw'' (hwin ⟨by norm_num, le_rfl⟩) hw'.2
      rw [bandTime_of_le (w := 2) (by norm_num)] at h₁
      rw [bandTime_of_ge (w := 21 / 10) (by norm_num)] at h₂
      norm_num at h₁ h₂
      simp only [chordCoord, edgeCoord] at hd
      rw [← hYdef] at hd
      rcases hd with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ <;> split_ifs at ha hb <;> linarith
  subst hw2
  rw [gapPiece_eq_chordPiece_before x' (by constructor <;> norm_num) hr' ht'] at h
  obtain ⟨-, e⟩ := chordPiece_injective (q' := ((2 : ℝ), r', t')) hne hr ht hr' ht' h
  exact absurd (congrArg Prod.fst e) hw.2.ne

/-- The gaps of the curves do not meet, nor come back. -/
theorem gapPiece_injective {y y' : Γ.SidePoint L.mid L.corner} (hne : y' ≠ joinPoint y)
    {q q' : ℝ × ℝ × ℝ} (hw : q.1 ∈ window) (hr : q.2.1 ∈ Ioo (0 : ℝ) 1)
    (ht : q.2.2 ∈ Ioo (-1 : ℝ) 1) (hw' : q'.1 ∈ window) (hr' : q'.2.1 ∈ Ioo (0 : ℝ) 1)
    (ht' : q'.2.2 ∈ Ioo (-1 : ℝ) 1) (h : G.gapPiece L y q = G.gapPiece L y' q') :
    y = y' ∧ q = q' := by
  have := Fintype.ofFinite D
  obtain ⟨hg, -, hsep, hfar, -⟩ := G.collarGap_spec L
  have mixed : ∀ {a b : Γ.SidePoint L.mid L.corner} {p p' : ℝ × ℝ × ℝ}, a.2.1 = true →
      p.2.2 ∈ Ioo (-1 : ℝ) 1 → G.edgeCoord L b p' ∈ bandDom →
      G.vertexMap (Γ.vert a.1) (G.cornerCoord L a p) ≠
        G.bandMap (Γ.edge b.1) (G.edgeCoord L b p') := by
    intro a b p p' ha hp hp' e
    obtain ⟨d, hd, -, hlt, -⟩ := eq_of_bandMap_eq_vertexMap G hp' (cornerCoord_mem a hp) e.symm
    have h₁ := hfar a d ha hd
    have h₂ := abs_lt.1 (abs_offset_lt a hp (G := G))
    simp only [cornerCoord, placeAt] at hlt
    rcases le_abs.1 h₁ with h₃ | h₃ <;> linarith [(abs_lt.1 hlt).1, (abs_lt.1 hlt).2]
  rw [gapPiece, gapPiece] at h
  split_ifs at h with hc hc' hc'
  · obtain ⟨hv, hp⟩ :=
      (vertexMap_inj G (cornerCoord_mem y ht) (cornerCoord_mem y' ht') h).imp_left Eq.symm
    simp only [cornerCoord, Prod.mk.injEq, add_right_inj] at hp
    obtain ⟨hX, hY, hZ⟩ := hp
    by_cases hs : y'.2.2.1 = y.2.2.1
    · obtain ⟨rfl, htt⟩ := eq_of_placeAt_eq hv hs (Ioo_subset_Icc_self ht)
        (Ioo_subset_Icc_self ht') hX
      have hroll := roll_injective (height_pos hr) (height_pos hr') (Prod.ext
        (strictMono_squash.injective hY) (strictMono_squash.injective (mul_left_cancel₀
          (by rcases sheetSign_cases y with e | e <;> simp [e]) hZ)))
      exact ⟨rfl, Prod.ext (strictMonoOn_rollTime.injOn hw hw' hroll.2) (Prod.ext
        (by rw [← squash_height ⟨by linarith [hr.1], hr.2⟩, hroll.1,
          squash_height ⟨by linarith [hr'.1], hr'.2⟩]) htt)⟩
    · exfalso
      obtain ⟨hd, -, hs'⟩ := joinPoint_corner hc
      have hs'' : y'.2.2.1 = (joinPoint y).2.2.1 := by
        rw [hs']; revert hs; cases y'.2.2.1 <;> cases y.2.2.1 <;> simp
      have hX' : G.placeAt L (joinPoint y) (-q.2.2) = G.placeAt L y' q'.2.2 := by
        rw [← hX]
        simp only [placeAt, G.pointAcross_joinPoint_corner hc, sheetSign, hs']
        cases y.2.2.1 <;> simp
      exact hne (eq_of_placeAt_eq (by rw [hd]; exact hv) hs''
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (Ioo_subset_Icc_self ht') hX').1.symm
  · exact absurd h (mixed hc ht (edgeCoord_mem (by simpa using hc') hw' hr' ht'))
  · exact absurd h.symm (mixed hc' ht' (edgeCoord_mem (by simpa using hc) hw hr ht))
  · have hc₀ : y.2.1 = false := by simpa using hc
    have hc₁ : y'.2.1 = false := by simpa using hc'
    obtain ⟨he, hp⟩ := G.bandMap_inj (edgeCoord_mem hc₀ hw hr ht)
      (edgeCoord_mem hc₁ hw' hr' ht') h
    simp only [edgeCoord, Prod.mk.injEq, ← he] at hp
    obtain ⟨hq, hu, hz⟩ := hp
    obtain ⟨hs, hrr⟩ := eq_of_sheetSign_mul_eq hr.1 hr'.1 hz
    rcases (Γ.edge_eq_iff y.1 y'.1).1 he with hd | hd
    · rw [hd] at hu hq
      have hu' : G.placeAt L y q.2.2 = G.placeAt L y' q'.2.2 := by
        split_ifs at hu <;> linarith
      obtain ⟨rfl, htt⟩ := eq_of_placeAt_eq (by rw [hd]) hs (Ioo_subset_Icc_self ht)
        (Ioo_subset_Icc_self ht') hu'
      have hww : bandTime q.1 = bandTime q'.1 := by split_ifs at hq <;> linarith
      exact ⟨rfl, Prod.ext (strictMonoOn_bandTime.injOn hw hw' hww) (Prod.ext hrr htt)⟩
    · exfalso
      obtain ⟨hd', -, hs'⟩ := joinPoint_mid hc₀
      have hj := G.pointAcross_joinPoint_mid hc₀
      have hiff : G.tail (Γ.edge y.1) = y'.1 ↔ ¬G.tail (Γ.edge y.1) = y.1 := by
        rw [hd]
        refine ⟨fun e₁ e₂ => Γ.flip_ne y.1 (e₁.symm.trans e₂), fun e₁ => ?_⟩
        have e₂ := flip_tail_of_ne G e₁
        conv_rhs => rw [← e₂, Γ.flip_flip]
      have hu' : G.placeAt L (joinPoint y) (-q.2.2) = G.placeAt L y' q'.2.2 := by
        rw [hd] at hu hiff
        simp only [placeAt, sheetSign_eq hs'] at hu ⊢
        by_cases e : G.tail (Γ.edge y.1) = y.1
        · rw [if_pos e, if_neg fun e' => (hiff.1 e') e] at hu
          linarith
        · rw [if_neg e, if_pos (hiff.2 e)] at hu
          linarith
      exact hne (eq_of_placeAt_eq (by rw [hd, hd']) (hs.trans hs'.symm)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (Ioo_subset_Icc_self ht') hu').1.symm

/-- Two values of collars agree exactly at one plaquette, height and offset, and at times that
differ by whole periods. -/
theorem collarTube_eq_iff {p p' : P} {q q' : ℝ × ℝ × ℝ} (hq : q ∈ collarDom)
    (hq' : q' ∈ collarDom) :
    G.collarTube L p q = G.collarTube L p' q' ↔
      p = p' ∧ q.2 = q'.2 ∧ ∃ m : ℤ, q'.1 = q.1 + m * loopPeriod L p := by
  constructor
  swap
  · rintro ⟨rfl, h₂, m, h₁⟩
    rw [show q' = (q.1 + m * loopPeriod L p, q.2) from Prod.ext h₁ h₂.symm,
      collarTube_add_period]
  intro h
  have hfam := L.isCurveFamily
  have hk : ∀ (p p' : P) (k k' : ℤ), loopPoint L p' k' ≠ L.chord (loopPoint L p k) :=
    fun p p' k k' e => hfam.not_entersAt_chord (entersAt_loopPoint p k)
      (e ▸ entersAt_loopPoint p' k')
  suffices hs : loopPoint L p (loopIndex q.1) = loopPoint L p' (loopIndex q'.1) ∧
      (loopOffset q.1, q.2) = (loopOffset q'.1, q'.2) by
    obtain ⟨hpt, hrest⟩ := hs
    obtain ⟨rfl, m, hm⟩ := loopPoint_eq_iff.1 hpt
    simp only [Prod.mk.injEq, loopOffset] at hrest
    have hm' : (loopIndex q'.1 : ℝ) - loopIndex q.1 = loopLength L p * m := by exact_mod_cast hm
    refine ⟨rfl, hrest.2, m, ?_⟩
    simp only [loopPeriod]
    linear_combination -hrest.1 + (41 / 10) * hm'
  obtain ⟨-, hr, ht⟩ := hq
  obtain ⟨-, hr', ht'⟩ := hq'
  have hm := loopOffset_mem q.1
  have hm' := loopOffset_mem q'.1
  have hwin : ∀ {w : ℝ}, ¬w < 2 → w < 21 / 10 → w ∈ window := fun h₁ h₂ =>
    ⟨by linarith, by linarith⟩
  simp only [collarTube] at h
  split_ifs at h with h₁ h₂ h₂
  · exact chordPiece_injective (hk _ _ _ _) hr ht hr' ht' h
  · exact absurd h
      (chordPiece_ne_gapPiece (hk _ _ _ _) ⟨hm.1, h₁⟩ hr ht ⟨not_lt.1 h₂, hm'.2⟩ hr' ht')
  · exact absurd h.symm
      (chordPiece_ne_gapPiece (hk _ _ _ _) ⟨hm'.1, h₂⟩ hr' ht' ⟨not_lt.1 h₁, hm.2⟩ hr ht)
  · obtain ⟨hy, hq⟩ := gapPiece_injective (q := (loopOffset q.1, q.2))
        (q' := (loopOffset q'.1, q'.2))
      (fun e => hk p' p (loopIndex q'.1) (loopIndex q.1 + 1)
        (by rw [← joinPoint_chord_loopPoint, ← e]))
      (hwin h₁ hm.2) hr ht (hwin h₂ hm'.2) hr' ht' h
    exact ⟨L.chord.injective hy, hq⟩

end LatticeConjectures.Skein.ThickGraph
