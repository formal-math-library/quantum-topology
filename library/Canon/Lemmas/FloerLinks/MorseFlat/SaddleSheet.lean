/-
The flat map of a saddle on a square is a tangle map by a disc.
-/
import Canon.Lemmas.FloerLinks.FlatMap.TangleMap
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleStep
import Canon.Lemmas.FloerLinks.Reidemeister.AntiSheets

/-!
# The sheet of a saddle on a square

Walls stand over the four chords, below the height `5 / 8` over one pair of sides of the square and
above it over the other, and the square fills that height.  This sheet is a disc: two clamped
coordinates, a place on the chords and a height read it from an octagon.  So the flat map of the
saddle with these levels is a tangle map by a disc.

## Main definitions

* `FloerLinks.MorseFlat.SquareInDisc.sheet`: the sheet.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.isDisc_sheet`: it is a disc.
* `FloerLinks.MorseFlat.SquareInDisc.exists_isTangleMap_saddle`: the tangle map.
-/

open Set FoamCat GlFoam
open FloerLinks.StandardAntiBigon (clamp corner excess readings clamp_facts corner_comm
  corner_excess_bounds exists_reading max_zero_eq)

noncomputable section

namespace FloerLinks.MorseFlat.SquareInDisc

variable (S : SquareInDisc)

/-- Walls over the chords and over the two pairs of sides, and the square between. -/
def sheet : Set ((ℝ × ℝ) × ℝ) :=
  S.chords ×ˢ Icc 0 1 ∪ S.levelSides ×ˢ Icc 0 (5 / 8) ∪ S.uprightSides ×ˢ Icc (5 / 8) 1 ∪
    S.square ×ˢ {(5 / 8 : ℝ)}

/-- The point of the sheet read at a point of the plane. -/
def sheetPoint (w : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  let a := |w.1| - 1
  let b := |w.2| - 1
  ((clamp w.1 * (S.lam + corner a b * (S.u - S.lam)),
    clamp w.2 * (S.lam + corner a b * (S.v - S.lam))),
    5 / 8 + 3 / 8 * excess a b - 5 / 8 * excess b a)

theorem mem_chords_iff {p : ℝ × ℝ} :
    p ∈ S.chords ↔ ∃ j, ∃ s ∈ Icc (0 : ℝ) 1,
      p = ((cornerSign j).1 * (S.lam + s * (S.u - S.lam)),
        (cornerSign j).2 * (S.lam + s * (S.v - S.lam))) := by
  have key : ∀ j (s : ℝ), AffineMap.lineMap (S.squareCorner j) (S.rimPoint j) s =
      (((cornerSign j).1 * (S.lam + s * (S.u - S.lam)),
        (cornerSign j).2 * (S.lam + s * (S.v - S.lam))) : ℝ × ℝ) := by
    intro j s
    fin_cases j <;>
      simp [AffineMap.lineMap_apply_module, rimPoint, squareCorner, cornerSign] <;>
      constructor <;> ring
  simp only [chords, mem_iUnion, segment_symm ℝ (S.rimPoint _), segment_eq_image_lineMap,
    mem_image, key]
  exact exists_congr fun j => exists_congr fun s => and_congr_right fun _ => eq_comm

theorem exists_sign {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) :
    ∃ j, cornerSign j = (x, y) := by
  rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hy with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Readings give points of the sheet. -/
theorem sheetPoint_mem {w : ℝ × ℝ} (hw : w ∈ readings) : S.sheetPoint w ∈ S.sheet := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  obtain ⟨hξ, hξ', -⟩ := clamp_facts w.1
  obtain ⟨hη, hη', -⟩ := clamp_facts w.2
  obtain ⟨hs, hp, hs', hp'⟩ :=
    corner_excess_bounds (a := |w.1| - 1) (b := |w.2| - 1) (by linarith) (by linarith)
  obtain ⟨-, hq, -, hq'⟩ :=
    corner_excess_bounds (a := |w.2| - 1) (b := |w.1| - 1) (by linarith) (by linarith)
  simp only [sheetPoint]
  rcases hs.1.eq_or_lt with e | hspos
  · rw [← e, zero_mul, add_zero]
    simp only [zero_mul, add_zero]
    have hin : ∀ {t : ℝ}, |t| ≤ 1 → |t * S.lam| ≤ S.lam := fun {t} ht => by
      rw [abs_mul, abs_of_pos S.lam_pos]
      exact mul_le_of_le_one_left S.lam_pos.le ht
    have hon : ∀ {t : ℝ}, |t| = 1 → |t * S.lam| = S.lam := fun {t} ht => by
      rw [abs_mul, abs_of_pos S.lam_pos, ht, one_mul]
    rcases hp.1.eq_or_lt with e' | hppos
    · rcases hq.1.eq_or_lt with e'' | hqpos
      · exact .inr ⟨⟨hin hξ, hin hη⟩, by simp [← e', ← e'']⟩
      · exact .inl (.inl (.inr ⟨⟨hin hξ, hon (hη' (hq' hqpos).1)⟩, by
          simp only [← e']; constructor <;> linarith [hq.2]⟩))
    · exact .inl (.inr ⟨⟨hin hη, hon (hξ' (hp' hppos).1)⟩, by
        simp only [(hp' hppos).2]; constructor <;> linarith [hp.2]⟩)
  · obtain ⟨j, hj⟩ := exists_sign (hξ' (hs' hspos).1) (hη' (hs' hspos).2)
    refine .inl (.inl (.inl ⟨S.mem_chords_iff.2 ⟨j, _, hs, by rw [hj]⟩, ?_⟩))
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

/-- **The points of the sheet are read.** -/
theorem image_sheetPoint : S.sheetPoint '' readings = S.sheet := by
  refine subset_antisymm (image_subset_iff.2 fun w hw => S.sheetPoint_mem hw) ?_
  have hl := S.lam_pos
  have make : ∀ {x y z : ℝ} (ξ η s : ℝ), |ξ| ≤ 1 → |η| ≤ 1 → s ∈ Icc (0 : ℝ) 1 →
      z ∈ Icc (0 : ℝ) 1 → (5 / 8 < z ∨ 0 < s → |ξ| = 1) → (z < 5 / 8 ∨ 0 < s → |η| = 1) →
      ξ * (S.lam + s * (S.u - S.lam)) = x → η * (S.lam + s * (S.v - S.lam)) = y →
      ((x, y), z) ∈ S.sheetPoint '' readings := by
    intro x y z ξ η s h₁ h₂ h₃ hz h₇ h₈ hx hy
    obtain ⟨w, hw, eξ, eη, es, ep, eq⟩ := exists_reading (p := max 0 ((8 * z - 5) / 3))
      (q := max 0 ((5 - 8 * z) / 5)) h₁ h₂ h₃
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hz.2])⟩
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [hz.1])⟩
      ((le_total z (5 / 8)).imp (fun h => max_eq_left (by linarith))
        fun h => max_eq_left (by linarith))
      (fun h => h₇ (h.imp_left fun h' => by
        have := (lt_max_iff.1 h').resolve_left (lt_irrefl 0); linarith))
      fun h => h₈ (h.imp_left fun h' => by
        have := (lt_max_iff.1 h').resolve_left (lt_irrefl 0); linarith)
    refine ⟨w, hw, ?_⟩
    simp only [sheetPoint, eξ, eη, es, ep, eq, hx, hy]
    rcases le_total z (5 / 8) with h | h
    · rw [max_eq_left (by linarith : (8 * z - 5) / 3 ≤ 0),
        max_eq_right (by linarith : 0 ≤ (5 - 8 * z) / 5)]
      exact Prod.ext rfl (by ring)
    · rw [max_eq_right (by linarith : 0 ≤ (8 * z - 5) / 3),
        max_eq_left (by linarith : (5 - 8 * z) / 5 ≤ 0)]
      exact Prod.ext rfl (by ring)
  have hdiv : ∀ x, (|x| ≤ S.lam → |x / S.lam| ≤ 1) ∧ (|x| = S.lam → |x / S.lam| = 1) :=
    fun x => ⟨fun h => by rwa [abs_div, abs_of_pos hl, div_le_one hl],
      fun h => by rw [abs_div, abs_of_pos hl, h, div_self hl.ne']⟩
  have hback : ∀ x, x / S.lam * (S.lam + 0 * (S.u - S.lam)) = x ∧
      x / S.lam * (S.lam + 0 * (S.v - S.lam)) = x := fun x => by
    constructor <;> field_simp <;> ring
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rintro ⟨⟨x, y⟩, z⟩ (((⟨hq, hz⟩ | ⟨⟨hx, hy⟩, hz⟩) | ⟨⟨hy, hx⟩, hz⟩) | ⟨⟨hx, hy⟩, hz⟩)
  · obtain ⟨j, s, hs, e⟩ := S.mem_chords_iff.1 hq
    obtain ⟨hx, hy⟩ := Prod.mk.inj e
    have hj : |(cornerSign j).1| = 1 ∧ |(cornerSign j).2| = 1 := by
      fin_cases j <;> simp [cornerSign]
    exact make _ _ s hj.1.le hj.2.le hs hz (fun _ => hj.1) (fun _ => hj.2) hx.symm hy.symm
  · exact make _ _ 0 ((hdiv x).1 hx) ((hdiv y).2 hy).le h0 ⟨hz.1, by linarith [hz.2]⟩
      (fun h => by rcases h with h | h; linarith [hz.2]; exact absurd h (lt_irrefl 0))
      (fun _ => (hdiv y).2 hy) (hback x).1 (hback y).2
  · exact make _ _ 0 ((hdiv x).2 hx).le ((hdiv y).1 hy) h0 ⟨by linarith [hz.1], hz.2⟩
      (fun _ => (hdiv x).2 hx)
      (fun h => by rcases h with h | h; linarith [hz.1]; exact absurd h (lt_irrefl 0))
      (hback x).1 (hback y).2
  · obtain rfl : z = 5 / 8 := hz
    exact make _ _ 0 ((hdiv x).1 hx) ((hdiv y).1 hy) h0 (by norm_num)
      (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) (hback x).1 (hback y).2

/-- A point of the sheet has one reading. -/
theorem injOn_sheetPoint : InjOn S.sheetPoint readings := by
  obtain ⟨-, -, hlu, hlv, -, -⟩ := S.bounds
  have hl := S.lam_pos
  have key : ∀ w ∈ readings, ∀ x y z : ℝ, S.sheetPoint w = ((x, y), z) →
      corner (|w.1| - 1) (|w.2| - 1) = max 0 ((|x| - S.lam) / (S.u - S.lam)) ∧
        excess (|w.1| - 1) (|w.2| - 1) = max 0 ((8 * z - 5) / 3) ∧
        excess (|w.2| - 1) (|w.1| - 1) = max 0 ((5 - 8 * z) / 5) := by
    rintro v ⟨h₁, h₂, h₃⟩ x y z e
    simp only [sheetPoint, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl⟩ := e
    obtain ⟨hs, hp, hs', hp'⟩ :=
      corner_excess_bounds (a := |v.1| - 1) (b := |v.2| - 1) (by linarith) (by linarith)
    obtain ⟨-, hq, -, hq'⟩ :=
      corner_excess_bounds (a := |v.2| - 1) (b := |v.1| - 1) (by linarith) (by linarith)
    obtain ⟨hξ, hξ', -⟩ := clamp_facts v.1
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (a := S.lam + _) (by nlinarith [hs.1])]
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by
          nlinarith [abs_nonneg (clamp v.1)]) (by linarith))]
      · rw [hξ' (hs' h).1, one_mul, add_sub_cancel_left, mul_div_cancel_right₀ _ (by linarith),
          max_eq_right hs.1]
    · rcases eq_or_lt_of_le hq.1 with h | h
      · rw [← h, max_eq_right (by linarith [hp.1])]; ring
      · rw [(hq' h).2, max_eq_left (by linarith)]
    · rcases eq_or_lt_of_le hp.1 with h | h
      · rw [← h, max_eq_right (by linarith [hq.1])]; ring
      · rw [(hp' h).2, max_eq_left (by linarith)]
  intro w hw w' hw' e
  obtain ⟨s₁, p₁, q₁⟩ := key w hw _ _ _ rfl
  obtain ⟨s₂, p₂, q₂⟩ := key w' hw' _ _ _ e.symm
  have es := s₁.trans s₂.symm
  have ep := p₁.trans p₂.symm
  have eq := q₁.trans q₂.symm
  have ha : max (|w.1| - 1) 0 = max (|w'.1| - 1) 0 := by
    rw [max_zero_eq _ (|w.2| - 1), max_zero_eq _ (|w'.2| - 1), es, ep, eq]
  have hb : max (|w.2| - 1) 0 = max (|w'.2| - 1) 0 := by
    rw [max_zero_eq _ (|w.1| - 1), max_zero_eq _ (|w'.1| - 1), corner_comm (|w.1| - 1),
      corner_comm (|w'.1| - 1), es, ep, eq]
  simp only [sheetPoint, Prod.mk.injEq, es] at e
  have hs₀ : 0 ≤ corner (|w'.1| - 1) (|w'.2| - 1) := le_max_left _ _
  have eξ : clamp w.1 = clamp w'.1 := mul_right_cancel₀ (by nlinarith) e.1.1
  have eη : clamp w.2 = clamp w'.2 := mul_right_cancel₀ (by nlinarith) e.1.2
  refine Prod.ext ?_ ?_
  · rw [← (clamp_facts w.1).2.2, ← (clamp_facts w'.1).2.2, eξ, ha]
  · rw [← (clamp_facts w.2).2.2, ← (clamp_facts w'.2).2.2, eη, hb]

/-- **The sheet is a disc.** -/
theorem isDisc_sheet :
    IsPreconnected S.sheet ∧ Nonempty (S.sheet ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) := by
  obtain ⟨hK, hc, hne⟩ := StandardAntiBigon.readings_body
  have hf : Continuous S.sheetPoint := by
    unfold sheetPoint clamp corner excess
    fun_prop
  rw [← S.image_sheetPoint]
  exact ⟨hK.isPreconnected.image _ hf.continuousOn,
    nonempty_homeomorph_ball hK hc hne hf S.injOn_sheetPoint⟩

variable {S} {D D' : DrawnDiagram} {b : Bool}
  (hA : AgreeOutside D D' (roundDisc 0 S.r) D.numCrossings)
  (hcard : D'.numCrossings = D.numCrossings)
  (hD : discSegments D (roundDisc 0 S.r) =
    range fun e => ((S.inside b false).tail e, (S.inside b false).head e))
  (hD' : discSegments D' (roundDisc 0 S.r) =
    range fun e => ((S.inside b true).tail e, (S.inside b true).head e))

include hA hcard hD hD' in
/-- **The flat map of a saddle is a tangle map by a disc.** -/
theorem exists_isTangleMap_saddle {N : ℕ} :
    ∃ (T : LocalTerm N) (F : GradedChainMap N D D' ((N : ℤ) - 1)),
      IsFlatMap (roundDisc 0 S.r) T F ∧ T.IsDiscs False ∧
        TangleMaps.IsTangleMap (roundDisc 0 S.r) D.numCrossings F := by
  have h := S.isFlatStep_saddle hA hcard hD hD'
  have hflow := S.edgeFlow_turnPolygon hA hD
  have hd := degree_saddle (N := N) (by simpa using hflow 0) (by simpa using hflow 1)
    (by simpa using hflow 2) (by simpa using hflow 3)
  obtain ⟨s, T, F, f, -, hF, hcomp, -, hseg, hfan, hsupp⟩ :=
    h.exists_isFlatMap_levels (N := N) hd fun _ => 0
  refine ⟨T, F, hF, ?_, h.isTangleMap hd hF hcomp⟩
  obtain ⟨m, -, -, -, hcoeff, hdots, -⟩ := id hF
  have hin : ∀ {u : Bool} {E : DrawnDiagram}, discSegments E (roundDisc 0 S.r) =
      range (fun e => ((S.inside b u).tail e, (S.inside b u).head e)) →
      discSupport E (roundDisc 0 S.r) =
        S.chords ∪ if u then S.uprightSides else S.levelSides := by
    intro u E hE
    rw [← S.support_inside b u, discSupport, hE, biUnion_range]
  have hval : ∀ q, q ∈ discSupport D (roundDisc 0 S.r) ∪ discSupport D' (roundDisc 0 S.r) ∪
      fanRegion (S.turnPolygon b) 0 → f q = 5 / 8 := by
    rintro q ((hq | hq) | hq)
    · obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
      rw [segment_eq_image_lineMap] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      simp [hseg x (.inl hx) t ht, cornerShift]
    · obtain ⟨x, hx, hq⟩ := mem_iUnion₂.1 hq
      rw [segment_eq_image_lineMap] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      simp [hseg x (.inr hx) t ht, cornerShift]
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hi
      simpa [Fin.sum_univ_three] using hfan i w h₀ h₁
  have hsheet : T.support = S.sheet := by
    rw [hsupp]
    rw [hin hD, hin hD', S.fanRegion_eq] at hval
    ext ⟨q, t⟩
    simp only [levelSupport, sheet, hin hD, hin hD', S.fanRegion_eq, mem_union, mem_ofPred_eq,
      mem_prod, mem_Icc, mem_singleton_iff, Bool.false_eq_true, if_false, if_true]
    constructor
    · rintro ((⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, rfl⟩)
      · rw [hval q (.inl (.inl hq))] at h₁
        exact hq.elim (fun h => .inl (.inl (.inl ⟨h, h₀, by linarith⟩)))
          fun h => .inl (.inl (.inr ⟨h, h₀, h₁⟩))
      · rw [hval q (.inl (.inr hq))] at h₀
        exact hq.elim (fun h => .inl (.inl (.inl ⟨h, by linarith, h₁⟩)))
          fun h => .inl (.inr ⟨h, h₀, h₁⟩)
      · exact .inr ⟨hq, hval q (.inr hq)⟩
    · rintro (((⟨hq, h₀, h₁⟩ | ⟨hq, h₀, h₁⟩) | ⟨hq, h₀, h₁⟩) | ⟨hq, rfl⟩)
      · have e := hval q (.inl (.inl (.inl hq)))
        rcases le_total t (5 / 8) with ht | ht
        · exact .inl (.inl ⟨.inl hq, h₀, e.symm ▸ ht⟩)
        · exact .inl (.inr ⟨.inl hq, e.symm ▸ ht, h₁⟩)
      · exact .inl (.inl ⟨.inr hq, h₀, (hval q (.inl (.inl (.inr hq)))).symm ▸ h₁⟩)
      · exact .inl (.inr ⟨.inr hq, (hval q (.inl (.inr (.inr hq)))).symm ▸ h₀, h₁⟩)
      · exact .inr ⟨hq, (hval q (.inr hq)).symm⟩
  obtain ⟨hconn, hball⟩ := S.isDisc_sheet
  refine ⟨hcoeff, hdots, fun x hx => ⟨?_, fun h => h.elim⟩⟩
  rw [hsheet] at hx ⊢
  rwa [hconn.connectedComponentIn hx]

end FloerLinks.MorseFlat.SquareInDisc

end
