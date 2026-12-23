import Canon.Lemmas.Links2.RibbonSlices.DrawnRows
import Canon.Lemmas.Links2.RibbonSlices.Slices

/-!
# The drawings of elementary ribbon graphs

The drawings of crossings, minima, maxima and coupons in the cube (`RibbonDiagramB.figure`) are
elementary layers between the two faces of the cube.
-/

open CategoryTheory RibbonGraphB Set
open scoped ContDiff

universe v u

noncomputable section

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Crossings -/

/-- The drawing of two ribbons that exchange their places, one in front of the other, is a
crossing. -/
theorem isPiece_cross (x y : C × Bool) (front : Bool) {a a' : ℝ}
    (ha : if front then a' < a else a < a') :
    IsPiece (crossFigure x y a a') 0 1 (Piece.crossing x y front) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz, hzt⟩ := exists_mem_cross x a 0 (1 / 2) hhalf
  obtain ⟨z', hz', hzt'⟩ := exists_mem_cross y a' (1 / 2) 0 hhalf
  have hU : z ∈ (crossFigure x y a a').1 := Or.inl hz
  have hU' : z' ∈ (crossFigure x y a a').1 := Or.inr hz'
  have hne : a ≠ a' := by
    rintro rfl
    cases front <;> simp at ha
  have k : z.1 = (a + 1 / 4, 1 / 2, 1 / 2) ∧ 0 < z.2.1.2.1 / z.2.1.2.2 ∧ z.2.2.2 = x.1 ∧
      0 < outward x.2 * z.2.1.2.2 := by
    refine (of_mem_cross_half hU hzt).resolve_right fun h => hne ?_
    have := (of_mem_cross hz).2.2.2.2 hzt
    rw [h.1] at this
    exact (add_right_cancel this).symm
  have k' : z'.1 = (a' + 1 / 4, 1 / 2, 1 / 2) ∧ z'.2.1.2.1 / z'.2.1.2.2 < 0 ∧ z'.2.2.2 = y.1 ∧
      0 < outward y.2 * z'.2.1.2.2 := by
    refine (of_mem_cross_half hU' hzt').resolve_left fun h => hne ?_
    have := (of_mem_cross hz').2.2.2.2 hzt'
    rw [h.1] at this
    exact add_right_cancel this
  refine ⟨fun z hz _ => flat_cross x y a a' z hz, 1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num,
    fun h hh => isRowAt_cross_below x y a a' hh, fun h hh => isRowAt_cross_above x y a a' hh, rfl, ?_,
    z, hU, z', hU', fun w hw => ⟨fun hwt => ?_, ?_⟩, ?_, ?_, k'.2.1.trans k.2.1, k.2.2,
    k'.2.2⟩
  · rintro κ (⟨k, hk, -⟩ | ⟨k, hk, -⟩)
    exacts [hk.elim, hk.elim]
  · rcases of_mem_cross_half hw hwt with h | h
    exacts [Or.inl (h.1.trans k.1.symm), Or.inr (h.1.trans k'.1.symm)]
  · rintro (h | h)
    exacts [h ▸ hzt, h ▸ hzt']
  · rw [k.1, k'.1]
  · rw [k.1, k'.1]
    cases front <;> simpa using ha

/-- The drawing of a crossing of two strands is the crossing in which the first strand passes in
front. -/
theorem isPiece_figure_crossing (x y : C × Bool) :
    IsPiece (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure 0 1 (Piece.crossing x y true) :=
  isPiece_cross x y true (a := 1 / 2) (a' := 0) (by norm_num)

/-- The drawing of an inverse crossing is the crossing in which the strand that starts on the left
passes behind. -/
theorem isPiece_figure_crossingInv (x y : C × Bool) :
    IsPiece (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure 0 1 (Piece.crossing y x false) :=
  isPiece_cross y x false (a := 0) (a' := 1 / 2) (by norm_num)

/-! ### Minima and maxima -/

/-- The drawing of a minimum. -/
theorem isPiece_figure_cup (V : C) :
    IsPiece (RibbonDiagramB.cup V).figure 0 1 (Piece.cup V true) := by
  obtain ⟨h0, hf, h1, h2, h3⟩ := rows_figure_cup V
  exact ⟨fun z hz _ => hf z hz, 1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, fun h hh => h1 h hh.2,
    h2, rfl, by simp [h0], h3⟩

/-- The drawing of a maximum. -/
theorem isPiece_figure_cap (V : C) :
    IsPiece (RibbonDiagramB.cap V).figure 0 1 (Piece.cap V false) := by
  obtain ⟨h0, hf, h1, h2, h3⟩ := rows_figure_cap V
  exact ⟨fun z hz _ => hf z hz, 1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, h1,
    fun h hh => h2 h hh.1, rfl, by simp [h0], h3⟩

/-! ### Coupons -/

/-- The objects attached to the entries of a row are those of its signed colours. -/
theorem endObjs_eq (X : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB.endObjs X = (RibbonDiagramB.ends X).map RibbonDiagramB.signedObj := by
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => simp [RibbonDiagramB.endObjs, RibbonDiagramB.ends, ihX, ihY]

/-- The drawing of a coupon between two rows. -/
theorem isPiece_figure_coupon {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    (g : tensorList ((RibbonDiagramB.ends X).map RibbonDiagramB.signedObj) ⟶
      tensorList ((RibbonDiagramB.ends Y).map RibbonDiagramB.signedObj))
    (hg : Arrow.mk g =
      Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv)) :
    IsPiece (RibbonDiagramB.coupon X Y f).figure 0 1 (Piece.coupon g) := by
  set A : Figure C := ⨆ l ∈ (RibbonDiagramB.places X).zip (RibbonDiagramB.ends X),
    RibbonDiagramB.legFigure false l.1 l.2 with hA
  set B : Figure C := ⨆ l ∈ (RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y),
    RibbonDiagramB.legFigure true l.1 l.2 with hB
  have e : (RibbonDiagramB.coupon X Y f).figure =
      A ⊔ B ⊔ (∅, {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk g)}) := by
    rw [hg]
    rfl
  have hA2 : A.2 = ∅ := by simp [hA, Prod.snd_iSup, RibbonDiagramB.legFigure]
  have hB2 : B.2 = ∅ := by simp [hB, Prod.snd_iSup, RibbonDiagramB.legFigure]
  have hAh : ∀ z ∈ A.1, z.1.2.2 ≤ 1 / 3 := fun z hz => by simpa using height_legs hz
  have hBh : ∀ z ∈ B.1, 2 / 3 ≤ z.1.2.2 := fun z hz => by simpa using height_legs hz
  have hcoup : ∀ κ ∈ (A ⊔ B ⊔ (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
      Arrow.mk g)}) : Figure C).2, κ = (unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk g) := by
    rintro κ ((h | h) | h)
    · rw [hA2] at h
      exact h.elim
    · rw [hB2] at h
      exact h.elim
    · exact h
  have hsq : ∀ q : unitSquare, RibbonDiagramB.square q.1 =
      (1 / 2, 1 / 4 + q.1.1 / 2, 1 / 3 + q.1.2 / 3) := fun q => rfl
  rw [e]
  refine ⟨?_, 1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, fun h hh => ?_, fun h hh => ?_,
    by norm_num, _, Or.inr rfl, fun k hk _ => hcoup k hk, fun q => ⟨fun h => ?_, fun h => ?_⟩,
    fun q q' => ?_, fun q q' h h' => ?_, ?_⟩
  · rintro z ((hz | hz) | hz) -
    exacts [Or.inl (Or.inl (flat_legs z hz)), Or.inl (Or.inr (flat_legs z hz)), hz.elim]
  · have := isRowAt_legs false X (s := 3 * h) ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have eh : (if (false : Bool) = true then (2 / 3 : ℝ) else 0) + 3 * h / 3 = h := by
      simp only [Bool.false_eq_true, if_false]
      ring
    rw [eh] at this
    refine this.congr (fun z hz => ⟨?_, fun h => Or.inl (Or.inl h)⟩) fun κ hκ ⟨q, hq⟩ => ?_
    · rintro ((h' | h') | h')
      · exact h'
      · linarith [hBh z h', hh.2]
      · exact h'.elim
    · rw [hcoup κ hκ] at hq
      have : 1 / 3 + q.1.2 / 3 = h := hq
      linarith [q.2.2.1, hh.2]
  · have := isRowAt_legs true Y (s := 3 * h - 2) ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have eh : (if (true : Bool) = true then (2 / 3 : ℝ) else 0) + (3 * h - 2) / 3 = h := by
      simp only [if_true]
      ring
    rw [eh] at this
    refine this.congr (fun z hz => ⟨?_, fun h => Or.inl (Or.inr h)⟩) fun κ hκ ⟨q, hq⟩ => ?_
    · rintro ((h' | h') | h')
      · linarith [hAh z h', hh.1]
      · exact h'
      · exact h'.elim
    · rw [hcoup κ hκ] at hq
      have : 1 / 3 + q.1.2 / 3 = h := hq
      linarith [q.2.2.2, hh.1]
  · show 1 / 3 + q.1.2 / 3 = 1 / 3
    rw [h]
    norm_num
  · show 1 / 3 + q.1.2 / 3 = 2 / 3
    rw [h]
    norm_num
  · show 1 / 3 + q.1.2 / 3 < 1 / 3 + q'.1.2 / 3 ↔ _
    constructor <;> intro h <;> linarith
  · show 1 / 4 + q.1.1 / 2 < 1 / 4 + q'.1.1 / 2
    linarith
  · rintro z ((hz | hz) | hz) hh
    · obtain ⟨l, hl, s, hs, x, -, b, -, c, rfl⟩ := mem_legs.1 hz
      have hy := ((RibbonDiagramB.isRect_of_mem_places X _ (List.of_mem_zip hl).1).app_mem
        RibbonDiagramB.centre_mem_openSquare).2
      have hs1 : s = 1 := by
        have : 1 / 3 ≤ (if (false : Bool) = true then (2 / 3 : ℝ) else 0) + s / 3 := hh.1
        simp only [Bool.false_eq_true, if_false] at this
        linarith [hs.2]
      refine ⟨⟨((l.1.app (1 / 2, 1 / 2)).2, 0), ⟨hy.1.le, hy.2.le⟩, by simp⟩, ?_⟩
      show RibbonDiagramB.square _ = RibbonDiagramB.leg _ _ _
      rw [hs1]
      simp only [RibbonDiagramB.square, RibbonDiagramB.leg, Bool.false_eq_true, if_false,
        smoothStep_of_ge (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)]
      exact Prod.ext rfl (Prod.ext (by ring) (by ring))
    · obtain ⟨l, hl, s, hs, x, -, b, -, c, rfl⟩ := mem_legs.1 hz
      have hy := ((RibbonDiagramB.isRect_of_mem_places Y _ (List.of_mem_zip hl).1).app_mem
        RibbonDiagramB.centre_mem_openSquare).2
      have hs0 : s = 0 := by
        have : (if (true : Bool) = true then (2 / 3 : ℝ) else 0) + s / 3 ≤ 2 / 3 := hh.2
        simp only [if_true] at this
        linarith [hs.1]
      refine ⟨⟨((l.1.app (1 / 2, 1 / 2)).2, 1), ⟨hy.1.le, hy.2.le⟩, by simp⟩, ?_⟩
      show RibbonDiagramB.square _ = RibbonDiagramB.leg _ _ _
      rw [hs0]
      simp only [RibbonDiagramB.square, RibbonDiagramB.leg, if_true,
        smoothStep_of_le (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      exact Prod.ext rfl (Prod.ext (by ring) (by ring))
    · exact hz.elim

end Published2.RibbonSlices
