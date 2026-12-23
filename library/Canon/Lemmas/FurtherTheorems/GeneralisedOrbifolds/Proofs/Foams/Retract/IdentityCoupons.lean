/-
Identity coupons on vertical ribbons.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Fusion
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.ColumnGraph

/-!
# Identity coupons on vertical ribbons

A local function takes the same value on the vertical ribbons over the marked points of a surface
with and without identity coupons.

## Main results

* `DGGPR.MarkTubes.eq_of_isLocalFunction`: identity coupons do not change a local function.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open CGP (tubeCentre)
open SkeinStructure.GraphBasis DGGPR.Spanning

noncomputable section

universe v u w w'

namespace DGGPR.MarkTubes

variable {P : Type w} {S₀ : DecoratedSurface P} {n : ℕ} (T : MarkTubes S₀ n) {B : Type u}

/-- Straight lines over the middle of the square go to lines over the marked points. -/
theorem image_rowLines_columnMap (i : Fin n) (x : B) (I : Set ℝ) :
    (fun z => (T.columnMap i z.1, fderiv ℝ (T.columnMap i) z.1 z.2.1,
        fderiv ℝ (T.columnMap i) z.1 z.2.2.1, z.2.2.2)) ''
      rowLines (.of (x, (T.mark i).positive)) (fun a _ => a) I =
        T.line i x ((fun t => (t + 2) / 5) '' I) := by
  have h : ∀ t a b c : ℝ, (T.columnMap i (1 / 2, 1 / 2, t),
      fderiv ℝ (T.columnMap i) (1 / 2, 1 / 2, t) (0, 0, a),
      fderiv ℝ (T.columnMap i) (1 / 2, 1 / 2, t) (b, 0, c), x) =
      (((tubeCentre n i).1, (tubeCentre n i).2, (t + 2) / 5), (0, 0, a / 5),
        (T.width i * b * (T.frame i).1, T.width i * b * (T.frame i).2, c / 5), x) :=
    fun t a b c => by
      rw [fderiv_columnMap, columnLin_apply, columnLin_apply, columnMap_apply]
      simp [mul_assoc]
  have hw := T.width_pos i
  ext z
  constructor
  · rintro ⟨w, hw', rfl⟩
    obtain ⟨a, ha, t, ht, x', hx, y, hy, k, rfl⟩ := mem_rowLines_straight.1 hw'
    obtain rfl : a = ((1 / 2, 1 / 2), (1, 0), x, (T.mark i).positive) := ha
    refine ⟨_, ⟨t, ht, rfl⟩, x' / 5, by positivity, T.width i * y, by positivity, k / 5, ?_⟩
    have h' := h t (x' * outward (T.mark i).positive) y k
    simp only [mul_one, mul_zero]
    rw [h', div_mul_eq_mul_div]
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨_, mem_rowLines_straight.2 ⟨((1 / 2, 1 / 2), (1, 0), x, (T.mark i).positive), rfl, t,
      ht, 5 * a, by positivity, b / T.width i, by positivity, 5 * c, rfl⟩, ?_⟩
    have h' := h t (5 * a * outward (T.mark i).positive) (b / T.width i) (5 * c)
    simp only [mul_one, mul_zero]
    rw [h', mul_div_cancel₀ b hw.ne', mul_div_cancel_left₀ c (by norm_num), mul_assoc,
      mul_div_cancel_left₀ _ (by norm_num)]

/-- The columns of different marked points are disjoint. -/
theorem disjoint_image_columnMap :
    Pairwise fun i j => Disjoint (T.columnMap i '' column) (T.columnMap j '' column) := by
  refine fun i j hij => disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  exact hij (CGP.eq_of_mem_tube (T.columnMap_mem_tube i hp.1) (e ▸ T.columnMap_mem_tube j hq.1))

variable [Category.{v} B]

/-- The vertical ribbons outside the columns. -/
def margins (X : Fin n → B) : Figure B :=
  (⋃ i, T.line i (X i) (Ioc 0 (1 / 5) ∪ Ico (4 / 5) 1), ∅)

/-- The ribbons outside the columns avoid the columns. -/
theorem avoids_margins (X : Fin n → B) (i : Fin n) : Avoids (T.margins X) (T.columnMap i) := by
  refine ⟨fun z hz => ?_, fun w hw => hw.elim⟩
  obtain ⟨j, t, ht, a, -, b, -, c, rfl⟩ := mem_iUnion.1 hz
  rintro ⟨⟨x, y, s⟩, hp, e⟩
  rw [columnMap_apply] at e
  have e' : (s + 2) / 5 = t := congrArg (fun x => x.2.2) e
  have hs : s ∈ Ioo (-1) 2 := hp.2
  rcases ht with ht | ht
  · linarith [hs.1, ht.2]
  · linarith [hs.2, ht.1]

variable [MonoidalCategory B] [RightRigidCategory B]

/-- The figure of a coupon with one ribbon below and one above. -/
theorem figure_coupon_of (a : B × Bool)
    (f : RibbonDiagramB.obj (.of a) ⟶ RibbonDiagramB.obj (.of a)) :
    (RibbonDiagramB.coupon (.of a) (.of a) f).figure =
      (rowLines (.of a) (fun a _ => a) (Icc 0 (1 / 3) ∪ Icc (2 / 3) 1),
        {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk f)}) := by
  have hleg : ∀ top s, RibbonDiagramB.leg top (1 / 2) s =
      ((1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3) : ℝ × ℝ × ℝ) := fun top s => by
    rw [RibbonDiagramB.leg_apply]
    norm_num
  have hdleg : ∀ top s, deriv (RibbonDiagramB.leg top (1 / 2)) s =
      ((0, 0, 1 / 3) : ℝ × ℝ × ℝ) := fun top s => by
    rw [RibbonDiagramB.deriv_leg]
    norm_num
  refine Prod.ext ?_ ?_
  · ext z
    rw [mem_rowLines_straight]
    show z ∈ ((⨆ z ∈ (RibbonDiagramB.places (.of a)).zip (RibbonDiagramB.ends (.of a)),
        RibbonDiagramB.legFigure false z.1 z.2).1 ∪
      (⨆ z ∈ (RibbonDiagramB.places (.of a)).zip (RibbonDiagramB.ends (.of a)),
        RibbonDiagramB.legFigure true z.1 z.2).1) ∪ ∅ ↔ _
    rw [union_empty, mem_union, RibbonDiagramB.mem_iSup_legFigure_iff,
      RibbonDiagramB.mem_iSup_legFigure_iff]
    have hY : ∀ j, RibbonDiagramB.rowY (.of a) j = 1 / 2 := fun j => by
      have : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
      subst this
      exact congrArg Prod.snd (Block.app_one _)
    have hE : ∀ j, RibbonDiagramB.rowEnd (.of a) j = a := fun j => by
      have : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
      subst this
      rfl
    have hz : ∀ top s x b c, (RibbonDiagramB.leg top (1 / 2) s,
        (x * outward a.2) • deriv (RibbonDiagramB.leg top (1 / 2)) s,
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (RibbonDiagramB.leg top (1 / 2)) s, a.1) =
        (((1 / 2, 1 / 2, (if top then 2 / 3 else 0) + s / 3), (0, 0, x / 3 * outward a.2),
          (b, 0, c / 3), a.1) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × B) :=
      fun top s x b c => by
        rw [hleg, hdleg]
        simp [div_eq_mul_inv]
        ring
    simp only [hY, hE, hz]
    constructor
    · rintro (⟨j, s, hs, x, hx, b, hb, c, rfl⟩ | ⟨j, s, hs, x, hx, b, hb, c, rfl⟩)
      · exact ⟨((1 / 2, 1 / 2), (1, 0), a), rfl, s / 3,
          Or.inl ⟨by linarith [hs.1], by linarith [hs.2]⟩, x / 3, by positivity, b, hb, c / 3,
          by simp⟩
      · exact ⟨((1 / 2, 1 / 2), (1, 0), a), rfl, 2 / 3 + s / 3,
          Or.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩, x / 3, by positivity, b, hb, c / 3,
          by simp⟩
    · rintro ⟨_, rfl, t, ht | ht, x, hx, b, hb, c, rfl⟩
      · refine Or.inl ⟨⟨0, Nat.one_pos⟩, 3 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 3 * x,
          by positivity, b, hb, 3 * c, ?_⟩
        simp
      · refine Or.inr ⟨⟨0, Nat.one_pos⟩, 3 * t - 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 3 * x,
          by positivity, b, hb, 3 * c, ?_⟩
        simp
        ring
  · show (⨆ z ∈ (RibbonDiagramB.places (.of a)).zip (RibbonDiagramB.ends (.of a)),
        RibbonDiagramB.legFigure false z.1 z.2).2 ∪
      (⨆ z ∈ (RibbonDiagramB.places (.of a)).zip (RibbonDiagramB.ends (.of a)),
        RibbonDiagramB.legFigure true z.1 z.2).2 ∪
      {(unitSquare.domRestrict RibbonDiagramB.square, Arrow.mk (𝟙 _ ≫ f ≫ 𝟙 _))} = _
    rw [RibbonDiagramB.iSup_legFigure_snd, RibbonDiagramB.iSup_legFigure_snd, union_empty,
      empty_union, Category.id_comp, Category.comp_id]

/-- Straight ribbons in the column of a marked point. -/
theorem map_columnFigure_id (i : Fin n) (x : B) :
    (columnFigure (RibbonDiagramB.id (.of (x, (T.mark i).positive)))).map (T.columnMap i) =
      (T.line i x (Ioo (1 / 5) (4 / 5)), ∅) := by
  rw [columnFigure_id]
  refine Prod.ext ((T.image_rowLines_columnMap i x _).trans (congrArg _ ?_)) (image_empty _)
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact fun ht => ⟨5 * t - 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩

/-- A coupon in the column of a marked point. -/
theorem map_columnFigure_coupon (i : Fin n) (x : B)
    (f : RibbonDiagramB.obj (.of (x, (T.mark i).positive)) ⟶
      RibbonDiagramB.obj (.of (x, (T.mark i).positive))) :
    (columnFigure (RibbonDiagramB.coupon _ _ f)).map (T.columnMap i) =
      (T.line i x (Ioc (1 / 5) (7 / 15) ∪ Ico (8 / 15) (4 / 5)),
        {(unitSquare.domRestrict (T.plaque i), Arrow.mk f)}) := by
  have h1 : (columnFigure (RibbonDiagramB.coupon _ _ f)).1 =
      rowLines (.of (x, (T.mark i).positive)) (fun a _ => a)
        (Ioc (-1) (1 / 3) ∪ Ico (2 / 3) 2) := by
    rw [columnFigure_fst, figure_coupon_of]
    ext z
    constructor
    · rintro (⟨a, ha, t, ht | ht, h⟩ | ⟨a, ha, t, ht | ht, h⟩)
      · exact ⟨a, ha, t, Or.inl ⟨ht.1, by linarith [ht.2]⟩, h⟩
      · exact ⟨a, ha, t, Or.inr ⟨by linarith [ht.1], ht.2⟩, h⟩
      · exact ⟨a, ha, t, Or.inl ⟨by linarith [ht.1], ht.2⟩, h⟩
      · exact ⟨a, ha, t, Or.inr ⟨ht.1, by linarith [ht.2]⟩, h⟩
    · rintro ⟨a, ha, t, ht | ht, h⟩
      · rcases le_or_gt t 0 with h0 | h0
        · exact Or.inl ⟨a, ha, t, Or.inl ⟨ht.1, h0⟩, h⟩
        · exact Or.inr ⟨a, ha, t, Or.inl ⟨h0.le, ht.2⟩, h⟩
      · rcases le_or_gt 1 t with h0 | h0
        · exact Or.inl ⟨a, ha, t, Or.inr ⟨h0, ht.2⟩, h⟩
        · exact Or.inr ⟨a, ha, t, Or.inr ⟨ht.1, h0.le⟩, h⟩
  refine Prod.ext ?_ ?_
  · show _ '' (columnFigure _).1 = _
    rw [h1]
    refine (T.image_rowLines_columnMap i x _).trans (congrArg _ ?_)
    ext t
    constructor
    · rintro ⟨s, hs | hs, rfl⟩
      · exact Or.inl ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact Or.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rintro (ht | ht)
      · exact ⟨5 * t - 2, Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
      · exact ⟨5 * t - 2, Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  · show _ '' (RibbonDiagramB.coupon _ _ f).figure.2 = _
    rw [figure_coupon_of, image_singleton]
    rfl

/-- Figures of ribbon diagrams continued to the column lie in the column. -/
theorem inColumn_columnFigure {a b : FreeMonoidalCategory (B × Bool)} (E : RibbonDiagramB B a b) :
    InColumn (columnFigure E) := by
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn E
  rw [← diagramColumnFigure_eq_columnFigure hD]
  exact ⟨fun z hz => hz.2, (mem_column_diagramColumnFigure D).2⟩

/-- The vertical ribbons and their parts in the columns. -/
theorem margins_sup_id (X : Fin n → B) :
    T.margins X ⊔ ⨆ i, (columnFigure (RibbonDiagramB.id (.of (X i, (T.mark i).positive)))).map
      (T.columnMap i) = innerFigure (T.strands X).diagram.figure := by
  rw [iSup_congr fun i => T.map_columnFigure_id i (X i), innerFigure_strands]
  refine Prod.ext ?_ ?_
  · show (⋃ i, T.line i (X i) (Ioc 0 (1 / 5) ∪ Ico (4 / 5) 1)) ∪ (⨆ i, _ : Figure B).1 = _
    rw [Prod.fst_iSup, iSup_eq_iUnion, ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    rw [← line_union]
    congr 1
    ext t
    simp only [mem_union, mem_Ioc, mem_Ico, mem_Ioo]
    grind
  · show ∅ ∪ (⨆ i, _ : Figure B).2 = ∅
    rw [Prod.snd_iSup, iSup_eq_iUnion, iUnion_empty, union_empty]

/-- The vertical ribbons with coupons and their parts in the columns. -/
theorem margins_sup_coupon (X : Fin n → B)
    (f : ∀ i, RibbonDiagramB.obj (.of (X i, (T.mark i).positive)) ⟶
      RibbonDiagramB.obj (.of (X i, (T.mark i).positive))) :
    T.margins X ⊔ ⨆ i, (columnFigure (RibbonDiagramB.coupon (.of (X i, (T.mark i).positive))
      (.of (X i, (T.mark i).positive)) (f i))).map (T.columnMap i) =
        innerFigure (T.columnAssembly X X f).diagram.figure := by
  rw [iSup_congr fun i => T.map_columnFigure_coupon i (X i) _]
  refine (Prod.ext ?_ ?_).trans (T.innerFigure_columnAssembly f).symm
  · show (⋃ i, T.line i (X i) (Ioc 0 (1 / 5) ∪ Ico (4 / 5) 1)) ∪ (⨆ i, _ : Figure B).1 = _
    rw [Prod.fst_iSup, iSup_eq_iUnion, ← iUnion_union_distrib, ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    rw [← line_union, ← line_union]
    congr 1
    ext t
    simp only [mem_union, mem_Ioc, mem_Ico]
    grind
  · show ∅ ∪ (⨆ i, _ : Figure B).2 = _
    rw [Prod.snd_iSup, iSup_eq_iUnion, empty_union, iUnion_singleton_eq_range]
    rfl

variable [Category.{w'} P] [MonoidalCategory P] [RightRigidCategory P]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {X : Fin n → C} {A : Set (MarkedPoint C S₀.surface)}
  (hA : A = range fun i => T.coloured i (X i)) (hf : A.Finite) (hinj : InjOn MarkedPoint.pt A)

/-- The columns lie in the region where graphs are drawn. -/
theorem isChartInto_columnMap (i : Fin n) :
    IsChartInto (drawingSpace (T.strandCylinder hA hf hinj)) column
      (T.columnMap i ⁻¹' drawingSpace (T.strandCylinder hA hf hinj)) (T.columnMap i) := by
  refine ⟨(isOpen_drawingSpace _).preimage (T.contDiff_columnMap i).continuous, fun p hp => ?_,
    (T.contDiff_columnMap i).contDiffOn, (T.columnMap_injective i).injOn, fun p hp => hp,
    fun p _ => by rw [fderiv_columnMap]; exact T.det3_columnLin i⟩
  have h1 := T.columnMap_mem_tube i hp.1
  have h2 : (T.columnMap i p).2.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [show p = (p.1, p.2.1, p.2.2) from rfl, columnMap_apply]
    constructor <;> linarith [hp.2.1, hp.2.2]
  exact ⟨⟨⟨i, h1⟩, h2⟩, Finger.tube_subset_openSquare n i h1, h2⟩

variable [BraidedCategory C] [Preadditive C] {k : Type*} [CommRing k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {N : Type*} [AddCommGroup N] [Module k N]

/-- **Identity coupons are removed.** -/
theorem eq_of_isLocalFunction {v : DecoratedCobordism (C := C)
      ⟨S₀.toExtendedSurface, A, hf, hinj⟩ ⟨S₀.toExtendedSurface, A, hf, hinj⟩ → N}
    (hv : IsLocalFunction k θ v) :
    v ⟨BordismB.cylinder S₀.surface, T.columnGraph hA hA hf hinj hf hinj fun _ => 𝟙 _, 0⟩ =
      v (T.strandCylinder hA hf hinj) := by
  by_cases h : T.nhd.Nonempty
  · set M := T.strandCylinder hA hf hinj
    set Γ : Fin n → Figure C := fun i =>
      columnFigure (RibbonDiagramB.id (.of (X i, (T.mark i).positive)))
    set Γ' : Fin n → Figure C := fun i => columnFigure (RibbonDiagramB.coupon
      (.of (X i, (T.mark i).positive)) (.of (X i, (T.mark i).positive)) (𝟙 _))
    have hstep : ∀ i rest, Avoids rest (T.columnMap i) →
        IsShown M (rest ⊔ (Γ i).map (T.columnMap i)) →
        figureValue v M (rest ⊔ (Γ i).map (T.columnMap i)) ∈ ClosureOperator.id (Set N)
          {x | ∃ Δ ∈ ({Γ' i} : Set (Figure C)), IsShown M (rest ⊔ Δ.map (T.columnMap i)) ∧
            x = figureValue v M (rest ⊔ Δ.map (T.columnMap i))} := fun i rest hrest hsh => by
      obtain ⟨L, hL⟩ := hv.exists_columnMap _ (T.isChartInto_columnMap hA hf hinj i) hrest hsh
      obtain ⟨h1, h2⟩ := hL (RibbonDiagramB.coupon (.of (X i, (T.mark i).positive))
        (.of (X i, (T.mark i).positive)) (𝟙 _))
      exact ⟨_, rfl, h1, (hL _).2.trans h2.symm⟩
    obtain ⟨Δ, hΔ, -, hval⟩ := mem_closure_regions (M := M) (figureValue v M)
      (ClosureOperator.id (Set N)) T.columnMap T.disjoint_image_columnMap Γ (fun i => {Γ' i})
      (fun i => inColumn_columnFigure _) (fun i Δ hΔ => hΔ ▸ inColumn_columnFigure _) hstep
      (T.avoids_margins X) ((T.margins_sup_id X).symm ▸
        isShown_innerFigure (M := M) (T.strands X).diagram T.support_strands_subset)
    obtain rfl : Δ = Γ' := funext hΔ
    rw [T.margins_sup_id, T.margins_sup_coupon] at hval
    exact (hv.figureValue_eq (M := M) (T.columnAssembly X X fun _ => 𝟙 _).diagram
      (T.support_columnAssembly_subset _) (.refl _) (map_refl _).symm).symm.trans
        (hval.symm.trans (hv.figureValue_eq (M := M) (T.strands X).diagram
          T.support_strands_subset (.refl _) (map_refl _).symm))
  · refine hv.congr ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, rfl⟩
    rw [figure_eq_empty _ h, figure_eq_empty _ h]
    exact Prod.ext (image_empty _) (image_empty _)

end DGGPR.MarkTubes

end
