import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# The points of one colour in a drawing

The points of one colour in the drawing of an expression in elementary graphs, and paths among them
to the rows of the expression.

## Main definitions

* `DGGPR.shade`: the points of one colour of a figure.
* `DGGPR.face`: the points of one colour of a row.
* `DGGPR.Hangs`: every point of the colour can be joined to the source or to the target.

## Main results

* `DGGPR.Hangs.comp`, `DGGPR.Hangs.tensor`: composites and juxtapositions.
* `DGGPR.isPathConnected_cup`, `DGGPR.isPathConnected_coupon`: arcs and coupons.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonDiagramB (boundary places ends endColours rowIso square leg obj legFigure point
  endColours_tensor endColours_unit endColours_of)

universe v u

noncomputable section

namespace DGGPR

/-! ### Joining points within a set -/

/-- Every point of a set can be joined, within the set, to a point of `P`. -/
def Reaches (S P : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ P, JoinedIn S p q

section

variable {S S' P P' Q : Set (ℝ × ℝ × ℝ)}

theorem Reaches.mono (h : Reaches S P) (hPQ : P ⊆ Q) : Reaches S Q :=
  fun p hp => let ⟨q, hq, hpq⟩ := h p hp; ⟨q, hPQ hq, hpq⟩

theorem Reaches.image (h : Reaches S P) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Continuous f) :
    Reaches (f '' S) (f '' P) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := h p hp
  exact ⟨_, ⟨q, hq, rfl⟩, hpq.map hf⟩

theorem Reaches.union (h : Reaches S P) (h' : Reaches S' P') : Reaches (S ∪ S') (P ∪ P') := by
  rintro p (hp | hp)
  · obtain ⟨q, hq, hpq⟩ := h p hp
    exact ⟨q, Or.inl hq, hpq.mono subset_union_left⟩
  · obtain ⟨q, hq, hpq⟩ := h' p hp
    exact ⟨q, Or.inr hq, hpq.mono subset_union_right⟩

theorem Reaches.trans (h : Reaches S P) (h' : Reaches S' Q) (hQ : Q ⊆ S) :
    Reaches (S ∪ S') P := by
  rintro p (hp | hp)
  · obtain ⟨q, hq, hpq⟩ := h p hp
    exact ⟨q, hq, hpq.mono subset_union_left⟩
  · obtain ⟨q, hq, hpq⟩ := h' p hp
    obtain ⟨r, hr, hqr⟩ := h q (hQ hq)
    exact ⟨r, hr, (hpq.mono subset_union_right).trans (hqr.mono subset_union_left)⟩

theorem Reaches.isPathConnected (h : IsPathConnected S) (h' : Reaches S' Q) (hQ : Q ⊆ S) :
    IsPathConnected (S ∪ S') := by
  obtain ⟨x, hx, h⟩ := h
  refine ⟨x, Or.inl hx, ?_⟩
  rintro p (hp | hp)
  · exact (h hp).mono subset_union_left
  · obtain ⟨q, hq, hpq⟩ := h' p hp
    exact ((h (hQ hq)).mono subset_union_left).trans (hpq.symm.mono subset_union_right)

end

/-! ### The points of one colour -/

variable {C : Type u} [Category.{v} C] {V : C} {A : Set (Arrow C)}

/-- The points of the ribbons of colour `V` of a figure, and of its coupons with colours in `A`. -/
def shade (V : C) (A : Set (Arrow C)) (T : Figure C) : Set (ℝ × ℝ × ℝ) :=
  {p | (∃ z ∈ T.1, z.2.2.2 = V ∧ z.1 = p) ∨ ∃ κ ∈ T.2, κ.2 ∈ A ∧ ∃ q, κ.1 q = p}

theorem shade_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) :
    shade V A (T.map h) = h '' shade V A T := by
  ext p
  constructor
  · rintro (⟨_, ⟨z, hz, rfl⟩, hV, rfl⟩ | ⟨_, ⟨κ, hκ, rfl⟩, hA, q, rfl⟩)
    · exact ⟨z.1, Or.inl ⟨z, hz, hV, rfl⟩, rfl⟩
    · exact ⟨κ.1 q, Or.inr ⟨κ, hκ, hA, q, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, hV, rfl⟩ | ⟨κ, hκ, hA, q, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨z, hz, rfl⟩, hV, rfl⟩
    · exact Or.inr ⟨_, ⟨κ, hκ, rfl⟩, hA, q, rfl⟩

theorem mem_shade_iSup {ι : Sort*} {T : ι → Figure C} {p : ℝ × ℝ × ℝ} :
    p ∈ shade V A (⨆ i, T i) ↔ ∃ i, p ∈ shade V A (T i) := by
  simp only [shade, Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro (⟨z, ⟨i, hz⟩, h⟩ | ⟨κ, ⟨i, hκ⟩, h⟩)
    exacts [⟨i, Or.inl ⟨z, hz, h⟩⟩, ⟨i, Or.inr ⟨κ, hκ, h⟩⟩]
  · rintro ⟨i, ⟨z, hz, h⟩ | ⟨κ, hκ, h⟩⟩
    exacts [Or.inl ⟨z, ⟨i, hz⟩, h⟩, Or.inr ⟨κ, ⟨i, hκ⟩, h⟩]

theorem shade_sup (T U : Figure C) : shade V A (T ⊔ U) = shade V A T ∪ shade V A U := by
  ext p
  rw [sup_eq_iSup, mem_shade_iSup, Bool.exists_bool, or_comm]
  rfl

theorem shade_mono {T U : Figure C} (h : T ≤ U) : shade V A T ⊆ shade V A U := by
  rw [← sup_eq_right.2 h, shade_sup]
  exact subset_union_left

/-- The points of colour `V` of a row, at the height `t`. -/
def face (V : C) (X : FreeMonoidalCategory (C × Bool)) (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ a ∈ (boundary X).pts, a.2.2.1 = V ∧ (a.1.1, a.1.2, t) = p}

omit [Category.{v} C] in
theorem face_tensor (X Y : FreeMonoidalCategory (C × Bool)) (t : ℝ) :
    face V (X.tensor Y) t = (Block.tube fun _ => Block.lHalf) '' face V X t ∪
      (Block.tube fun _ => Block.rHalf) '' face V Y t := by
  ext p
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hV, rfl⟩
    · exact Or.inl ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩ | ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨a, ha, rfl⟩, hV, rfl⟩
    · exact ⟨_, Or.inr ⟨a, ha, rfl⟩, hV, rfl⟩

omit [Category.{v} C] in
theorem face_of (a : C × Bool) (t : ℝ) :
    face V (.of a) t = {p | a.1 = V ∧ (1 / 2, 1 / 2, t) = p} := by
  ext p
  constructor
  · rintro ⟨_, rfl, hV, rfl⟩
    exact ⟨hV, rfl⟩
  · rintro ⟨hV, rfl⟩
    exact ⟨_, rfl, hV, rfl⟩

omit [Category.{v} C] in
theorem image_squeeze_face (X : FreeMonoidalCategory (C × Bool)) (top : Bool) (t : ℝ) :
    squeeze top '' face V X t = face V X ((level top + t) / 2) := by
  ext p
  constructor
  · rintro ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩
    exact ⟨a, ha, hV, rfl⟩
  · rintro ⟨a, ha, hV, rfl⟩
    exact ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩

omit [Category.{v} C] in
/-- The point of an entry of a row. -/
theorem mem_face_of_mem_zip {X : FreeMonoidalCategory (C × Bool)} {m : Block} {a : C × Bool}
    (h : (m, a) ∈ (places X).zip (ends X)) (t : ℝ) :
    (((m.app (1 / 2, 1 / 2)).1, (m.app (1 / 2, 1 / 2)).2, t) : ℝ × ℝ × ℝ) ∈ face a.1 X t := by
  refine ⟨Boundary.movePt m ((1 / 2, 1 / 2), (1, 0), a.1, a.2), ?_, rfl, rfl⟩
  rw [RibbonDiagramB.boundary_pts_eq]
  exact mem_iUnion₂.2 ⟨(m, a), h, _, rfl, rfl⟩

theorem continuous_squeeze (top : Bool) : Continuous (squeeze top) := by
  unfold squeeze
  fun_prop

theorem continuous_tube {P : ℝ → Block} (hP : Continuous P) : Continuous (Block.tube P) := by
  unfold Block.tube Block.app
  fun_prop

/-! ### Points that hang on a row -/

variable [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)}

/-- The points of the rows of an expression are points of its ribbons. -/
theorem exists_mem_figure (T : RibbonDiagramB C X Y) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (boundary (if top then Y else X)).pts) :
    ∃ z ∈ T.figure.1, z.2.2.2 = a.2.2.1 ∧ z.1 = (a.1.1, a.1.2, level top) := by
  obtain ⟨D, hD⟩ := T.isDrawn
  have ha' : a ∈ (if top then boundary Y else boundary X).pts := by
    cases top <;> exact ha
  obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha'
  obtain ⟨top', a', ha'', h1, -, h2⟩ := D.free_end b hb
  have h3 : (a'.1.1, a'.1.2, level top') = (a.1.1, a.1.2, level top) := h2.1.symm.trans hb'
  obtain rfl : top' = top := level_injective (congrArg (fun p => p.2.2) h3)
  have h4 : a' = a := Boundary.position_injective _ a' ha'' a ha'
    (Prod.ext (congrArg (fun p => p.1) h3) (congrArg (fun p => p.2.1) h3))
  rw [← hD]
  exact ⟨(D.strand b.1 (level b.2),
    (1 * outward (D.graph.dir b.1)) • deriv (D.strand b.1) (level b.2),
    (1 : ℝ) • D.framing b.1 (level b.2) + (0 : ℝ) • deriv (D.strand b.1) (level b.2),
    D.colouring.ribbon b.1), ⟨b.1, level b.2, level_mem_Icc b.2, 1, one_pos, 1, one_pos, 0, rfl⟩,
    h1.trans (by rw [h4]), hb'⟩

theorem face_subset_shade (T : RibbonDiagramB C X Y) (top : Bool) :
    face V (if top then Y else X) (level top) ⊆ shade V A T.figure := by
  rintro _ ⟨a, ha, hV, rfl⟩
  obtain ⟨z, hz, h1, h2⟩ := exists_mem_figure T top ha
  exact Or.inl ⟨z, hz, h1.trans hV, h2⟩

/-- Every point of colour `V` in the drawing can be joined to a point of the target or source. -/
def Hangs (V : C) (A : Set (Arrow C)) (top : Bool) (T : RibbonDiagramB C X Y) : Prop :=
  Reaches (shade V A T.figure) (face V (if top then Y else X) (level top))

variable {T : RibbonDiagramB C X Y} {f : RibbonDiagramB C X Y} {top : Bool}

theorem Hangs.shade_eq_empty (h : Hangs V A top T)
    (h0 : face V (if top then Y else X) (level top) = ∅) : shade V A T.figure = ∅ :=
  eq_empty_of_forall_notMem fun p hp =>
    let ⟨q, hq, _⟩ := h p hp; (h0 ▸ hq : q ∈ (∅ : Set _)).elim

theorem hangs_of_eq_empty (h : shade V A T.figure = ∅) : Hangs V A top T :=
  fun p hp => (h ▸ hp : p ∈ (∅ : Set _)).elim

theorem hangs_of_isPathConnected (h : IsPathConnected (shade V A T.figure))
    (h0 : (face V (if top then Y else X) (level top)).Nonempty) : Hangs V A top T := by
  obtain ⟨q, hq⟩ := h0
  exact fun p hp => ⟨q, hq, h.joinedIn p hp q (face_subset_shade T top hq)⟩

theorem shade_comp (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C Y Z) :
    shade V A (f.comp g).figure =
      squeeze false '' shade V A f.figure ∪ squeeze true '' shade V A g.figure := by
  rw [← shade_map, ← shade_map, ← shade_sup]
  rfl

theorem shade_tensor (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C X' Y') :
    shade V A (f.tensor g).figure =
      (Block.tube fun _ => Block.lHalf) '' shade V A f.figure ∪
        (Block.tube fun _ => Block.rHalf) '' shade V A g.figure := by
  rw [← shade_map, ← shade_map, ← shade_sup]
  rfl

theorem Hangs.comp {g : RibbonDiagramB C Y Z} (hf : Hangs V A top f) (hg : Hangs V A top g) :
    Hangs V A top (f.comp g) := by
  have h1 := hf.image (continuous_squeeze false)
  have h2 := hg.image (continuous_squeeze true)
  have h3 := image_mono (f := squeeze false) (face_subset_shade (V := V) (A := A) f true)
  have h4 := image_mono (f := squeeze true) (face_subset_shade (V := V) (A := A) g false)
  rw [image_squeeze_face] at h1 h2 h3 h4
  rw [Hangs, shade_comp]
  cases top
  · have h5 := h1.trans h2 (by simpa [level] using h3)
    simpa [level] using h5
  · have h5 := h2.trans h1 (by simpa [level] using h4)
    rw [union_comm]
    simpa [level] using h5

theorem Hangs.tensor {g : RibbonDiagramB C X' Y'} (hf : Hangs V A top f) (hg : Hangs V A top g) :
    Hangs V A top (f.tensor g) := by
  have h1 := (hf.image (continuous_tube (continuous_const (y := Block.lHalf)))).union
    (hg.image (continuous_tube (continuous_const (y := Block.rHalf))))
  rw [Hangs, shade_tensor]
  cases top
  · exact (face_tensor X X' _).symm ▸ h1
  · exact (face_tensor Y Y' _).symm ▸ h1

/-! ### Tubes -/

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem reaches_cylinder (B : Boundary C) {t₀ : ℝ} (h₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    Reaches (shade V A B.cylinder)
      {p | ∃ a ∈ B.pts, a.2.2.1 = V ∧ (a.1.1, a.1.2, t₀) = p} := by
  rintro _ (⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, hV, rfl⟩ | ⟨κ, hκ, -⟩)
  · refine ⟨_, ⟨a, ha, hV, rfl⟩, JoinedIn.ofLine (f := fun s => (a.1.1, a.1.2, t + s * (t₀ - t)))
      (by fun_prop) (by simp) (by simp) ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    refine Or.inl ⟨((a.1.1, a.1.2, t + s * (t₀ - t)), (0, 0, 1 * outward a.2.2.2),
      (1 * a.2.1.1, 1 * a.2.1.2, 0), a.2.2.1),
      ⟨a, ha, _, ?_, 1, one_pos, 1, one_pos, 0, rfl⟩, hV, rfl⟩
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht h₀ hs
    simpa using this
  · exact hκ.elim

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem reaches_tubeFigure (B : Boundary C) {P : ℝ → Block} (hP : Continuous P) {t₀ : ℝ}
    (h₀ : t₀ ∈ Icc (0 : ℝ) 1) : Reaches (shade V A (B.tubeFigure P))
      {p | ∃ a ∈ B.pts, a.2.2.1 = V ∧ (((P t₀).app a.1).1, ((P t₀).app a.1).2, t₀) = p} := by
  have h := (reaches_cylinder (V := V) (A := A) B h₀).image (continuous_tube hP)
  rw [Boundary.tubeFigure, shade_map]
  convert h using 1
  ext p
  constructor
  · rintro ⟨a, ha, hV, rfl⟩
    exact ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, hV, rfl⟩, rfl⟩
    exact ⟨a, ha, hV, rfl⟩

theorem hangs_id (X : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    Hangs V A top (RibbonDiagramB.id X : RibbonDiagramB C X X) := by
  have h := reaches_cylinder (V := V) (A := A) (boundary X) (level_mem_Icc top)
  cases top <;> exact h

theorem hangs_crossing (X Y : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    Hangs V A top (RibbonDiagramB.crossing X Y : RibbonDiagramB C _ _) := by
  have h1 := reaches_tubeFigure (V := V) (A := A) (boundary X)
    (Block.contDiff_cross Block.front Block.lHalf Block.rHalf).continuous (level_mem_Icc top)
  have h2 := reaches_tubeFigure (V := V) (A := A) (boundary Y)
    (Block.contDiff_cross Block.back Block.rHalf Block.lHalf).continuous (level_mem_Icc top)
  rw [Hangs, RibbonDiagramB.figure, Boundary.braidFigure, shade_sup]
  refine (h1.union h2).mono ?_
  rintro p (⟨a, ha, hV, rfl⟩ | ⟨a, ha, hV, rfl⟩) <;> cases top <;>
    simp only [level, Bool.false_eq_true, if_false, if_true, Block.cross_zero, Block.cross_one]
  exacts [⟨_, Or.inl ⟨a, ha, rfl⟩, hV, rfl⟩, ⟨_, Or.inr ⟨a, ha, rfl⟩, hV, rfl⟩,
    ⟨_, Or.inr ⟨a, ha, rfl⟩, hV, rfl⟩, ⟨_, Or.inl ⟨a, ha, rfl⟩, hV, rfl⟩]

theorem hangs_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    Hangs V A top (RibbonDiagramB.crossingInv X Y : RibbonDiagramB C _ _) := by
  have h1 := reaches_tubeFigure (V := V) (A := A) (boundary Y)
    (Block.contDiff_cross Block.back Block.lHalf Block.rHalf).continuous (level_mem_Icc top)
  have h2 := reaches_tubeFigure (V := V) (A := A) (boundary X)
    (Block.contDiff_cross Block.front Block.rHalf Block.lHalf).continuous (level_mem_Icc top)
  rw [Hangs, RibbonDiagramB.figure, shade_sup]
  refine (h1.union h2).mono ?_
  rintro p (⟨a, ha, hV, rfl⟩ | ⟨a, ha, hV, rfl⟩) <;> cases top <;>
    simp only [level, Bool.false_eq_true, if_false, if_true, Block.cross_zero, Block.cross_one]
  exacts [⟨_, Or.inl ⟨a, ha, rfl⟩, hV, rfl⟩, ⟨_, Or.inr ⟨a, ha, rfl⟩, hV, rfl⟩,
    ⟨_, Or.inr ⟨a, ha, rfl⟩, hV, rfl⟩, ⟨_, Or.inl ⟨a, ha, rfl⟩, hV, rfl⟩]

theorem hangs_twistInv (X : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    Hangs V A top (RibbonDiagramB.twistInv X : RibbonDiagramB C X X) := by
  have h1 := reaches_tubeFigure (V := V) (A := A) (boundary X)
    (P := fun t => Block.fullTurn (1 - t))
    (Block.contDiff_fullTurn.continuous.comp (continuous_const.sub continuous_id))
    (level_mem_Icc top)
  refine Reaches.mono h1 ?_
  rintro p ⟨a, ha, hV, rfl⟩
  cases top
  · simp only [level, Bool.false_eq_true, if_false, sub_zero, Block.fullTurn_one, Block.app_one]
    exact ⟨a, ha, hV, rfl⟩
  · simp only [level, if_true, sub_self, Block.fullTurn_zero, Block.app_one]
    exact ⟨a, ha, hV, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The entries of two rows that differ by a rebracketing. -/
theorem mem_zip_of_mem {m m' : Block} {a : C × Bool} (s : X ⟶ Y)
    (h : ((m, m'), a) ∈ ((places X).zip (places Y)).zip (ends X)) :
    (m, a) ∈ (places X).zip (ends X) ∧ (m', a) ∈ (places Y).zip (ends Y) := by
  rw [← RibbonDiagramB.ends_eq_of_hom s]
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  simp only [List.length_zip, lt_min_iff] at hi
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  constructor
  · have h1 : i < ((places X).zip (ends X)).length := by
      simp only [List.length_zip, lt_min_iff]
      exact ⟨hi.1.1, hi.2⟩
    simpa only [List.getElem_zip] using List.getElem_mem h1
  · have h1 : i < ((places Y).zip (ends X)).length := by
      simp only [List.length_zip, lt_min_iff]
      exact ⟨hi.1.2, hi.2⟩
    simpa only [List.getElem_zip] using List.getElem_mem h1

theorem shade_slide_subset (s : X ⟶ Y) {m m' : Block} {a : C × Bool}
    (h : ((m, m'), a) ∈ ((places X).zip (places Y)).zip (ends X)) :
    shade V A ((point a).tubeFigure (Block.slide m m')) ⊆
      shade V A (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure :=
  shade_mono (le_iSup₂ (f := fun z (_ : z ∈ ((places X).zip (places Y)).zip (ends X)) =>
    (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) ((m, m'), a) h)

theorem hangs_struct (s : X ⟶ Y) (top : Bool) :
    Hangs V A top (RibbonDiagramB.struct s : RibbonDiagramB C X Y) := by
  intro p hp
  rw [RibbonDiagramB.figure, mem_shade_iSup] at hp
  obtain ⟨⟨⟨m, m'⟩, a⟩, hp⟩ := hp
  obtain ⟨hz, hp⟩ := mem_shade_iSup.1 hp
  obtain ⟨q, ⟨b, rfl, rfl, rfl⟩, hpq⟩ := reaches_tubeFigure (V := V) (A := A) (point a)
    (Block.contDiff_slide m m').continuous (level_mem_Icc top) p hp
  refine ⟨_, ?_, hpq.mono (shade_slide_subset s hz)⟩
  obtain ⟨h1, h2⟩ := mem_zip_of_mem s hz
  cases top
  · simp only [level, Bool.false_eq_true, if_false,
      Block.slide_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    exact mem_face_of_mem_zip h1 0
  · simp only [level, if_true, Block.slide_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
    exact mem_face_of_mem_zip h2 1

/-! ### Arcs and coupons -/

theorem shade_cup (U : C) : shade V A (RibbonDiagramB.cup U).figure =
    {p | U = V ∧ ∃ s ∈ Icc (0 : ℝ) 1, arc true 0 (1 / 2, 1 / 2) s = p} := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.arcsFigure_point]
  ext p
  constructor
  · rintro (⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, hV, rfl⟩ | ⟨κ, hκ, -⟩)
    · exact ⟨hV, s, hs, rfl⟩
    · exact hκ.elim
  · rintro ⟨hV, s, hs, rfl⟩
    exact Or.inl ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hV, rfl⟩

theorem isPathConnected_cup : IsPathConnected (shade V A (RibbonDiagramB.cup V).figure) := by
  have h := ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image
    (contDiff_arc true 0 (1 / 2, 1 / 2)).continuous
  rw [shade_cup]
  simp only [true_and]
  exact h

theorem mem_shade_coupon {f : obj X ⟶ obj Y} {p : ℝ × ℝ × ℝ} :
    p ∈ shade V A (RibbonDiagramB.coupon X Y f).figure ↔
      (∃ z ∈ (places X).zip (ends X), z.2.1 = V ∧
        ∃ s ∈ Icc (0 : ℝ) 1, leg false (z.1.app (1 / 2, 1 / 2)).2 s = p) ∨
      (∃ z ∈ (places Y).zip (ends Y), z.2.1 = V ∧
        ∃ s ∈ Icc (0 : ℝ) 1, leg true (z.1.app (1 / 2, 1 / 2)).2 s = p) ∨
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ∈ A ∧ ∃ q ∈ unitSquare, square q = p := by
  have hleg : ∀ (top : Bool) (m : Block) (a : C × Bool), p ∈ shade V A (legFigure top m a) ↔
      a.1 = V ∧ ∃ s ∈ Icc (0 : ℝ) 1, leg top (m.app (1 / 2, 1 / 2)).2 s = p := by
    intro top m a
    constructor
    · rintro (⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, hV, rfl⟩ | ⟨κ, hκ, -⟩)
      · exact ⟨hV, s, hs, rfl⟩
      · exact hκ.elim
    · rintro ⟨hV, s, hs, rfl⟩
      exact Or.inl ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hV, rfl⟩
  rw [RibbonDiagramB.figure, shade_sup, shade_sup, mem_union, mem_union, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · simp only [mem_shade_iSup, hleg, exists_prop]
  · simp only [mem_shade_iSup, hleg, exists_prop]
  · constructor
    · rintro (⟨z, hz, -⟩ | ⟨κ, hκ, hA, q, rfl⟩)
      · exact hz.elim
      · obtain rfl := mem_singleton_iff.1 hκ
        exact ⟨hA, q.1, q.2, rfl⟩
    · rintro ⟨hA, q, hq, rfl⟩
      exact Or.inr ⟨_, rfl, hA, ⟨q, hq⟩, rfl⟩

/-- A coupon with its legs is connected. -/
theorem isPathConnected_coupon {f : obj X ⟶ obj Y}
    (h : Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ∈ A) :
    IsPathConnected (shade V A (RibbonDiagramB.coupon X Y f).figure) := by
  set S := shade V A (RibbonDiagramB.coupon X Y f).figure
  have hsq : square '' unitSquare ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_shade_coupon.2 (Or.inr (Or.inr ⟨h, q, hq, rfl⟩))
  have hc : IsPathConnected (square '' unitSquare) := by
    refine (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPathConnected
      ⟨(0, 0), by simp⟩).image ?_
    unfold square
    fun_prop
  obtain ⟨x, hx, hc⟩ := hc
  have hleg : ∀ (top : Bool) (Z : FreeMonoidalCategory (C × Bool)) (m : Block), m ∈ places Z →
      (∀ s ∈ Icc (0 : ℝ) 1, leg top (m.app (1 / 2, 1 / 2)).2 s ∈ S) →
      ∀ s ∈ Icc (0 : ℝ) 1, JoinedIn S x (leg top (m.app (1 / 2, 1 / 2)).2 s) := by
    intro top Z m hm hmem s hs
    have hy : (m.app (1 / 2, 1 / 2)).2 ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨-, -, -, h4, -, -, h7, h8⟩ := RibbonDiagramB.isRect_of_mem_places Z m hm
      rw [(RibbonDiagramB.app_lin_of_mem_places Z hm).1]
      constructor <;> simp only <;> linarith
    refine ((hc ⟨((m.app (1 / 2, 1 / 2)).2, level top), ⟨hy, level_mem_Icc top⟩, rfl⟩).mono
      hsq).trans ?_
    rw [← (RibbonDiagramB.isLegAt_leg top (m.app (1 / 2, 1 / 2)).2).1]
    refine JoinedIn.mono ?_ (image_subset_iff.2 hmem)
    exact (((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image
      (RibbonDiagramB.contDiff_leg top _).continuous).joinedIn _ ⟨_, level_mem_Icc _, rfl⟩ _
        ⟨s, hs, rfl⟩
  refine ⟨x, hsq hx, fun p hp => ?_⟩
  rcases mem_shade_coupon.1 hp with ⟨⟨m, a⟩, hz, hV, s, hs, rfl⟩ | ⟨⟨m, a⟩, hz, hV, s, hs, rfl⟩ |
    ⟨-, q, hq, rfl⟩
  · exact hleg false X m (List.of_mem_zip hz).1
      (fun s hs => mem_shade_coupon.2 (Or.inl ⟨(m, a), hz, hV, s, hs, rfl⟩)) s hs
  · exact hleg true Y m (List.of_mem_zip hz).1
      (fun s hs => mem_shade_coupon.2 (Or.inr (Or.inl ⟨(m, a), hz, hV, s, hs, rfl⟩))) s hs
  · exact (hc ⟨q, hq, rfl⟩).mono hsq

/-! ### Connected drawings -/

section

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem notMem_tensor (hX : V ∉ endColours X) (hY : V ∉ endColours Y) :
    V ∉ endColours (X.tensor Y) := by
  rw [endColours_tensor]
  exact fun h => h.elim hX hY

theorem notMem_unit : V ∉ endColours (.unit : FreeMonoidalCategory (C × Bool)) := by
  rw [endColours_unit]
  exact notMem_empty V

theorem notMem_of {a : C × Bool} (h : a.1 ≠ V) : V ∉ endColours (.of a) := by
  rw [endColours_of]
  exact fun h' => h h'.symm

theorem face_eq_empty (h : V ∉ endColours X) (t : ℝ) : face V X t = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨a, ha, hV, rfl⟩
  obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff X).1 ha
  exact h ⟨_, List.getElem_mem j.2, hV⟩

end

theorem isPathConnected_comp {g : RibbonDiagramB C Y Z} (hf : IsPathConnected (shade V A f.figure))
    (hg : Hangs V A false g) : IsPathConnected (shade V A (f.comp g).figure) := by
  have h1 := hf.image (continuous_squeeze false)
  have h2 := hg.image (continuous_squeeze true)
  have h3 := image_mono (f := squeeze false) (face_subset_shade (V := V) (A := A) f true)
  rw [image_squeeze_face] at h2 h3
  rw [shade_comp]
  exact Reaches.isPathConnected h1 h2 (by simpa [level] using h3)

theorem isPathConnected_comp_right {g : RibbonDiagramB C Y Z} (hf : shade V A f.figure = ∅)
    (hg : IsPathConnected (shade V A g.figure)) :
    IsPathConnected (shade V A (f.comp g).figure) := by
  rw [shade_comp, hf, image_empty, empty_union]
  exact hg.image (continuous_squeeze true)

theorem isPathConnected_tensor_left {g : RibbonDiagramB C X' Y'}
    (hf : IsPathConnected (shade V A f.figure)) (hg : shade V A g.figure = ∅) :
    IsPathConnected (shade V A (f.tensor g).figure) := by
  rw [shade_tensor, hg, image_empty, union_empty]
  exact hf.image (continuous_tube continuous_const)

theorem isPathConnected_tensor_right {g : RibbonDiagramB C X' Y'} (hf : shade V A f.figure = ∅)
    (hg : IsPathConnected (shade V A g.figure)) :
    IsPathConnected (shade V A (f.tensor g).figure) := by
  rw [shade_tensor, hf, image_empty, empty_union]
  exact hg.image (continuous_tube continuous_const)

theorem shade_id_eq_empty (h : V ∉ endColours X) :
    shade V A (RibbonDiagramB.id X : RibbonDiagramB C X X).figure = ∅ :=
  (hangs_id X false).shade_eq_empty (face_eq_empty h _)

theorem shade_cup_eq_empty {U : C} (h : U ≠ V) :
    shade V A (RibbonDiagramB.cup U).figure = ∅ := by
  rw [shade_cup]
  exact eq_empty_of_forall_notMem fun p hp => h hp.1

theorem shade_coupon_eq_empty {f : obj X ⟶ obj Y} (hX : V ∉ endColours X) (hY : V ∉ endColours Y)
    (h : Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ∉ A) :
    shade V A (RibbonDiagramB.coupon X Y f).figure = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases mem_shade_coupon.1 hp with ⟨z, hz, hV, -⟩ | ⟨z, hz, hV, -⟩ | ⟨h', -⟩
  · exact hX ⟨z.2, (List.of_mem_zip (a := z.1) (b := z.2) hz).2, hV⟩
  · exact hY ⟨z.2, (List.of_mem_zip (a := z.1) (b := z.2) hz).2, hV⟩
  · exact h h'

theorem isPathConnected_nestedCup :
    IsPathConnected (shade V A (RibbonDiagramB.nestedCup (.of (V, false))).figure) :=
  isPathConnected_comp (isPathConnected_comp isPathConnected_cup (hangs_crossingInv _ _ _))
    ((hangs_id _ _).tensor (hangs_twistInv _ _))

theorem hangs_nestedCup {U : C} (h : U ≠ V) :
    Hangs V A false (RibbonDiagramB.nestedCup (.of (U, false))) :=
  ((hangs_of_eq_empty (shade_cup_eq_empty h)).comp (hangs_crossingInv _ _ _)).comp
    ((hangs_id _ _).tensor (hangs_twistInv _ _))

/-- The points of one colour in an arc. -/
theorem shade_cap (U : C) : shade V A (RibbonDiagramB.cap U).figure =
    {p | U = V ∧ ∃ s ∈ Icc (0 : ℝ) 1, arc false 0 (1 / 2, 1 / 2) s = p} := by
  rw [RibbonDiagramB.figure, RibbonDiagramB.arcsFigure_point]
  ext p
  constructor
  · rintro (⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, hV, rfl⟩ | ⟨κ, hκ, -⟩)
    · exact ⟨hV, s, hs, rfl⟩
    · exact hκ.elim
  · rintro ⟨hV, s, hs, rfl⟩
    exact .inl ⟨_, ⟨s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hV, rfl⟩

/-- Every point of an arc is joined to its ends below. -/
theorem hangs_cap (U : C) : Hangs V A false (RibbonDiagramB.cap U) := by
  by_cases hU : U = V
  · subst hU
    refine hangs_of_isPathConnected ?_ ?_
    · have h := ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image
        (contDiff_arc false 0 (1 / 2, 1 / 2)).continuous
      rw [shade_cap]
      simp only [true_and]
      exact h
    · show (face U ((FreeMonoidalCategory.of (U, false)).tensor (.of (U, true))) _).Nonempty
      rw [face_tensor, face_of]
      refine (Nonempty.image _ ?_).inl
      exact ⟨_, rfl, rfl⟩
  · refine hangs_of_eq_empty ?_
    rw [shade_cap]
    exact eq_empty_of_forall_notMem fun p hp => hU hp.1

/-- Every point of a full twist is joined to its ends on either side. -/
theorem hangs_twist (X : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    Hangs V A top (RibbonDiagramB.twist X : RibbonDiagramB C X X) := by
  refine Reaches.mono (reaches_tubeFigure (V := V) (A := A) (RibbonDiagramB.boundary X)
    Block.contDiff_fullTurn.continuous (level_mem_Icc top)) ?_
  rintro p ⟨a, ha, hV, rfl⟩
  cases top
  · simp only [level, Bool.false_eq_true, if_false, Block.fullTurn_zero, Block.app_one]
    exact ⟨a, ha, hV, rfl⟩
  · simp only [level, if_true, Block.fullTurn_one, Block.app_one]
    exact ⟨a, ha, hV, rfl⟩

end DGGPR

end
