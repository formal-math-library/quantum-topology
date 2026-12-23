/-
The value of a ribbon graph without its ribbons of trivial colour.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponSlide
import Canon.Lemmas.FurtherNotions.KirbyPlug.Substitution
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedRibbons
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# The value without ribbons of trivial colour

The value of a coloured ribbon graph in a strict ribbon category does not change when its ribbons of
trivial colour are erased (`FurtherNotions.KirbyValue.erased`).  For the drawing of an expression in
elementary graphs this is seen on the expression: the trivial colour is left out of all rows, and
the other ribbons stay where they are.  Every ribbon graph can be deformed to such a drawing.

## Main definitions

* `FurtherNotions.KirbyValue.letterRow`: the row of a signed colour without the trivial colour.
* `FurtherNotions.KirbyValue.erasing`: the trivial colour is left out of an expression.

## Main results

* `FurtherNotions.KirbyValue.figure_erasing`: the drawing of an expression without the trivial colour.
* `FurtherNotions.KirbyValue.presentedVal_eq_of_erasedFigure_eq`: ribbons and coupons of trivial colour
  can be erased.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open FurtherNotions.KirbyPlug

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

section Figures

/-- Erasing the trivial colour commutes with unions of two figures. -/
theorem erasedFigure_sup (T T' : Figure V) :
    erasedFigure (T ⊔ T') = erasedFigure T ⊔ erasedFigure T' :=
  Prod.ext (sep_union ..) (sep_union ..)

/-- Erasing the trivial colour commutes with unions of figures. -/
theorem erasedFigure_iSup {ι : Sort*} (T : ι → Figure V) :
    erasedFigure (⨆ i, T i) = ⨆ i, erasedFigure (T i) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp [erasedFigure, Prod.fst_iSup]
  · ext w
    simp [erasedFigure, Prod.snd_iSup]

/-- Erasing the trivial colour commutes with maps of the cube. -/
theorem erasedFigure_map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure V) :
    erasedFigure (T.map h) = (erasedFigure T).map h := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, h⟩
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, h⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, h⟩

/-- Erasing the trivial colour from a diagram that is stacked from two others. -/
theorem erasedFigure_of_isStack {A B E : Boundary V} [RightRigidCategory V] {F : Diagram A B}
    {G : Diagram B E} {H : Diagram A E} (h : F.IsStack G H) : erasedFigure H.figure =
      (erasedFigure F.figure).map (squeeze false) ⊔ (erasedFigure G.figure).map (squeeze true) := by
  rw [← erasedFigure_map, ← erasedFigure_map, ← erasedFigure_sup]
  exact congrArg _ (Prod.ext h.1 h.2)

variable {A B : Boundary V} (hB : B.pts = {a ∈ A.pts | a.2.2.1 ≠ 𝟙_ V})
include hB

/-- Without the points of trivial colour the cylinder over a boundary loses its ribbons of trivial
colour. -/
theorem cylinder_of_pts : B.cylinder = erasedFigure A.cylinder := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (sep_empty _).symm
  · rintro ⟨a, ha, h⟩
    obtain ⟨h1, h2⟩ := hB.le ha
    obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := h
    exact ⟨⟨a, h1, t, ht, x, hx, y, hy, w, rfl⟩, h2⟩
  · rintro ⟨⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, h⟩
    exact ⟨a, hB.ge ⟨ha, h⟩, t, ht, x, hx, y, hy, w, rfl⟩

/-- Without the points of trivial colour the figure of the tubes loses its ribbons of trivial
colour. -/
theorem tubeFigure_of_pts (P : ℝ → Block) :
    B.tubeFigure P = erasedFigure (A.tubeFigure P) := by
  rw [Boundary.tubeFigure, Boundary.tubeFigure, erasedFigure_map, cylinder_of_pts hB]

end Figures

omit [MonoidalCategory V] in
/-- The colour of an arc. -/
theorem colour_arcsFigure (top : Bool) (A : V) :
    (∀ z ∈ (Boundary.arcsFigure top 0 (point (A, true))).1, z.2.2.2 = A) ∧
      (Boundary.arcsFigure top 0 (point (A, true))).2 = ∅ := by
  have h : Boundary.arcsFigure top 0 (point (A, true)) =
      arcFigure top 0 (1 / 2, 1 / 2) (1, 0) (-outward true) A := by
    simp [Boundary.arcsFigure, point]
  rw [h]
  refine ⟨?_, rfl⟩
  rintro _ ⟨s, -, x, -, b, -, e, rfl⟩
  rfl

open Classical in
/-- A figure with one colour, without the trivial colour. -/
theorem erasedFigure_eq_ite {T : Figure V} {A : V} (h : ∀ z ∈ T.1, z.2.2.2 = A) (h0 : T.2 = ∅) :
    erasedFigure T = if A ≠ 𝟙_ V then T else ⊥ := by
  split_ifs with hA
  · exact Prod.ext (sep_eq_self_iff_mem_true.2 fun z hz => (h z hz).trans_ne hA)
      (by simp [erasedFigure, h0])
  · exact Prod.ext (sep_eq_empty_iff_mem_false.2 fun z hz => by simpa [h z hz] using hA)
      (by simp [erasedFigure, h0])

open Classical in
/-- A coupon, without the trivial colour. -/
theorem erasedFigure_coupon (κ : unitSquare → ℝ × ℝ × ℝ) (u : Arrow V) :
    erasedFigure ((∅, {(κ, u)}) : Figure V) =
      if u ≠ Arrow.mk (𝟙 (𝟙_ V)) then (∅, {(κ, u)}) else ⊥ := by
  split_ifs with h
  · exact Prod.ext (sep_empty _) (sep_eq_self_iff_mem_true.2 fun w hw => by
      rw [mem_singleton_iff.1 hw]
      exact h)
  · exact Prod.ext (sep_empty _) (sep_eq_empty_iff_mem_false.2 fun w hw => by
      rw [mem_singleton_iff.1 hw]
      exact h)

open Classical in
/-- A union over a list, without the parts of trivial colour. -/
theorem erasedFigure_iSup_mem {α : Type*} (L : List α) (F : α → Figure V) (c : α → V)
    (h : ∀ x, ∀ z ∈ (F x).1, z.2.2.2 = c x) (h0 : ∀ x, (F x).2 = ∅) :
    erasedFigure (⨆ x ∈ L, F x) = ⨆ x ∈ L.filter (c · ≠ 𝟙_ V), F x := by
  simp only [erasedFigure_iSup, fun x => erasedFigure_eq_ite (h x) (h0 x)]
  refine iSup_congr fun x => ?_
  by_cases hx : c x = 𝟙_ V <;> simp [hx]

/-! ### Rows -/

section Rows

open Classical in
/-- The row of a signed colour without the trivial colour. -/
def letterRow (a : V × Bool) : FreeMonoidalCategory (V × Bool) :=
  if a.1 = 𝟙_ V then .unit else .of a

open Classical in
/-- The ends of a row without the trivial colour are the ends of other colours. -/
theorem ends_letterRow : ∀ X : FreeMonoidalCategory (V × Bool),
    ends ((FreeMonoidalCategory.project letterRow).obj X) = (ends X).filter (·.1 ≠ 𝟙_ V)
  | .of a => by
    change ends (letterRow a) = [a].filter _
    by_cases h : a.1 = 𝟙_ V
    · simp [letterRow, h]
      rfl
    · simp [letterRow, h, ends]
  | .unit => rfl
  | .tensor X Y => by
    change ends ((FreeMonoidalCategory.project letterRow).obj X) ++
      ends ((FreeMonoidalCategory.project letterRow).obj Y) = _
    rw [ends_letterRow X, ends_letterRow Y, ends, List.filter_append]

open Classical in
/-- The places of a row without the trivial colour are those of the ends of other colours. -/
theorem places_letterRow : ∀ X : FreeMonoidalCategory (V × Bool),
    places ((FreeMonoidalCategory.project letterRow).obj X) =
      (((places X).zip (ends X)).filter (·.2.1 ≠ 𝟙_ V)).map Prod.fst
  | .of a => by
    change places (letterRow a) = ([(Block.one, a)].filter _).map _
    by_cases h : a.1 = 𝟙_ V
    · simp [letterRow, h]
      rfl
    · simp [letterRow, h, places]
  | .unit => rfl
  | .tensor X Y => by
    change (places ((FreeMonoidalCategory.project letterRow).obj X)).map Block.lHalf.comp ++
      (places ((FreeMonoidalCategory.project letterRow).obj Y)).map Block.rHalf.comp = _
    rw [places_letterRow X, places_letterRow Y, ends, places,
      List.zip_append (by simp [length_places]), List.filter_append, List.map_append,
      List.zip_map_left, List.zip_map_left, List.filter_map, List.filter_map, List.map_map,
      List.map_map, List.map_map, List.map_map]
    rfl

open Classical in
/-- The entries of a row that are left, with their places. -/
theorem zip_letterRow (X : FreeMonoidalCategory (V × Bool)) :
    (places ((FreeMonoidalCategory.project letterRow).obj X)).zip
      (ends ((FreeMonoidalCategory.project letterRow).obj X)) =
        ((places X).zip (ends X)).filter (·.2.1 ≠ 𝟙_ V) := by
  rw [places_letterRow, ends_letterRow]
  have key : ∀ (l : List Block) (e : List (V × Bool)), l.length = e.length →
      (((l.zip e).filter (·.2.1 ≠ 𝟙_ V)).map Prod.fst).zip (e.filter (·.1 ≠ 𝟙_ V)) =
        (l.zip e).filter (·.2.1 ≠ 𝟙_ V) := by
    intro l e h
    induction e generalizing l with
    | nil => simp
    | cons a e ih =>
      obtain ⟨m, l, rfl⟩ := List.exists_cons_of_length_eq_add_one h
      by_cases ha : a.1 = 𝟙_ V <;> simpa [ha] using ih l (by simpa using h)
  exact key _ _ (length_places X)

open Classical in
/-- The entries of two rows with equal entries that are left, with their places. -/
theorem zip_zip_letterRow {X Y : FreeMonoidalCategory (V × Bool)} (h : ends X = ends Y) :
    ((places ((FreeMonoidalCategory.project letterRow).obj X)).zip
      (places ((FreeMonoidalCategory.project letterRow).obj Y))).zip
        (ends ((FreeMonoidalCategory.project letterRow).obj X)) =
          (((places X).zip (places Y)).zip (ends X)).filter (·.2.1 ≠ 𝟙_ V) := by
  rw [places_letterRow, places_letterRow, ends_letterRow, ← h]
  have key : ∀ (l m : List Block) (e : List (V × Bool)), l.length = e.length →
      m.length = e.length →
      ((((l.zip e).filter (·.2.1 ≠ 𝟙_ V)).map Prod.fst).zip
        (((m.zip e).filter (·.2.1 ≠ 𝟙_ V)).map Prod.fst)).zip (e.filter (·.1 ≠ 𝟙_ V)) =
          ((l.zip m).zip e).filter (·.2.1 ≠ 𝟙_ V) := by
    intro l m e hl hm
    induction e generalizing l m with
    | nil => simp
    | cons a e ih =>
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      obtain ⟨y, m, rfl⟩ := List.exists_cons_of_length_eq_add_one hm
      by_cases ha : a.1 = 𝟙_ V <;> simpa [ha] using ih l m (by simpa using hl) (by simpa using hm)
  exact key _ _ _ (length_places X) ((length_places Y).trans (by rw [h]))

/-- The points of a row that are left. -/
theorem pts_boundary_letterRow : ∀ X : FreeMonoidalCategory (V × Bool),
    (boundary ((FreeMonoidalCategory.project letterRow).obj X)).pts =
      {a ∈ (boundary X).pts | a.2.2.1 ≠ 𝟙_ V}
  | .of a => by
    change (boundary (letterRow a)).pts = {b ∈ {_} | _}
    by_cases h : a.1 = 𝟙_ V
    · rw [letterRow, if_pos h]
      refine (sep_eq_empty_iff_mem_false.2 ?_).symm
      rintro _ rfl
      simpa using h
    · rw [letterRow, if_neg h]
      refine (sep_eq_self_iff_mem_true.2 ?_).symm
      rintro _ rfl
      exact h
  | .unit => (sep_empty _).symm
  | .tensor X Y => by
    have key : ∀ (m : Block) (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × V × Bool)),
        Boundary.movePt m '' {a ∈ S | a.2.2.1 ≠ 𝟙_ V} =
          {a ∈ Boundary.movePt m '' S | a.2.2.1 ≠ 𝟙_ V} := by
      intro m S
      ext z
      constructor
      · rintro ⟨a, ⟨ha, h⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, h⟩
      · rintro ⟨⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ⟨ha, h⟩, rfl⟩
    change _ '' (boundary ((FreeMonoidalCategory.project letterRow).obj X)).pts ∪
      _ '' (boundary ((FreeMonoidalCategory.project letterRow).obj Y)).pts = _
    rw [pts_boundary_letterRow X, pts_boundary_letterRow Y, key, key]
    exact (sep_union ..).symm

end Rows

/-! ### Expressions -/

section Expressions

variable [IsStrict V] [RightRigidCategory V]

/-- In a strict category the comparison of the product of the entries of a row with the object of
the row is an equality of objects. -/
theorem exists_rowIso_eq (X : FreeMonoidalCategory (V × Bool)) : ∃ h, rowIso X = eqToIso h := by
  obtain ⟨r, hr⟩ := exists_rowMap_eq_rowIso X
  have key : ∀ {A B A' B' : V} {f : A ⟶ B} {g : A' ⟶ B'}, Arrow.mk f = Arrow.mk g →
      (∃ h, f = eqToHom h) → ∃ h, g = eqToHom h := by
    rintro A B A' B' f g h ⟨rfl, rfl⟩
    obtain ⟨rfl, h₁, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    obtain rfl := h₁
    exact ⟨rfl, by simpa using h₂.symm⟩
  obtain ⟨h, e⟩ := key hr (exists_project_map_eq signedObj r)
  exact ⟨h, Iso.ext e⟩

/-- In a strict category a coupon is drawn with its own colour. -/
theorem arrow_coupon {X Y : FreeMonoidalCategory (V × Bool)} (f : obj X ⟶ obj Y) :
    Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) = Arrow.mk f := by
  obtain ⟨h, e⟩ := exists_rowIso_eq X
  obtain ⟨h', e'⟩ := exists_rowIso_eq Y
  rw [e, e', eqToIso.hom, eqToIso.inv]
  simp

variable [BraidedCategory V] [HasPrimeUnit V] (θ : 𝟭 V ≅ 𝟭 V)

omit [HasPrimeUnit V] in
/-- The value of a rebracketing in a strict category. -/
theorem arrow_eval_struct {X Y : FreeMonoidalCategory (V × Bool)} (s : X ⟶ Y) :
    Arrow.mk (eval θ (.struct s)) = Arrow.mk (𝟙 (obj X)) := by
  have key : ∀ {A B : V} (h : A = B), Arrow.mk (eqToHom h) = Arrow.mk (𝟙 A) := by
    rintro A _ rfl
    rfl
  obtain ⟨h, e⟩ := exists_project_map_eq signedObj s
  exact (congrArg Arrow.mk e).trans (key h)

/-- Without the trivial colour a cup is a diagram with the same value. -/
theorem exists_cup (A : V) : ∃ D : RibbonDiagramB V FreeMonoidalCategory.unit
    ((letterRow (A, true)).tensor (letterRow (A, false))),
      D.figure = erasedFigure (RibbonDiagramB.cup A).figure ∧
        Arrow.mk (eval θ D) = Arrow.mk (η_ A Aᘁ) := by
  obtain ⟨h₁, h₂⟩ := colour_arcsFigure true A
  have hf := erasedFigure_eq_ite h₁ h₂
  by_cases h : A = 𝟙_ V
  · subst h
    rw [letterRow, letterRow, if_pos rfl, if_pos rfl]
    refine ⟨.struct (λ_ (𝟙_ (FreeMonoidalCategory (V × Bool)))).inv, ?_,
      (arrow_eval_struct θ _).trans (HasPrimeUnit.arrow_coevaluation rfl).symm⟩
    refine Eq.trans ?_ (hf.trans (if_neg (not_not.2 rfl))).symm
    simp [RibbonDiagramB.figure, places, ends]
  · rw [letterRow, letterRow, if_neg h, if_neg h]
    exact ⟨.cup A, (hf.trans (if_pos h)).symm, rfl⟩

/-- Without the trivial colour a cap is a diagram with the same value. -/
theorem exists_cap (A : V) : ∃ D : RibbonDiagramB V
    ((letterRow (A, false)).tensor (letterRow (A, true))) FreeMonoidalCategory.unit,
      D.figure = erasedFigure (RibbonDiagramB.cap A).figure ∧
        Arrow.mk (eval θ D) = Arrow.mk (ε_ A Aᘁ) := by
  obtain ⟨h₁, h₂⟩ := colour_arcsFigure false A
  have hf := erasedFigure_eq_ite h₁ h₂
  by_cases h : A = 𝟙_ V
  · subst h
    rw [letterRow, letterRow, if_pos rfl, if_pos rfl]
    refine ⟨.struct (λ_ (𝟙_ (FreeMonoidalCategory (V × Bool)))).hom, ?_, ?_⟩
    · refine Eq.trans ?_ (hf.trans (if_neg (not_not.2 rfl))).symm
      simp [RibbonDiagramB.figure, places, ends]
    · refine (arrow_eval_struct θ _).trans (Eq.trans ?_ (HasPrimeUnit.arrow_evaluation rfl).symm)
      exact congrArg (fun A : V => Arrow.mk (𝟙 A)) (IsStrict.exists_leftUnitor_eq (𝟙_ V)).1
  · rw [letterRow, letterRow, if_neg h, if_neg h]
    exact ⟨.cap A, (hf.trans (if_pos h)).symm, rfl⟩

omit [BraidedCategory V] [IsStrict V] in
/-- A signed colour and its row without the trivial colour have the same object. -/
theorem obj_letterRow (a : V × Bool) : obj (letterRow a) = signedObj a := by
  by_cases h : a.1 = 𝟙_ V
  · rw [letterRow, if_pos h]
    obtain ⟨A, _ | _⟩ := a
    · exact (HasPrimeUnit.dual_eq_unit_iff.2 h).symm
    · exact h.symm
  · rw [letterRow, if_neg h]
    rfl

omit [BraidedCategory V] [IsStrict V] in
/-- If the object of a row is trivial, then all its colours are. -/
theorem eq_unit_of_obj_eq : ∀ X : FreeMonoidalCategory (V × Bool), obj X = 𝟙_ V →
    ∀ a ∈ ends X, a.1 = 𝟙_ V
  | .of (A, true), h => by simpa [ends] using h
  | .of (A, false), h => by simpa [ends] using HasPrimeUnit.dual_eq_unit_iff.1 h
  | .unit, _ => by simp [ends]
  | .tensor X Y, h => by
    obtain ⟨h₁, h₂⟩ := HasPrimeUnit.eq_unit_of_tensor_eq (V := V) h
    intro a ha
    obtain ha | ha := List.mem_append.1 ha
    · exact eq_unit_of_obj_eq X h₁ a ha
    · exact eq_unit_of_obj_eq Y h₂ a ha

omit [BraidedCategory V] [IsStrict V] [HasPrimeUnit V] [RightRigidCategory V] in
open Classical in
/-- The legs of a coupon that are left. -/
theorem erasedFigure_legs (top : Bool) (X : FreeMonoidalCategory (V × Bool)) :
    erasedFigure (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2) =
      ⨆ z ∈ (places ((FreeMonoidalCategory.project letterRow).obj X)).zip
        (ends ((FreeMonoidalCategory.project letterRow).obj X)), legFigure top z.1 z.2 := by
  have h : ∀ z : Block × V × Bool, ∀ w ∈ (legFigure top z.1 z.2).1, w.2.2.2 = z.2.1 := by
    rintro z _ ⟨s, -, x, -, b, -, c, rfl⟩
    rfl
  rw [zip_letterRow]
  exact erasedFigure_iSup_mem _ _ (fun z : Block × V × Bool => z.2.1) h fun _ => rfl

/-- Without the trivial colour a coupon is a diagram with the same value. -/
theorem exists_coupon {X Y : FreeMonoidalCategory (V × Bool)} (f : obj X ⟶ obj Y) :
    ∃ D : RibbonDiagramB V ((FreeMonoidalCategory.project letterRow).obj X)
      ((FreeMonoidalCategory.project letterRow).obj Y),
      D.figure = erasedFigure (RibbonDiagramB.coupon X Y f).figure ∧
        Arrow.mk (eval θ D) = Arrow.mk f := by
  classical
  have hob := obj_project_eq (obj_letterRow (V := V))
  have h₁ : erasedFigure (RibbonDiagramB.coupon X Y f).figure = _ ⊔ _ ⊔ _ :=
    (erasedFigure_sup _ _).trans (congrArg (· ⊔ _) ((erasedFigure_sup _ _).trans
      (congrArg₂ (· ⊔ ·) (erasedFigure_legs false X) (erasedFigure_legs true Y))))
  rw [h₁, arrow_coupon, erasedFigure_coupon]
  by_cases h : Arrow.mk f = Arrow.mk (𝟙 (𝟙_ V))
  · obtain ⟨hX, hY, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
    have hn : ∀ Z : FreeMonoidalCategory (V × Bool), obj Z = 𝟙_ V →
        ends ((FreeMonoidalCategory.project letterRow).obj Z) = [] := fun Z hZ => by
      rw [ends_letterRow, List.filter_eq_nil_iff]
      simpa using eq_unit_of_obj_eq Z hZ
    refine ⟨.struct (toUnit _ (hn X hX) ≫ inv (toUnit _ (hn Y hY))), ?_, ?_⟩
    · simp [RibbonDiagramB.figure, hn X hX, hn Y hY, h]
    · rw [arrow_eval_struct, h, hob, hX]
  · refine ⟨.coupon _ _ (eqToHom (hob X) ≫ f ≫ eqToHom (hob Y).symm), ?_, ?_⟩
    · rw [RibbonDiagramB.figure, arrow_coupon, if_pos h]
      simp
    · simp [RibbonDiagramB.eval]

/-- The signed colours without the trivial colour. -/
def erasing : Substitution θ where
  row := letterRow
  cup A := (exists_cup θ A).choose
  cap A := (exists_cap θ A).choose
  coupon f := (exists_coupon θ f).choose
  obj_row := obj_letterRow
  arrow_eval_cup A := (exists_cup θ A).choose_spec.2
  arrow_eval_cap A := (exists_cap θ A).choose_spec.2
  arrow_eval_coupon f := (exists_coupon θ f).choose_spec.2

/-- The drawing of an expression without the trivial colour. -/
theorem figure_erasing {X Y : FreeMonoidalCategory (V × Bool)} (D : RibbonDiagramB V X Y) :
    ((erasing θ).diagram D).figure = erasedFigure D.figure := by
  have hpts := pts_boundary_letterRow (V := V)
  induction D with
  | id X => exact cylinder_of_pts (hpts X)
  | comp f g hf hg =>
    simp only [Substitution.diagram, RibbonDiagramB.figure, erasedFigure_sup, erasedFigure_map, hf,
      hg]
  | tensor f g hf hg =>
    change (RibbonDiagramB.figure ((erasing θ).diagram f)).map _ ⊔
      (RibbonDiagramB.figure ((erasing θ).diagram g)).map _ = erasedFigure (_ ⊔ _)
    rw [hf, hg, erasedFigure_sup, erasedFigure_map, erasedFigure_map]
  | @struct X Y s =>
    classical
    refine Eq.trans ?_ (erasedFigure_iSup_mem (((places X).zip (places Y)).zip (ends X))
      (fun z => (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)) (·.2.1) ?_ ?_).symm
    · rw [← zip_zip_letterRow (ends_eq_of_hom s)]
      rfl
    · rintro x _ ⟨_, ⟨_, rfl, t, -, a, -, b, -, w, rfl⟩, rfl⟩
      rfl
    · exact fun x => image_empty _
  | crossing X Y =>
    exact (congrArg₂ (· ⊔ ·) (tubeFigure_of_pts (hpts X) _) (tubeFigure_of_pts (hpts Y) _)).trans
      (erasedFigure_sup _ _).symm
  | crossingInv X Y =>
    exact (congrArg₂ (· ⊔ ·) (tubeFigure_of_pts (hpts Y) _) (tubeFigure_of_pts (hpts X) _)).trans
      (erasedFigure_sup _ _).symm
  | twist X => exact tubeFigure_of_pts (hpts X) _
  | twistInv X => exact tubeFigure_of_pts (hpts X) _
  | cup A => exact (exists_cup θ A).choose_spec.1
  | cap A => exact (exists_cap θ A).choose_spec.1
  | coupon X Y f => exact (exists_coupon θ f).choose_spec.1

end Expressions

/-! ### Values -/

section Values

variable [IsStrict V] [RightRigidCategory V] [BraidedCategory V] [Preadditive V]
  [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)
  {X Y : FreeMonoidalCategory (V × Bool)}

/-- In a strict category the drawings of an expression have its value. -/
theorem arrow_presentedVal_of_figure {D : RibbonDiagramB V X Y}
    {T : Diagram (boundary X) (boundary Y)} (h : T.figure = D.figure) :
    Arrow.mk (T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y)) =
      Arrow.mk (eval θ D) := by
  have e : T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) = _ :=
    hasValue_presentedVal hθ D T h
  obtain ⟨h₁, e₁⟩ := exists_rowIso_eq X
  obtain ⟨h₂, e₂⟩ := exists_rowIso_eq Y
  rw [e, rowEval, rowEval, e₁, e₂]
  simp

variable [HasPrimeUnit V]

/-- The value of a diagram between rows without the trivial colour. -/
theorem presentedVal_eq_of_row {T T' : Diagram (boundary X) (boundary Y)}
    (h : erasedFigure T.figure = erasedFigure T'.figure) :
    T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) =
      T'.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) := by
  have hpts := pts_boundary_letterRow (V := V)
  have key : ∀ T : Diagram (boundary X) (boundary Y),
      Arrow.mk (T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y)) =
        Arrow.mk ((erased (hpts X) (hpts Y) T).presentedVal hθ (isCentred_boundary _)
          (isCentred_boundary _)) := fun T => by
    obtain ⟨D, E, hE, hdef⟩ := T.exists_isDeformableTo_drawn
    have h₁ := (figure_erased (hpts X) (hpts Y) E).trans
      ((congrArg _ hE).trans (figure_erasing θ D).symm)
    rw [hdef.presentedVal_eq, (isDeformableTo_erased (hpts X) (hpts Y) hdef).presentedVal_eq,
      arrow_presentedVal_of_figure hθ hE]
    exact ((erasing θ).arrow_eval_diagram D).symm.trans (arrow_presentedVal_of_figure hθ h₁).symm
  refine Arrow.mk_injective _ _ ((key T).trans (Eq.trans ?_ (key T').symm))
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _
    ((figure_erased _ _ T).trans (h.trans (figure_erased _ _ T').symm))]

omit [HasPrimeUnit V] [IsStrict V] in
/-- Two centred boundaries with the same word are joined by ribbons whose value is an
isomorphism. -/
theorem exists_isIso_presentedVal {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (h : A.colWord = B.colWord) : ∃ E : Diagram A B, IsIso (E.presentedVal hθ hA hB) := by
  obtain ⟨E, -, -, hE⟩ := DefectTQFT.FrobeniusNetwork.exists_slide hθ hA hB h
  refine ⟨E, ?_⟩
  rw [DefectTQFT.FrobeniusNetwork.planarValue, Iso.inv_comp_eq, ← Iso.eq_comp_inv] at hE
  rw [hE]
  infer_instance

/-- **Ribbons and coupons of trivial colour can be erased**: ribbon graphs that differ by ribbons
whose colour is the unit and by coupons whose colour is the identity of the unit have the same
value. -/
theorem presentedVal_eq_of_erasedFigure_eq {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    {D D' : Diagram A B} (h : erasedFigure D.figure = erasedFigure D'.figure) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  have hw : ∀ B : Boundary V, (boundary (listRow B.colWord)).colWord = B.colWord := fun B => by
    rw [colWord_boundary, ends_listRow]
  have hc := isCentred_boundary (C := V)
  obtain ⟨E, hE⟩ := exists_isIso_presentedVal hθ (hc _) hA (hw A)
  obtain ⟨F, hF⟩ := exists_isIso_presentedVal hθ hB (hc _) (hw B).symm
  obtain ⟨S, hS⟩ := E.exists_isStack D
  obtain ⟨S', hS'⟩ := E.exists_isStack D'
  obtain ⟨T, hT⟩ := S.exists_isStack F
  obtain ⟨T', hT'⟩ := S'.exists_isStack F
  have key := presentedVal_eq_of_row hθ (T := T) (T' := T') (by
    rw [erasedFigure_of_isStack hT, erasedFigure_of_isStack hT', erasedFigure_of_isStack hS,
      erasedFigure_of_isStack hS', h])
  rw [hT.presentedVal_eq hθ (hc _) hB (hc _), hT'.presentedVal_eq hθ (hc _) hB (hc _),
    cancel_mono, hS.presentedVal_eq hθ (hc _) hA hB, hS'.presentedVal_eq hθ (hc _) hA hB,
    cancel_epi] at key
  exact key

end Values

end FurtherNotions.KirbyValue

end
