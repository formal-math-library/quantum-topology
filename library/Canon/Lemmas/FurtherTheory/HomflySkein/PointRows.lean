/-
Framed tangles between sign words as framed tangles between rows of points.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.PointTangles
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PointPaths
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Words

/-!
# Rows of points

A sign word is the row of its letters on the centre line of the square.  Every class of framed
tangles between two words is drawn between their rows, by isomorphic diagrams, so the category of
framed tangles between sign words is a full subcategory of the category of all framed point sets.
The points of a framed point set can be moved to a row, so every framed point set is isomorphic to
the row of a word.

## Main definitions

* `FurtherTheory.HomflySkein.row`: the row of points of a word.
* `FurtherTheory.HomflySkein.drawFunctor`: framed tangles between words, drawn between rows.

## Main statements

* `FurtherTheory.HomflySkein.exists_iso_row`: every framed point set is isomorphic to a row.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

/-- The standard row of points with the given signs. -/
def pointRow (u : List Bool) : FreeMonoidalCategory (Strand × Bool) :=
  RibbonDiagramB.listRow (u.map (Prod.mk ⟨⟨⟩⟩))

/-- The row of points of a sign word on the centre line of the square. -/
def row (u : List Bool) : Boundary Strand :=
  RibbonDiagramB.boundary (pointRow u)

theorem isCentred_row (u : List Bool) : (row u).IsCentred :=
  RibbonDiagramB.isCentred_boundary _

theorem ends_pointRow (u : List Bool) :
    RibbonDiagramB.ends (pointRow u) = u.map (Prod.mk ⟨⟨⟩⟩) :=
  RibbonDiagramB.ends_listRow _

theorem signs_row (u : List Bool) : (row u).signs = u := by
  rw [row, RibbonDiagramB.signs_boundary, ends_pointRow, List.map_map]
  exact List.map_id u

/-- Every class of framed tangles is drawn between all standard rows of points. -/
theorem exists_isDrawing_boundary {u w : List Bool} (t : FT.of u ⟶ FT.of w)
    {P Q : FreeMonoidalCategory (Strand × Bool)} (hP : RibbonDiagramB.ends P = u.map (Prod.mk ⟨⟨⟩⟩))
    (hQ : RibbonDiagramB.ends Q = w.map (Prod.mk ⟨⟨⟩⟩)) :
    ∃ T : Diagram (RibbonDiagramB.boundary P) (RibbonDiagramB.boundary Q), IsDrawing t T := by
  obtain ⟨-, T, -, h0, h⟩ := RibbonDiagramB.isRealised (V := (⟨⟨⟩⟩ : Strand)) t P Q hP hQ
  exact ⟨T, h0, h⟩

/-- Every class of framed tangles is drawn between the rows of its words. -/
theorem exists_drawing {u w : List Bool} (t : FT.of u ⟶ FT.of w) :
    ∃ T : Diagram (row u) (row w), IsDrawing t T :=
  exists_isDrawing_boundary t (ends_pointRow u) (ends_pointRow w)

/-- The class of the diagrams that draw a class of framed tangles between the rows of its
words. -/
def draw {u w : List Bool} (t : FT.of u ⟶ FT.of w) : PointTangle (row u) (row w) :=
  PointTangle.mk _ (exists_drawing t).choose_spec.1

theorem IsDrawing.mk_eq {u w : List Bool} {t : FT.of u ⟶ FT.of w} {T : Diagram (row u) (row w)}
    (h : IsDrawing t T) : PointTangle.mk T h.1 = draw t :=
  PointTangle.mk_eq_mk_iff.2
    (h.isomorphic (isCentred_row u) (isCentred_row w) (exists_drawing t).choose_spec)

theorem draw_injective {u w : List Bool} :
    Function.Injective (draw : (FT.of u ⟶ FT.of w) → PointTangle (row u) (row w)) :=
  fun _ _ h => (exists_drawing _).choose_spec.eq_of_isomorphic (isCentred_row u) (isCentred_row w)
    (exists_drawing _).choose_spec (PointTangle.mk_eq_mk_iff.1 h)

theorem draw_surjective {u w : List Bool} :
    Function.Surjective (draw : (FT.of u ⟶ FT.of w) → PointTangle (row u) (row w)) := fun a => by
  obtain ⟨T, h0, rfl⟩ := PointTangle.exists_mk a
  obtain ⟨t, ht⟩ := exists_isDrawing (isCentred_row u) (isCentred_row w) (signs_row u)
    (signs_row w) T h0
  exact ⟨t, ht.mk_eq.symm⟩

theorem draw_comp {u v w : List Bool} (s : FT.of u ⟶ FT.of v) (t : FT.of v ⟶ FT.of w) :
    draw (s ≫ t) = (draw s).comp (draw t) := by
  obtain ⟨S, hS⟩ := (exists_drawing s).choose.exists_isStack (exists_drawing t).choose
  exact (((exists_drawing s).choose_spec.comp (isCentred_row u) (isCentred_row v)
    (isCentred_row w) (exists_drawing t).choose_spec hS).mk_eq.symm).trans
      (PointTangle.mk_comp_mk hS _ _).symm

/-- Vertical strands are drawn by vertical ribbons. -/
theorem draw_id (u : List Bool) :
    draw (𝟙 (FT.of u)) = 𝟙 (show PointTangles from row u) := by
  obtain ⟨e, he⟩ := draw_surjective (𝟙 (show PointTangles from row u))
  have h : e ≫ 𝟙 (FT.of u) = 𝟙 (FT.of u) := draw_injective (by
    rw [draw_comp, he]
    exact Category.id_comp (obj := PointTangles) _)
  rw [← he, ← h, Category.comp_id]

/-- The framed tangles between sign words as framed tangles between rows of points. -/
def drawFunctor : FT ⥤ PointTangles where
  obj u := row u
  map t := draw t
  map_id := draw_id
  map_comp := draw_comp

instance : drawFunctor.Full where
  map_surjective := draw_surjective

instance : drawFunctor.Faithful where
  map_injective h := draw_injective h

/-! ### Moving the points to a row -/

/-- Framed point sets with as many points of each sign are isomorphic. -/
theorem nonempty_iso_of_range {n : ℕ} {p q v w : Fin n → ℝ × ℝ} (hp : Function.Injective p)
    (hq : Function.Injective q) (d : Fin n → Bool) {A B : Boundary Strand}
    (hA : A.pts = range fun i => (p i, v i, ⟨⟨⟩⟩, d i))
    (hB : B.pts = range fun i => (q i, w i, ⟨⟨⟩⟩, d i)) :
    Nonempty ((show PointTangles from A) ≅ (show PointTangles from B)) := by
  obtain ⟨γ, hγ, hγU, hγi, hγ0, hγ1⟩ := exists_injective_paths (U := openSquareOpens)
    ((convex_Ioo 0 1).prod (convex_Ioo 0 1)) hp hq
    (fun i => A.mem_openSquare (p i, v i, ⟨⟨⟩⟩, d i) (hA ▸ mem_range_self i))
    fun i => B.mem_openSquare (q i, w i, ⟨⟨⟩⟩, d i) (hB ▸ mem_range_self i)
  choose ν hν hν0 hνa hνb using fun i => exists_path_ne_zero
    (A.framing_ne_zero _ (hA ▸ mem_range_self i) : v i ≠ 0)
    (B.framing_ne_zero _ (hB ▸ mem_range_self i) : w i ≠ 0)
  have h13 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have h0 : ∀ t : ℝ, t ≤ 1 / 3 → smoothStep (1 / 3) (2 / 3) t = 0 := fun t => smoothStep_of_le h13
  have h1 : ∀ t : ℝ, 1 - 1 / 3 ≤ t → smoothStep (1 / 3) (2 / 3) t = 1 := fun t ht =>
    smoothStep_of_ge h13 (by linarith)
  let W : MovingPoints (Fin n) Strand :=
    { pos := fun i t => γ i (smoothStep (1 / 3) (2 / 3) t)
      frame := fun i t => ν i (smoothStep (1 / 3) (2 / 3) t)
      colour := fun _ => ⟨⟨⟩⟩
      dir := d
      pos_contDiff := fun i => (hγ i).comp (contDiff_smoothStep _ _)
      frame_contDiff := fun i => (hν i).comp (contDiff_smoothStep _ _)
      pos_mem := fun i t => hγU _ i
      frame_ne_zero := fun i t => hν0 i _
      pos_injective := fun i j t h => hγi _ h
      const_near := ⟨1 / 3, by norm_num, fun i t =>
        ⟨fun ht => by rw [h0 t ht, h0 0 (by norm_num)]; exact ⟨rfl, rfl⟩,
          fun ht => by rw [h1 t ht, h1 1 (by norm_num)]; exact ⟨rfl, rfl⟩⟩⟩ }
  obtain rfl : A = W.boundary 0 :=
    Boundary.eq_of_pts_eq (hA.trans (congrArg range (funext fun i => by
      show _ = (γ i (smoothStep (1 / 3) (2 / 3) 0), ν i (smoothStep (1 / 3) (2 / 3) 0), _, _)
      rw [h0 0 (by norm_num), hγ0, hνa])))
  obtain rfl : B = W.boundary 1 :=
    Boundary.eq_of_pts_eq (hB.trans (congrArg range (funext fun i => by
      show _ = (γ i (smoothStep (1 / 3) (2 / 3) 1), ν i (smoothStep (1 / 3) (2 / 3) 1), _, _)
      rw [h1 1 (by norm_num), hγ1 1 (by norm_num), hνb])))
  obtain ⟨E', hE'⟩ : ∃ E' : Diagram (W.boundary 1) (W.boundary 0), E'.figure = W.rev.figure := by
    have e0 : W.rev.boundary 0 = W.boundary 1 := Boundary.eq_of_pts_eq W.boundary_rev_zero
    have e1 : W.rev.boundary 1 = W.boundary 0 := Boundary.eq_of_pts_eq W.boundary_rev_one
    rw [← e0, ← e1]
    exact ⟨W.rev.diagram, W.rev.figure_diagram⟩
  have hE0 : E'.graph.coupons = 0 := by
    rw [Diagram.coupons_eq_zero_iff_figure, hE']
    rfl
  have key : ∀ {X Y : Boundary Strand} {T : Diagram X Y} {T' : Diagram Y X}
      (hT : T.graph.coupons = 0) (hT' : T'.graph.coupons = 0),
      RibbonCat.stackHom ℤ (T.toHom ℤ) (T'.toHom ℤ) = RibbonCat.idHom ℤ X →
      (PointTangle.mk T hT).comp (PointTangle.mk T' hT') = 𝟙 (show PointTangles from X) := by
    intro X Y T T' hT hT' h
    obtain ⟨S, hS⟩ := T.exists_isStack T'
    rw [RibbonCat.stackHom_toHom ℤ hS,
      RibbonCat.idHom_eq ℤ (Boundary.exists_isVertical X).choose_spec] at h
    exact (PointTangle.mk_comp_mk hS hT hT').trans
      (Subtype.ext (Finsupp.single_left_injective one_ne_zero h))
  exact ⟨⟨PointTangle.mk W.diagram rfl, PointTangle.mk E' hE0,
    key _ _ (MovingPoints.stackHom_toHom_rev ℤ W rfl W.figure_diagram hE'),
    key _ _ (MovingPoints.stackHom_toHom_rev ℤ W.rev W.boundary_rev_zero.symm hE'
      (by rw [W.rev_rev]; exact W.figure_diagram))⟩⟩

/-- Every framed point set is isomorphic to a row of points. -/
theorem exists_iso_row (A : PointTangles) :
    ∃ u : List Bool, Nonempty ((show PointTangles from row u) ≅ A) := by
  have hnodup : ∀ B : Boundary Strand, B.pointList.Nodup := fun B =>
    B.pairwise_pointList.imp (S := (· ≠ ·)) fun {a b} h e => Boundary.Before.irrefl b (e ▸ h)
  have hrange : ∀ B : Boundary Strand, B.pts = range fun i : Fin B.pointList.length =>
      ((B.pointList.get i).1, (B.pointList.get i).2.1, ⟨⟨⟩⟩, (B.pointList.get i).2.2.2) :=
    fun B => by
      ext a
      rw [← B.mem_pointList, List.mem_iff_get]
      rfl
  have hinj : ∀ B : Boundary Strand, Function.Injective fun i : Fin B.pointList.length =>
      (B.pointList.get i).1 := fun B i j h =>
    (hnodup B).injective_get (B.position_injective _ (B.mem_pointList.1 (List.get_mem _ _)) _
      (B.mem_pointList.1 (List.get_mem _ _)) h)
  let u : List Bool := (Boundary.pointList A).map fun a => a.2.2.2
  have hu : (row u).pointList.map (fun a => a.2.2.2) = u := by
    refine (Boundary.signs_eq_map (row u) (fun a => (row u).mem_pointList) ?_).symm.trans
      (signs_row u)
    refine (row u).pairwise_pointList.imp_of_mem fun {a b} ha hb h => h.resolve_right fun h' => ?_
    have ha' := isCentred_row u a ((row u).mem_pointList.1 ha)
    have hb' := isCentred_row u b ((row u).mem_pointList.1 hb)
    rw [ha'.1, hb'.1] at h'
    exact lt_irrefl _ h'.2
  have hlen : (row u).pointList.length = (Boundary.pointList A).length := by
    have := congrArg List.length hu
    rwa [List.length_map, List.length_map] at this
  refine ⟨u, nonempty_iso_of_range (n := (Boundary.pointList A).length)
    (p := fun i => ((row u).pointList.get (Fin.cast hlen.symm i)).1)
    (v := fun i => ((row u).pointList.get (Fin.cast hlen.symm i)).2.1)
    ((hinj (row u)).comp (Fin.cast_injective _)) (hinj A)
    (fun i => ((Boundary.pointList A).get i).2.2.2) ?_ (hrange A)⟩
  rw [hrange (row u), ← (finCongr hlen.symm).surjective.range_comp]
  refine congrArg range (funext fun i => ?_)
  have h := List.getElem_of_eq hu (i := i) (by simp [hlen])
  simp only [u, List.getElem_map] at h
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl h))

end FurtherTheory.HomflySkein

end
