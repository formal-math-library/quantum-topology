/-
The value of a coloured ribbon diagram between centred boundaries is natural in the category of
colours.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.ValueMap
import Canon.Lemmas.RibbonGraph.MovingIso

/-!
# Carried colours between centred boundaries

Two centred boundaries with the same word of colours are joined by ribbons in the plane of the
picture.  The value of these ribbons is an identity, also when their colours are carried along a
functor.  So the value of a diagram between any centred boundaries is natural in the category of
colours, because it is so between two rows.

## Main results

* `FurtherNotions.KirbyPlug.exists_isUpright`: the ribbons between two centred boundaries.
* `FurtherNotions.KirbyPlug.presentedVal_heq`: the values of a diagram and of the carried diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace FurtherNotions.KirbyPlug

section Upright

/-- The ribbons of a figure lie in the plane of the picture, are nowhere horizontal and are framed
towards the viewer, and there are no coupons. -/
def IsUpright {C : Type*} [Category C] (T : Figure C) : Prop :=
  (∀ z ∈ T.1, z.1.1 = 1 / 2 ∧ z.2.1.2.2 ≠ 0 ∧ 0 < z.2.2.1.1) ∧ T.2 = ∅

/-- Colours that are carried along a functor leave ribbons upright. -/
theorem IsUpright.mapSpaceFigure {C V : Type*} [Category C] [Category V] {F : C ⥤ V} {T : Figure C}
    (h : IsUpright T) : IsUpright (mapSpaceFigure F T) := by
  refine ⟨?_, (congrArg _ h.2).trans (image_empty _)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h.1 z hz

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Centred boundaries with the same word of colours** are joined by ribbons in the plane of the
picture. -/
theorem exists_isUpright (hA : A.IsCentred) (hB : B.IsCentred) (h : A.colWord = B.colWord) :
    ∃ K : Diagram A B, IsUpright K.figure := by
  have hl : A.pointList.length = B.pointList.length := by
    simpa [Boundary.colWord] using congrArg List.length h
  let a : Fin A.pointList.length → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool := A.pointList.get
  let b : Fin A.pointList.length → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
    fun i => B.pointList.get (i.cast hl)
  have hc : ∀ i, (b i).2.2 = (a i).2.2 := fun i => by
    have := List.getElem_of_eq h (i := i) (by simp [Boundary.colWord])
    simpa [Boundary.colWord, a, b] using this.symm
  have ha : ∀ i, a i ∈ A.pts := A.get_pointList_mem
  have hb : ∀ i, b i ∈ B.pts := fun i => B.get_pointList_mem _
  have hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (a i).1 + t • (b i).1 = (1 - t) • (a j).1 + t • (b j).1 → i = j := by
    intro i j t ht e
    have e2 : (1 - t) * (a i).1.2 + t * (b i).1.2 = (1 - t) * (a j).1.2 + t * (b j).1.2 :=
      congrArg Prod.snd e
    have key : ∀ i j : Fin A.pointList.length, i < j →
        (1 - t) * (a i).1.2 + t * (b i).1.2 < (1 - t) * (a j).1.2 + t * (b j).1.2 := by
      intro i j hij
      have h1 : (a i).1.2 < (a j).1.2 := hA.get_pointList_lt hij
      have h2 : (b i).1.2 < (b j).1.2 := hB.get_pointList_lt hij
      rcases ht.1.eq_or_lt with rfl | h0
      · simpa using h1
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (by linarith [ht.2]))
          (mul_lt_mul_of_pos_left h2 h0)
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd e2 (key i j hij).ne
    · exact hij
    · exact absurd e2 (key j i hij).ne'
  have hv : ∀ _ : Fin A.pointList.length, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • ((1 : ℝ), (0 : ℝ)) ≠ 0 := by
    intro _ t _ e
    have := congrArg Prod.fst e
    simp at this
  let W : MovingPoints (Fin A.pointList.length) C :=
    MovingPoints.ofSegments (fun i => (a i).1) (fun i => (b i).1) (fun _ => (1, 0))
      (fun _ => (1, 0)) (fun _ => (1, 0)) (fun i => (a i).2.2.1) (fun i => (a i).2.2.2)
      (fun i => A.mem_openSquare _ (ha i)) (fun i => B.mem_openSquare _ (hb i)) hinj hv hv
  have h0 : A.pts = (W.boundary 0).pts := by
    rw [MovingPoints.boundary_ofSegments_zero]
    ext x
    rw [← A.mem_pointList, List.mem_iff_get]
    refine exists_congr fun i => Eq.congr_left ?_
    exact Prod.ext rfl (Prod.ext (hA _ (ha i)).2 rfl)
  have h1 : B.pts = (W.boundary 1).pts := by
    rw [MovingPoints.boundary_ofSegments_one]
    ext x
    rw [← B.mem_pointList, List.mem_iff_get, (finCongr hl).surjective.exists]
    refine exists_congr fun i => Eq.congr_left ?_
    exact Prod.ext rfl (Prod.ext (hB _ (hb i)).2 (hc i))
  obtain ⟨K, hK⟩ := W.exists_diagram A B h0 h1
  refine ⟨K, ?_⟩
  rw [hK]
  refine ⟨?_, rfl⟩
  rintro _ ⟨i, s, hs, x, hx, y, hy, c, rfl⟩
  have e : ∀ s, (W.pos i s).1 = 1 / 2 := fun s => by
    have h1 := (hA _ (ha i)).1
    have h2 := (hB _ (hb i)).1
    change (1 - _) * (a i).1.1 + _ * (b i).1.1 = _
    rw [h1, h2]
    ring
  have e' : (deriv (W.pos i) s).1 = 0 := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((W.pos_contDiff i).differentiable (by simp) s).hasDerivAt
    exact h1.unique ((hasDerivAt_const s (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall e))
  have f : W.frame i s = (1, 0) := by
    refine Prod.ext ?_ ?_
    · change (1 - _) * (1 : ℝ) + (_ - _) * 1 + _ * 1 = 1
      ring
    · change (1 - _) * (0 : ℝ) + (_ - _) * 0 + _ * 0 = 0
      ring
  refine ⟨e s, ?_, ?_⟩
  · change x * outward (W.dir i) * 1 ≠ 0
    rw [mul_one]
    exact mul_ne_zero hx.ne' (by rw [outward]; split_ifs <;> norm_num)
  · change 0 < y * (W.frame i s).1 + c * (deriv (W.pos i) s).1
    rw [f, e']
    simpa using hy

/-- The value of such ribbons is an identity. -/
theorem IsUpright.presentedVal_eq [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {K : Diagram A B} (hK : IsUpright K.figure)
    (hA : A.IsCentred) (hB : B.IsCentred) (h : A.colWord = B.colWord) :
    K.presentedVal hθ hA hB = eqToHom (congrArg tensorList (by
      rw [A.map_ptObj_pointList, B.map_ptObj_pointList, h])) :=
  (isCentredEvaluation_presentedVal hθ).upright hA hB K _ (by
    rw [A.map_ptObj_pointList, B.map_ptObj_pointList, h]) hK.2 hK.1

end Upright

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : Type u'}
  [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {F : C ⥤ V} {A B D : Boundary C}
  {A' B' D' : Boundary V}

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The carried points, from the left to the right. -/
theorem pointList_of_pts (h : A'.pts = mapPt F '' A.pts) :
    A'.pointList = A.pointList.map (mapPt F) := by
  refine (A'.eq_pointList (List.pairwise_map.2 A.pairwise_pointList) fun a => ?_).symm
  rw [List.mem_map, h]
  simp only [A.mem_pointList]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V] in
/-- The word of colours of carried points. -/
theorem colWord_of_pts (h : A'.pts = mapPt F '' A.pts) :
    A'.colWord = A.colWord.map (mapSigned F) := by
  rw [Boundary.colWord, pointList_of_pts h, Boundary.colWord, List.map_map, List.map_map]
  rfl

/-- The object of carried points. -/
theorem evalObj_of_pts (hF : IsStrictOnObjects F) (h : A'.pts = mapPt F '' A.pts) :
    A'.evalObj = F.obj A.evalObj := by
  rw [Boundary.evalObj, Boundary.evalObj, pointList_of_pts h, hF.obj_tensorList, List.map_map,
    List.map_map]
  refine congrArg tensorList (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, Boundary.ptObj, apply_ite F.obj, hF.obj_dual]
  rfl

/-- A stack of diagrams is carried to a stack. -/
theorem isStack_of_mapSpaceFigure {T : Diagram A B} {S : Diagram B D} {H : Diagram A D}
    (h : T.IsStack S H) {T' : Diagram A' B'} {S' : Diagram B' D'} {H' : Diagram A' D'}
    (hT : T'.figure = mapSpaceFigure F T.figure) (hS : S'.figure = mapSpaceFigure F S.figure)
    (hH : H'.figure = mapSpaceFigure F H.figure) : T'.IsStack S' H' := by
  have e : H.figure = T.figure.map (squeeze false) ⊔ S.figure.map (squeeze true) := Prod.ext h.1 h.2
  have e' : H'.figure = T'.figure.map (squeeze false) ⊔ S'.figure.map (squeeze true) := by
    rw [hH, e, mapSpaceFigure_sup, mapSpaceFigure_map, mapSpaceFigure_map, hT, hS]
  exact ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩

section

variable [BraidedCategory C] [BraidedCategory V] [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}

/-- The comparison of a row with its object is carried to that of the carried row. -/
theorem map_rowEval (hF : IsRecolouring F θ θV) (X : FreeMonoidalCategory (C × Bool)) :
    F.map (rowEval X).hom ≍ (rowEval ((mapRow F).obj X)).hom := by
  rw [rowEval, rowEval, Iso.trans_hom, Iso.trans_hom, F.map_comp, eqToIso.hom, eqToIso.hom,
    eqToHom_map]
  exact (eqToHom_comp_heq _ _).trans ((hF.map_rowIso X).trans (eqToHom_comp_heq _ _).symm)

end

end Carried

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {V : Type u'} [Category.{v'} V] [Preadditive V]
  [MonoidalCategory V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) (hθV : TensorCat.IsRibbon θV)
  {F : C ⥤ V} [F.Braided] (hF : IsRecolouring F θ θV)

include hF

/-- The value of a diagram between two rows is natural in the category of colours, up to renaming
objects. -/
theorem presentedVal_heq_of_row {X Y : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (boundary X) (boundary Y))
    (T' : Diagram (boundary ((mapRow F).obj X)) (boundary ((mapRow F).obj Y)))
    (h : T'.figure = mapSpaceFigure F T.figure) :
    T'.presentedVal hθV (isCentred_boundary _) (isCentred_boundary _) ≍
      F.map (T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y)) := by
  have e : ∀ X, (boundary ((mapRow F).obj X)).evalObj = F.obj (boundary X).evalObj := fun X => by
    rw [Boundary.evalObj, Boundary.evalObj, map_ptObj_pointList_boundary,
      map_ptObj_pointList_boundary, hF.obj_rowProduct]
  have h1 : T.presentedVal hθ (isCentred_boundary X) (isCentred_boundary Y) =
      (rowEval X).hom ≫ rowValue hθ T ≫ (rowEval Y).inv := by simp [rowValue]
  have h2 : T'.presentedVal hθV (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫ rowValue hθV T' ≫ (rowEval _).inv := by simp [rowValue]
  rw [h1, h2, rowValue_eq hθ hθV hF T T' h, F.map_comp, F.map_comp]
  refine heq_comp (e X) (hF.obj_mapRow X).symm (e Y) (map_rowEval hF X).symm
    (heq_comp (hF.obj_mapRow X).symm (hF.obj_mapRow Y).symm (e Y)
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)) ?_)
  exact inv_heq _ (F.mapIso (rowEval Y)) (e Y) (hF.obj_mapRow Y).symm (map_rowEval hF Y).symm

/-- **The value is natural in the category of colours**, between any centred boundaries. -/
theorem presentedVal_heq {A B : Boundary C} {A' B' : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) (eA : A'.pts = mapPt F '' A.pts)
    (eB : B'.pts = mapPt F '' B.pts) (T : Diagram A B) (T' : Diagram A' B')
    (h : T'.figure = mapSpaceFigure F T.figure) :
    T'.presentedVal hθV hA' hB' ≍ F.map (T.presentedVal hθ hA hB) := by
  have hs := hF.toIsStrictOnObjects
  have hX : (boundary (listRow A.colWord)).colWord = A.colWord :=
    (colWord_boundary _).trans (ends_listRow _)
  have hY : (boundary (listRow B.colWord)).colWord = B.colWord :=
    (colWord_boundary _).trans (ends_listRow _)
  have eX := pts_boundary_mapRow F (listRow A.colWord)
  have eY := pts_boundary_mapRow F (listRow B.colWord)
  obtain ⟨K, hK⟩ := exists_isUpright (isCentred_boundary _) hA hX
  obtain ⟨L, hL⟩ := exists_isUpright hB (isCentred_boundary _) hY.symm
  obtain ⟨S, hS⟩ := K.exists_isStack T
  obtain ⟨H, hH⟩ := S.exists_isStack L
  have hK' := figure_mapColours hs eX eA K
  have hL' := figure_mapColours hs eB eY L
  have hS' := isStack_of_mapSpaceFigure hS hK' h (figure_mapColours hs eX eB S)
  have hH' := isStack_of_mapSpaceFigure hH (figure_mapColours hs eX eB S) hL'
    (figure_mapColours hs eX eY H)
  have key := presentedVal_heq_of_row hθ hθV hF H (mapColours hs eX eY H)
    (figure_mapColours hs eX eY H)
  rw [hH.presentedVal_eq hθ (isCentred_boundary _) hB (isCentred_boundary _),
    hS.presentedVal_eq hθ (isCentred_boundary _) hA hB,
    hK.presentedVal_eq hθ (isCentred_boundary _) hA hX,
    hL.presentedVal_eq hθ hB (isCentred_boundary _) hY.symm,
    hH'.presentedVal_eq hθV (isCentred_boundary _) hB' (isCentred_boundary _),
    hS'.presentedVal_eq hθV (isCentred_boundary _) hA' hB',
    (hK'.symm ▸ hK.mapSpaceFigure : IsUpright _).presentedVal_eq hθV (isCentred_boundary _) hA'
      (by rw [colWord_of_pts eX, colWord_of_pts eA, hX]),
    (hL'.symm ▸ hL.mapSpaceFigure : IsUpright _).presentedVal_eq hθV hB' (isCentred_boundary _)
      (by rw [colWord_of_pts eY, colWord_of_pts eB, hY]),
    F.map_comp, F.map_comp, eqToHom_map, eqToHom_map] at key
  exact ((comp_eqToHom_heq _ _).trans (eqToHom_comp_heq _ _)).symm.trans
    (key.trans ((comp_eqToHom_heq _ _).trans (eqToHom_comp_heq _ _)))

end FurtherNotions.KirbyPlug

end
