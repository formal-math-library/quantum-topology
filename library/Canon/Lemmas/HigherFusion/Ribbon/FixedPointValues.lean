import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction

/-!
# The values of a homotopy fixed point of the rotations

The vertices of the ∞-groupoid of rigid braided monoidal (∞,1)-categories are graphical calculi, and
an edge is a locally constant family of calculi over an interval.  So calculi in one component have
weakly equivalent values, and a diagram on rotated pictures that presents a homotopy fixed point has
the values of its underlying calculus.

## Main results

* `Supplements.exists_isWeakEquivalence_calculusValue`: calculi in one component have weakly
  equivalent values.
* `Supplements.exists_isWeakEquivalence_of_presents`: two diagrams that present one homotopy fixed
  point have weakly equivalent values.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The two ends of a span of weak equivalences whose second end is a Kan complex are weakly
equivalent. -/
theorem exists_isWeakEquivalence_of_span {E X Y : SSet.{0}} [SSet.KanComplex Y] {f : E ⟶ X}
    {g : E ⟶ Y} (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) :
    ∃ h : X ⟶ Y, IsWeakEquivalence h := by
  obtain ⟨c, hc⟩ := (hf Y).2 (HomotopyClass.mk g)
  obtain ⟨h, rfl⟩ := HomotopyClass.mk_surjective c
  exact ⟨h, hf.of_comp_left (hg.of_homotopyClass_eq hc.symm)⟩

/-- The cell `J` at its first parameter, standing still over the simplex of dimension `l`. -/
abbrev stillCell (J : BoxCell) (l : ℕ) : BoxCell :=
  J.cell.restrictParam (OrderHom.const (Fin (l + 1)) 0)

/-- The inclusion of the cell at its first parameter. -/
def stillInclusion (J : BoxCell) : stillCell J 0 ⟶ J :=
  ⟨(OrderHom.const _ 0, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- The inclusion of a still cell as the end `i` of the one over an interval. -/
def stillEnd (J : BoxCell) (i : Fin 2) : stillCell J 0 ⟶ stillCell J 1 :=
  ⟨(OrderHom.const _ i, fun _ => OrderHom.id), fun k j s => by
    have h : ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin (J.cell.dim + 1)))
        (ExtSimplex.map (OrderHom.const (Fin 1) i) s) =
        ExtSimplex.map (OrderHom.const (Fin 1) (0 : Fin (J.cell.dim + 1))) s :=
      (ExtSimplex.map_fun_const _ _).trans (ExtSimplex.map_fun_const _ _).symm
    exact ⟨(congrArg ((J.cell.I k).a j) h).le, (congrArg ((J.cell.I k).b j) h).ge⟩⟩

/-- The value of a family of calculi on the cell `J`, with the frame `1`, over parameters `σ`. -/
abbrev familyValue {p : SimplexCategory} (F : (solidFramings p).Elements ⥤ SSet.{0}) (J : BoxCell)
    (σ : Fin (J.cell.dim + 1) →o Fin (p.len + 1)) : SSet.{0} :=
  F.obj ((solidFramings p).elementsMk (op (BoxCell.toPicture.obj J)) (ContinuousMap.const _ 1, σ))

/-- The arrow of solidly framed boxes over an operator of cells, with the frames `1`. -/
def operatorArrow {p : SimplexCategory} {J K : BoxCell} (e : J ⟶ K)
    (σ : Fin (K.cell.dim + 1) →o Fin (p.len + 1)) :
    (solidFramings p).elementsMk (op (BoxCell.toPicture.obj K)) (ContinuousMap.const _ 1, σ) ⟶
      (solidFramings p).elementsMk (op (BoxCell.toPicture.obj J))
        (ContinuousMap.const _ 1, σ.comp e.1.1) :=
  ⟨(BoxCell.toPicture.map e).op, Prod.ext (ContinuousMap.ext fun _ => by
    change (1 : Matrix.rotationGroup 3)⁻¹ * 1 = 1
    rw [inv_one, one_mul]) rfl⟩

/-- Over a vertex the values of a family of calculi are Kan complexes. -/
theorem kanComplex_familyValue {p : SimplexCategory} {F : (solidFramings p).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (J : BoxCell) (i : Fin (p.len + 1)) :
    SSet.KanComplex (familyValue F J (OrderHom.const _ i)) := by
  obtain ⟨Y, Γ, -, -, ⟨e⟩⟩ := hF.2.2 i 1
  have := Γ.kanComplex (op (FramedPictureCell.mk J.cell))
  exact (kanComplex_of_isIso (e.inv.app (op (FramedPictureCell.mk J.cell))) :)

/-- The values of a family of calculi over an interval at the two ends are weakly equivalent. -/
theorem exists_isWeakEquivalence_familyValue {F : (solidFramings ⦋1⦌).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (J : BoxCell) (i i' : Fin 2) :
    ∃ h : familyValue F J (OrderHom.const _ i) ⟶ familyValue F J (OrderHom.const _ i'),
      IsWeakEquivalence h := by
  have key {J K : BoxCell} (e : J ⟶ K) (he : IsIso (BoxCell.toIndex.map e)) (σ) :
      IsWeakEquivalence (F.map (operatorArrow (p := ⦋1⦌) e σ)) := hF.2.1 e he _ rfl
  have hJ := key (stillInclusion J) (inferInstanceAs (IsIso (𝟙 _)))
  have hend (i) := key (stillEnd J i) (inferInstanceAs (IsIso (𝟙 _))) OrderHom.id
  have := kanComplex_familyValue hF (stillCell J 0) i'
  have := kanComplex_familyValue hF J i'
  obtain ⟨h, hh⟩ := exists_isWeakEquivalence_of_span
    (Y := familyValue F (stillCell J 0) (OrderHom.const _ i')) (hend i) (hend i')
  obtain ⟨k, hk⟩ := exists_isWeakEquivalence_of_span
    (Y := familyValue F J (OrderHom.const _ i')) (hJ (OrderHom.const _ i'))
    (isWeakEquivalence_id _)
  exact ⟨F.map (operatorArrow (stillInclusion J) _) ≫ h ≫ k, (hJ _).comp (hh.comp hk)⟩

/-- The value of a graphical calculus on a cell, with the frame `1`. -/
abbrev calculusValue (F : Brd _⦋0⦌) (J : BoxCell) : SSet.{0} :=
  familyValue (p := ⦋0⦌) F.1 J (OrderHom.const _ 0)

/-- The values of a graphical calculus are Kan complexes. -/
theorem kanComplex_calculusValue (F : Brd _⦋0⦌) (J : BoxCell) :
    SSet.KanComplex (calculusValue F J) :=
  kanComplex_familyValue (p := ⦋0⦌) F.2 J 0

/-- Graphical calculi in one component of `Brd` have weakly equivalent values. -/
theorem exists_isWeakEquivalence_calculusValue {F F' : Brd _⦋0⦌}
    (h : SSet.π₀.mk F = SSet.π₀.mk F') (J : BoxCell) :
    ∃ f : calculusValue F J ⟶ calculusValue F' J, IsWeakEquivalence f := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel F F' h =>
    obtain ⟨E, rfl, rfl⟩ : ∃ E : Brd _⦋1⦌, Brd.δ 1 E = F ∧ Brd.δ 0 E = F' :=
      h.elim fun e => ⟨e.edge, e.src_eq, e.tgt_eq⟩
    exact exists_isWeakEquivalence_familyValue E.2 J ((SimplexCategory.δ 1).toOrderHom 0)
      ((SimplexCategory.δ 0).toOrderHom 0)
  | refl F => exact ⟨𝟙 _, isWeakEquivalence_id _⟩
  | symm F F' _ ih =>
    obtain ⟨f, hf⟩ := ih
    have := kanComplex_calculusValue F J
    exact exists_isWeakEquivalence_of_span hf (isWeakEquivalence_id _)
  | trans F F' F'' _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := ih'
    exact ⟨f ≫ g, hf.comp hg⟩

/-- A diagram that presents a homotopy fixed point has the values of its underlying calculus. -/
theorem Presents.exists_isWeakEquivalence {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    {x : (homotopyFixedPoints rotations Brd) _⦋0⦌} (h : Presents G x) (J : BoxCell) :
    ∃ f : G.obj (op (BoxCell.toPicture.obj J)) ⟶
      calculusValue ((homotopyFixedPoints.forget rotations Brd).app _ x) J,
      IsWeakEquivalence f := by
  obtain ⟨G', w, hG', hw, hx⟩ := h
  have h := congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget rotations Brd)) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_calculusValue h.symm J
  exact ⟨w.app _ ≫ f, (hw _).comp hf⟩

/-- Two diagrams that present one homotopy fixed point have weakly equivalent values. -/
theorem exists_isWeakEquivalence_of_presents {G H : PictureCellᵒᵖ ⥤ SSet.{0}}
    {x : (homotopyFixedPoints rotations Brd) _⦋0⦌} (hG : Presents G x) (hH : Presents H x)
    (J : BoxCell) [SSet.KanComplex (H.obj (op (BoxCell.toPicture.obj J)))] :
    ∃ f : G.obj (op (BoxCell.toPicture.obj J)) ⟶ H.obj (op (BoxCell.toPicture.obj J)),
      IsWeakEquivalence f := by
  obtain ⟨f, hf⟩ := hG.exists_isWeakEquivalence J
  obtain ⟨g, hg⟩ := hH.exists_isWeakEquivalence J
  obtain ⟨k, hk⟩ := exists_isWeakEquivalence_of_span hg (isWeakEquivalence_id _)
  exact ⟨f ≫ k, hf.comp hk⟩

end Supplements
