import Canon.Lemmas.HigherFusion.Ribbon.Cells.Basic
import Mathlib.CategoryTheory.Grothendieck

/-!
# Framed pictures are the arrows of a simplicial category

The pictures with the rotation `1` from a cell to another one over an operator of the parameters are
the framed maps of their strand regions, with the slabs of the last direction as walls.  So the
category of framed pictures is the Grothendieck construction of the simplicial category of cells and
framed maps of strand regions: an arrow is an operator of the parameters and an arrow over the
simplex of its source.

## Main definitions

* `HigherFusion.PictureCell.framed`: the simplicial category of cells and framed pictures.
* `HigherFusion.PictureCell.framedIso`: its isomorphism with that of framed maps of regions.
* `HigherFusion.FramedPictureCell.toGrothendieck`: the equivalence with the Grothendieck
  construction.

## Main results

* `HigherFusion.isFramedMap_fatRegion_pull_iff`: pictures and framed maps have the same conditions.
* `HigherFusion.PictureCell.framed_map_comp`: the restriction along operators is that of pictures.
* `HigherFusion.FramedPictureCell.bijective_toGrothendieck_obj`: the objects are the same.
-/

open CategoryTheory HigherBord Opposite Set

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)

open Region

/-- A family of matrices that is continuous in the time and of positive determinant after time zero
has a determinant that is not negative at time zero. -/
theorem det_nonneg_of_pos {A : unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hA : Continuous A)
    (h : ∀ t, 0 < t → 0 < (A t).det) : 0 ≤ (A 0).det := by
  have hc : IsClosed {t | 0 ≤ (A t).det} := isClosed_le continuous_const hA.matrix_det
  have h1 : closure (Ioi (0 : unitInterval)) ⊆ {t | 0 ≤ (A t).det} :=
    hc.closure_subset_iff.2 fun t ht => (h t ht).le
  rw [closure_Ioi' ⟨1, zero_lt_one⟩] at h1
  exact h1 (mem_Ici.2 le_rfl)

/-- The framed pictures from a cell to another one over the operator `θ` are the framed maps of
their strand regions, with the slabs of the last direction as walls. -/
theorem isFramedMap_fatRegion_pull_iff (J K : Cell) (θ : Fin (J.dim + 1) →o Fin (K.dim + 1))
    (U : Set (SpacePoint J.dim)) (ψ : SpacePoint J.dim → Fin 3 → ℝ)
    (frame : SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) :
    IsFramedMap (P := simplex J.dim) J.fatRegion (K.fatRegion.pull (ExtSimplex.map θ)) U ψ frame ↔
      ∃ f : PictureCell.mk J ⟶ PictureCell.mk K, f.rot = 1 ∧ f.tube.param = θ ∧ f.tube.U = U ∧
        f.tube.ψ = ψ ∧ f.frame = frame := by
  let q : SpacePoint J.dim → SpacePoint K.dim := fun z => (z.1, ExtSimplex.map θ z.2)
  have hq : Continuous q :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map _).comp' continuous_snd)
  have hcpt : ∀ (L : Set (SpacePoint J.dim)) (W : Set (SpacePoint K.dim)), IsCompact L →
      IsCompact W → IsCompact ((Prod.fst '' W) ×ˢ (Prod.snd '' L) ∩ q ⁻¹' W) := fun L W hL hW =>
    ((hW.image continuous_fst).prod (hL.image continuous_snd)).inter_right
      (hW.isClosed.preimage hq)
  constructor
  · intro H
    obtain ⟨O, hO, hUO⟩ := H.exists_isOpen
    have hUR : U ⊆ J.tubeSpace := hUO ▸ inter_subset_right
    have hU : IsOpen U := hUO ▸ hO.inter J.isOpen_tubeSpace
    have hjac : ∀ x ∈ U, spaceJacobian ψ x = frame x 0 := fun x hx => by
      have h := (H.hasFDerivWithinAt x hx).hasFDerivAt
        ((J.isOpen_tubeSpace.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hUR hx))
      rw [spaceJacobian, h.fderiv]
      exact LinearMap.toMatrix'_toLin' _
    have hT : IsTubeMap J K θ U ψ := by
      refine ⟨hU, hUR, fun x hx => (H.eq_zero x hx).1, H.mapsTo, H.contDiffOn, fun x hx => ?_,
        fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun L hL hLc => ?_,
        fun L hL hLc W hW hWc => ?_⟩
      · rw [hjac x hx]
        exact H.submersion x hx
      · rw [hjac x hx]
        exact det_nonneg_of_pos (continuousOn_univ.1 (H.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun t _ => ⟨hx, mem_univ _⟩))
            (H.det_pos x hx)
      · rw [hjac x hx]
        exact H.singular x hx
      · rw [hjac x hx]
        exact H.cut x hx
      · obtain ⟨L', hL', hc, h⟩ := H.bounded L hL hLc
        exact ⟨q '' L', by rintro _ ⟨z, hz, rfl⟩; exact hL' hz, hc.image hq,
          fun x hx hxL => mem_image_of_mem q (h x hx hxL)⟩
      · have h := H.proper L hL hLc _ (fun z hz => hW hz.2) (hcpt L W hLc hWc)
        refine (congrArg IsCompact (Set.ext fun x => ?_)).mp h
        exact and_congr_right fun _ => and_congr_right fun hx =>
          ⟨fun h => h.2, fun h => ⟨⟨⟨_, h, rfl⟩, x, hx, rfl⟩, h⟩⟩
    exact ⟨⟨(⟨(θ, U, ψ), hT⟩, 1, frame),
      fun x hx t => congrFun (H.eq_zero x hx).2 t, H.continuousOn,
      fun x hx => (hjac x hx).symm, H.det_pos, H.frame_one⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨f, hf, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨f.tube.U, f.tube.isOpen, (inter_eq_left.2 f.tube.subset).symm⟩,
      fun x hx => ⟨f.tube.eq_zero x hx, funext (f.frame_eq_zero x hx)⟩, f.tube.mapsTo,
      f.tube.smooth, f.continuousOn_frame, fun x hx => ?_, f.det_frame_pos, fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx hxJ => ?_, fun L hL hLc => ?_,
      fun L hL hLc W hW hWc => ?_⟩
    · rw [f.frame_zero x hx, spaceJacobian, Matrix.toLin'_toMatrix']
      exact (f.tube.differentiableAt_slice hx).hasFDerivAt.hasFDerivWithinAt
    · rw [f.frame_one x hx, hf]
      rfl
    · rw [f.frame_zero x hx]
      exact f.tube.submersion x hx
    · rw [f.frame_zero x hx]
      exact f.tube.singular x hx
    · rw [f.frame_zero x hx]
      exact f.tube.cut x hx hxJ
    · obtain ⟨L', hL', hc, h⟩ := f.tube.bounded L hL hLc
      exact ⟨_, fun z hz => hL' hz.2, hcpt L L' hLc hc,
        fun x hx hxL => ⟨⟨⟨_, h x hx hxL, rfl⟩, x, hxL, rfl⟩, h x hx hxL⟩⟩
    · have h := f.tube.proper L hL hLc (q '' W) (by rintro _ ⟨z, hz, rfl⟩; exact hW hz)
        (hWc.image hq)
      have hc : ContinuousOn (fun x : SpacePoint J.dim => (f.tube.ψ x, x.2)) f.tube.U :=
        (continuous_fst.comp_continuousOn f.tube.continuousOn_toTarget).prodMk
          continuous_snd.continuousOn
      have hs := h.of_isClosed_subset ((hc.mono fun x hx => hx.1).preimage_isClosed_of_isClosed
        h.isClosed hWc.isClosed) inter_subset_left
      refine (congrArg IsCompact (Set.ext fun x => ?_)).mp hs
      exact ⟨fun hx => ⟨hx.1.1, hx.1.2.1, hx.2⟩,
        fun hx => ⟨⟨hx.1, hx.2.1, ⟨_, hx.2.2, rfl⟩⟩, hx.2.2⟩⟩

/-- The framed pictures between cells over the same simplex that do not change the parameters are
the framed maps of their strand regions. -/
theorem isFramedMap_fatRegion_iff_over {q : ℕ} (J K : SimplexCell q) (U : Set (SpacePoint q))
    (ψ : SpacePoint q → Fin 3 → ℝ)
    (frame : SpacePoint q → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) :
    IsFramedMap (P := simplex q) J.cell.fatRegion K.cell.fatRegion U ψ frame ↔
      ∃ f : PictureCell.mk J.cell ⟶ PictureCell.mk K.cell, f.rot = 1 ∧
        f.tube.param = OrderHom.id ∧ f.tube.U = U ∧ f.tube.ψ = ψ ∧ f.frame = frame := by
  have h := congrArg (fun K : SimplexCell q =>
    IsFramedMap (P := simplex q) J.cell.fatRegion K.cell.fatRegion U ψ frame) K.restrict_id
  exact (iff_of_eq h.symm).trans
    (isFramedMap_fatRegion_pull_iff J.cell K.cell OrderHom.id U ψ frame)

/-- The cells over a simplex as the objects of a category: the arrows from `J` to `K` are the framed
pictures from `K` to `J` that do not change the parameters. -/
def FramedCell (q : ℕ) : Type := SimplexCell q

namespace FramedCell

variable {p q : ℕ}

/-- The cell. -/
abbrev cell (J : FramedCell q) : Cell := SimplexCell.cell J

instance category : SmallCategory (FramedCell q) where
  Hom J K := {f : PictureCell.mk K.cell ⟶ PictureCell.mk J.cell //
    f.tube.param = OrderHom.id ∧ f.rot = 1}
  id J := ⟨𝟙 (PictureCell.mk J.cell), rfl, rfl⟩
  comp f g := ⟨g.1 ≫ f.1, congrArg₂ OrderHom.comp f.2.1 g.2.1,
    (FramedPictureCell.category.comp (X := FramedPictureCell.mk _) (Y := FramedPictureCell.mk _)
      (Z := FramedPictureCell.mk _) ⟨g.1, g.2.2⟩ ⟨f.1, f.2.2⟩).2⟩
  id_comp f := Subtype.ext (Category.comp_id f.1)
  comp_id f := Subtype.ext (Category.id_comp f.1)
  assoc f g h := Subtype.ext (Category.assoc h.1 g.1 f.1).symm

/-- Framed pictures that do not change the parameters as framed maps of strand regions. -/
def toFat : FramedCell q ⥤ RegionCell Cell.fatRegion q where
  obj J := J
  map {J K} f := ⟨f.1.tube.U, f.1.tube.ψ, f.1.frame, (isFramedMap_fatRegion_iff_over K J _ _ _).2
    ⟨f.1, f.2.2, f.2.1, rfl, rfl, rfl⟩⟩
  map_id J := Map.ext (TubeMap.id_U J.cell)
    (congrArg (fun S => S.indicator Prod.fst) (TubeMap.id_U J.cell)) rfl
  map_comp {J K N} f g := by
    have e : g.1.tube.toTarget = fun x : SpacePoint q => (g.1.tube.ψ x, x.2) := funext fun x =>
      Prod.ext rfl ((congrArg (fun α : _ →o _ => ExtSimplex.map α x.2) g.2.1).trans
        (ExtSimplex.map_id x.2))
    let S (T : SpacePoint q → SpacePoint q) : Set (SpacePoint q) :=
      {x ∈ g.1.tube.U | T x ∈ f.1.tube.U}
    exact Map.ext (congrArg S e)
      (congrArg (fun T => (S T).indicator fun x => f.1.tube.ψ (T x)) e)
      (congrArg (fun T => (S T).indicator fun x t => f.1.frame (T x) t * g.1.frame x t) e)

instance : (toFat (q := q)).Faithful where
  map_injective {_ _ f g} h := Subtype.ext (Picture.ext (TubeMap.ext (f.2.1.trans g.2.1.symm)
    (congrArg Map.U h) (congrArg Map.ψ h)) (f.2.2.trans g.2.2.symm) (congrArg Map.frame h))

instance : (toFat (q := q)).Full where
  map_surjective {J K} a := by
    obtain ⟨f, hf, hθ, hU, hψ, hF⟩ :=
      (isFramedMap_fatRegion_iff_over K J _ _ _).1 (Map.isFramedMap a)
    exact ⟨⟨f, hθ, hf⟩, Map.ext hU hψ hF⟩

variable (q) in
/-- The category of cells and framed pictures over a simplex is that of framed maps. -/
def isoFat : Cat.of (FramedCell q) ≅ Cat.of (RegionCell Cell.fatRegion q) where
  hom := toFat.toCatHom
  inv := Functor.toCatHom
    { obj J := J
      map f := toFat.preimage f
      map_id _ := toFat.preimage_id
      map_comp f g := toFat.preimage_comp f g }
  hom_inv_id := Cat.ext (Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (toFat.preimage_map f))
  inv_hom_id := Cat.ext (Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (toFat.map_preimage f))

end FramedCell

/-- The simplicial category of cells and framed pictures, with the arrows reversed. -/
def PictureCell.framed : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
  fatCells.copyObj (fun L => Cat.of (FramedCell L.unop.len)) fun L =>
    (FramedCell.isoFat L.unop.len).symm

/-- Framed pictures and framed maps of strand regions give the same simplicial category. -/
def PictureCell.framedIso : PictureCell.framed ≅ fatCells :=
  (fatCells.isoCopyObj _ _).symm

/-- The restriction of framed pictures along an operator on the parameters is compatible with the
inclusions of the restricted cells. -/
theorem PictureCell.framed_map_comp {p q : ℕ} (α : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
    {J K : FramedCell q} (f : J ⟶ K) :
    ((PictureCell.framed.map α.op).toFunctor.map f).1 ≫ restrictPicture J.cell α.toOrderHom =
      restrictPicture K.cell α.toOrderHom ≫ f.1 := by
  let T (x : SpacePoint p) : SpacePoint q := (x.1, ExtSimplex.map α.toOrderHom x.2)
  let r := restrictPicture K.cell α.toOrderHom
  let g := (PictureCell.framed.map α.op).toFunctor.map f
  let k : FramedPictureCell.mk (K.cell.restrictParam α.toOrderHom) ⟶ FramedPictureCell.mk J.cell :=
    (⟨r, rfl⟩ : FramedPictureCell.mk (K.cell.restrictParam α.toOrderHom) ⟶
      FramedPictureCell.mk K.cell) ≫ ⟨f.1, f.2.2⟩
  have h : FramedCell.toFat.map g = (fatCells.map α.op).toFunctor.map (FramedCell.toFat.map f) :=
    FramedCell.toFat.map_preimage _
  have hr : ∀ x ∈ r.tube.U, r.tube.toTarget x = T x := fun x hx =>
    Prod.ext (indicator_of_mem hx _) rfl
  have hc : ∀ x, T x ∈ f.1.tube.U ↔ x ∈ k.1.tube.U := fun x =>
    ⟨fun hx =>
      have hxr : x ∈ r.tube.U := restrictPicture_U.ge (f.1.tube.subset hx)
      ⟨hxr, (congrArg (· ∈ f.1.tube.U) (hr x hxr)).mpr hx⟩,
      fun hx => (congrArg (· ∈ f.1.tube.U) (hr x hx.1)).mp hx.2⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := comp_restrictPicture (J := J.cell) g.1
  refine Picture.ext (TubeMap.ext ?_ (h₁.trans ((congrArg Map.U h).trans (Set.ext hc)))
    (h₂.trans ((congrArg Map.ψ h).trans (funext fun x => ?_))))
    (h₃.trans (g.2.2.trans k.2.symm)) (h₄.trans ((congrArg Map.frame h).trans (funext fun x => ?_)))
  · exact (congrArg α.toOrderHom.comp g.2.1).trans
      (congrArg (OrderHom.comp · α.toOrderHom) f.2.1).symm
  · by_cases hx : x ∈ k.1.tube.U
    · exact ((TubeMap.compMap_of_mem _ _ hx).trans (congrArg f.1.tube.ψ (hr x hx.1))).symm
    · exact (f.1.tube.eq_zero _ fun h => hx ((hc x).1 h)).trans (k.1.tube.eq_zero x hx).symm
  · funext t
    by_cases hx : x ∈ k.1.tube.U
    · refine ((Picture.compFrame_of_mem r f.1 hx t).trans ((congrArg₂ (· * ·)
        (congrArg (f.1.frame · t) (hr x hx.1)) (congrFun (indicator_of_mem hx.1 _) t)).trans
          (mul_one _))).symm
    · exact (f.1.frame_eq_zero _ (fun h => hx ((hc x).1 h)) t).trans
        (k.1.frame_eq_zero x hx t).symm

namespace FramedPictureCell

/-- The framed map of strand regions of a framed picture, as an arrow over the simplex of its
source. -/
def toFatCells {J K : FramedPictureCell} (f : J ⟶ K) :
    (fatCells.map (SimplexCategory.mkHom f.1.tube.param).op).toFunctor.obj K.cell.2 ⟶
      (J.cell.2 : RegionCell Cell.fatRegion J.cell.dim) :=
  ⟨f.1.tube.U, f.1.tube.ψ, f.1.frame,
    (isFramedMap_fatRegion_pull_iff J K _ _ _ _).2 ⟨f.1, f.2, rfl, rfl, rfl, rfl⟩⟩

/-- **The category of framed pictures is the Grothendieck construction of the simplicial category of
cells**, with the arrows reversed: the functor is an equivalence, bijective on objects. -/
def toGrothendieck : FramedPictureCellᵒᵖ ⥤ Grothendieck fatCells where
  obj J := ⟨op (SimplexCategory.mk J.unop.cell.dim), J.unop.cell.2⟩
  map f := ⟨(SimplexCategory.mkHom f.unop.1.tube.param).op, toFatCells f.unop⟩
  map_id J := by
    have h := SimplexCell.restrict_id J.unop.cell.2
    refine Grothendieck.ext _ _ rfl (eq_of_heq ((eqToHom_comp_heq _ _).trans
      (HEq.trans ?_ (eqToHom_heq_id_cod (C := RegionCell Cell.fatRegion _) _ _ h).symm)))
    exact RegionCell.heq_of_eq h rfl (TubeMap.id_U J.unop.cell)
      (congrArg (fun S => S.indicator Prod.fst) (TubeMap.id_U J.unop.cell)) rfl
  map_comp f g := by
    refine Grothendieck.ext _ _ rfl (eq_of_heq ((eqToHom_comp_heq _ _).trans
      (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)))
    exact RegionCell.heq_of_eq (SimplexCell.restrict_comp _ _ _) rfl rfl rfl rfl

/-- The objects of the two categories are the same. -/
theorem bijective_toGrothendieck_obj : Function.Bijective toGrothendieck.obj :=
  Function.bijective_iff_has_inverse.2
    ⟨fun X => op (mk ⟨X.base.unop.len, X.fiber⟩), fun _ => rfl, fun _ => rfl⟩

instance : toGrothendieck.Faithful where
  map_injective {K J f g} h := by
    have hθ : f.unop.1.tube.param = g.unop.1.tube.param :=
      congrArg (fun a : toGrothendieck.obj K ⟶ toGrothendieck.obj J => a.base.unop.toOrderHom) h
    have hU := congrArg (fun a => Map.U (Grothendieck.Hom.fiber a)) h
    have hψ := congrArg (fun a => Map.ψ (Grothendieck.Hom.fiber a)) h
    have hF := congrArg (fun a => Map.frame (Grothendieck.Hom.fiber a)) h
    have h' : f.unop.1 = g.unop.1 :=
      Picture.ext (TubeMap.ext hθ hU hψ) (f.unop.2.trans g.unop.2.symm) hF
    exact Quiver.Hom.unop_inj (Subtype.ext h')

instance : toGrothendieck.Full where
  map_surjective {K J} a := by
    obtain ⟨θ, a⟩ := a
    obtain ⟨f, hf, hθ, hU, hψ, hF⟩ := (isFramedMap_fatRegion_pull_iff J.unop.cell K.unop.cell
      θ.unop.toOrderHom _ _ _).1 (Map.isFramedMap a)
    refine ⟨Quiver.Hom.op ⟨f, hf⟩, Grothendieck.ext _ _
      (congrArg (fun α => (SimplexCategory.mkHom α).op) hθ) (eq_of_heq
        ((eqToHom_comp_heq _ _).trans (RegionCell.heq_of_eq ?_ rfl hU hψ hF)))⟩
    exact congrArg (fun α => SimplexCell.restrict α K.unop.cell.2) hθ

instance : toGrothendieck.EssSurj where
  mem_essImage X :=
    have ⟨J, hJ⟩ := bijective_toGrothendieck_obj.2 X
    ⟨J, ⟨eqToIso hJ⟩⟩

instance : toGrothendieck.IsEquivalence where

end FramedPictureCell

end HigherFusion

end
