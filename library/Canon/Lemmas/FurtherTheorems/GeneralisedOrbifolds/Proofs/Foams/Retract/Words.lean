/-
One word gives both values of a closed diagram coloured by pairs.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.EdgeColour
import Canon.Bridge.Proofs.CGP.State.Johnson.Component
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.DGGPR.StateSpace.Proofs.GraphValue.CouponLabels
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Boxes
import Canon.Lyubashenko.Proofs.Bichrome.CutDrawing

/-!
# One word gives both values of a closed diagram coloured by pairs
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Canon Canon.SlicedTangle Lyubashenko Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

universe v u w w' v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

open RibbonDiagramB.OtherBridge (bracketWord forgetWord rowsExpression sliced_rowsExpression
  slices_forget_bracketWord evaluation_map_sliced evalFunctor)
open Canon.RenormalizedInvariant (couponColour)
open LatticeConjectures.Skein (IsStrictOnObjects)
open DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- **A closed diagram whose graph is drawn by a word with new colours** has an expression with the
value of the word. -/
theorem exists_isPresentedBy_eval {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (R : D.Realisation) {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
    {S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {d : SlicedTangle κ Coupon [] []} (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph S.1) d)
    (X : κ → C) (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      CouponColour C (s.map (Prod.map X _root_.id)) (t.map (Prod.map X _root_.id)))
    (hS : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer C).labelling D.colouring)
      isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) (S.substitute X g))
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom) :
    ∃ e : RibbonDiagramB C .unit .unit, D.IsPresentedBy e ∧
      RibbonDiagramB.eval θ e =
        evalPath (_root_.id ∘ X) (pullCoupon _root_.id X couponColour g) d.slices d.isPath := by
  let d' : SlicedTangle C (CouponColour C) [] [] := d.mapColours X g
  refine ⟨rowsExpression (bracketWord d').slices (bracketWord d').isPath,
    isPresentedBy_of_isDrawing R hS (d := d') ?_ rfl, ?_⟩
  · rw [Skein.RibbonPicture.ofGraph_substitute]
    exact hd.mapColours
  · have hf : forgetWord (bracketWord d') = d' := SlicedTangle.ext (slices_forget_bracketWord d')
    have hs := (sliced_rowsExpression (bracketWord d')).trans
      ((Category.id_comp _).trans (Category.comp_id _))
    have h : RibbonDiagramB.eval θ
        (rowsExpression (bracketWord d').slices (bracketWord d').isPath) =
          evalPath _root_.id couponColour d'.slices d'.isPath :=
      (Category.id_comp _).symm.trans ((evaluation_map_sliced θ hθ _).symm.trans
        ((Category.comp_id _).trans ((congrArg evalFunctor.map (hs.trans
          (congrArg (DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _)) hf))).trans rfl)))
    refine h.trans (Eq.symm ?_)
    exact (evalPath_mapColours _root_.id X couponColour g d.isPath).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The coupons of a graph with given ends, when every ribbon has a colour of its own. -/
def OwnBox (Γ : RibbonGraphB) (s t : List (TangleEnd (Fin Γ.ribbons))) : Type :=
  {c : Fin Γ.coupons // Γ.baseEnds _root_.id c false = s ∧ Γ.baseEnds _root_.id c true = t}

/-- Every ribbon has a colour of its own, and every coupon is its label. -/
def ownLabelling (Γ : RibbonGraphB) : Γ.Labelling (Fin Γ.ribbons) (OwnBox Γ) where
  col := _root_.id
  lab c := ⟨Γ.baseEnds _root_.id c false, Γ.baseEnds _root_.id c true, ⟨c, rfl, rfl⟩⟩
  bottom_eq _ := rfl
  top_eq _ := rfl

section Coupons

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [RightRigidCategory B]
  {Γ : RibbonGraphB} (K : Γ.Colouring B)

theorem baseColour_eq_tensorList (c : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour K.ribbon c top =
      RibbonGraphB.tensorList ((Γ.baseEnds _root_.id c top).map (endObject K.ribbon)) := by
  rw [baseColour, baseEnds, List.map_map]
  refine congrArg RibbonGraphB.tensorList (List.map_congr_left fun b _ => ?_)
  show Γ.legColour K.ribbon (!top) b = _
  rw [legColour, Function.comp_apply]
  cases Γ.upward b !top <;> rfl

/-- The colour of a coupon between the products of the colours of its ends. -/
def ownColour {s t : List (TangleEnd (Fin Γ.ribbons))} (b : OwnBox Γ s t) :
    RibbonGraphB.tensorList (s.map (endObject K.ribbon)) ⟶
      RibbonGraphB.tensorList (t.map (endObject K.ribbon)) :=
  eqToHom (by rw [baseColour_eq_tensorList, b.2.1]) ≫ K.coupon b.1 ≫
    eqToHom (by rw [baseColour_eq_tensorList, b.2.2])

/-- It is the same arrow. -/
theorem mk_ownColour {s t : List (TangleEnd (Fin Γ.ribbons))} (b : OwnBox Γ s t) :
    Arrow.mk (ownColour K b) = Arrow.mk (K.coupon b.1) :=
  RibbonGraphB.arrowMk_eqToHom_comp _ _ _

variable {F : B ⥤ C} (hF : IsStrictOnObjects F) {κ : Type w}

omit [BraidedCategory C] [Canon.RibbonCategory C] in
include hF in
/-- A functor that respects products and duals takes products of ends to products of ends. -/
theorem obj_tensorList_ends (X : κ → B) (L : List (TangleEnd κ)) :
    F.obj (RibbonGraphB.tensorList (L.map (endObject X))) = RibbonGraphB.tensorList
      ((L.map (Prod.map (F.obj ∘ X) _root_.id)).map (endObject _root_.id)) := by
  rw [hF.obj_tensorList, List.map_map, List.map_map]
  refine congrArg RibbonGraphB.tensorList (List.map_congr_left fun a _ => ?_)
  obtain ⟨c, _ | _⟩ := a
  · exact hF.obj_dual _
  · rfl

/-- The image of the product of the colours of some ends. -/
def endsIso (X : κ → B) (L : List (TangleEnd κ)) :
    F.obj (RibbonGraphB.tensorList (L.map (endObject X))) ≅ endsObject (F.obj ∘ X) L :=
  eqToIso (obj_tensorList_ends hF X L) ≪≫ endsTensorIso _ ≪≫
    eqToIso (endsObject_map_comp _root_.id (F.obj ∘ X) L)

/-- The image of the colour of a coupon. -/
def imageColour {s t : List (TangleEnd (Fin Γ.ribbons))} (b : OwnBox Γ s t) :
    CouponColour C (s.map (Prod.map (F.obj ∘ K.ribbon) _root_.id))
      (t.map (Prod.map (F.obj ∘ K.ribbon) _root_.id)) :=
  (endsTensorIso _).inv ≫ (eqToHom (obj_tensorList_ends hF K.ribbon s).symm ≫
    F.map (ownColour K b) ≫ eqToHom (obj_tensorList_ends hF K.ribbon t)) ≫ (endsTensorIso _).hom

omit [BraidedCategory C] [Canon.RibbonCategory C] in
theorem pullCoupon_imageColour {s t : List (TangleEnd (Fin Γ.ribbons))} (b : OwnBox Γ s t) :
    pullCoupon (Coupon := OwnBox Γ) (F := _root_.id) (F.obj ∘ K.ribbon) couponColour
      (imageColour K hF) b =
      (endsIso hF K.ribbon s).inv ≫ F.map (ownColour K b) ≫ (endsIso hF K.ribbon t).hom := by
  simp [pullCoupon, imageColour, endsIso]

theorem labelling_mapColouring (c : Fin Γ.coupons) :
    ((idTransfer C).labelling (LatticeConjectures.Skein.mapColouring hF K)).lab c =
      ((ownLabelling Γ).lab c).mapColours (F.obj ∘ K.ribbon) (imageColour K hF) := by
  have h : ∀ top, Γ.baseEnds (F.obj ∘ K.ribbon) c top =
      (Γ.baseEnds _root_.id c top).map (Prod.map (F.obj ∘ K.ribbon) _root_.id) := fun top => by
    rw [baseEnds, baseEnds, List.map_map]
    rfl
  refine DGGPR.AreCycles.labelling_lab_eq_mk (h false) (h true) ?_
  refine (LatticeConjectures.Skein.mapColouring_arrow hF K c).trans ?_
  refine Eq.trans ?_ (RibbonGraphB.arrowMk_eqToHom_comp _ _ _).symm
  exact (congrArg F.mapArrow.obj (mk_ownColour K ⟨c, rfl, rfl⟩)).symm

/-- A normal form serves the image of a diagram. -/
def mapRealisation {Λ : Diagram (Boundary.empty : Boundary B) Boundary.empty} (R : Λ.Realisation) :
    (Recolour.closed hF Λ).Realisation where
  g := R.g
  side := R.side
  isSquareShear := ⟨R.isSquareShear.contDiff, R.isSquareShear.side, R.isSquareShear.pos,
    R.isSquareShear.port, R.isSquareShear.slope⟩
  side_contDiff := R.side_contDiff
  side_periodic := R.side_periodic
  side_pos := R.side_pos
  side_leg := R.side_leg

end Coupons

/-- **One word gives the values of all images of a closed diagram.** -/
theorem exists_ownWord {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [RightRigidCategory B]
    (Λ : Diagram (Boundary.empty : Boundary B) Boundary.empty) :
    ∃ d : SlicedTangle (Fin Λ.graph.ribbons) (OwnBox Λ.graph) [] [],
      (∀ r, Λ.graph.annular r = false → ∀ Us ∈ ColourSplit.chains r d.slices,
        ColourSplit.IsChain [] d.slices Us → ∃ b, Us = ColourSplit.constChain r b d.slices) ∧
      (∀ c, ∃ x ∈ d.slices, ∃ (s t : List (TangleEnd (Fin Λ.graph.ribbons)))
        (box : OwnBox Λ.graph s t), x.gen = .coupon box ∧ box.1 = c) ∧
      ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
        [Canon.RibbonCategory C] {F : B ⥤ C} (hF : IsStrictOnObjects F) (θ : 𝟭 C ≅ 𝟭 C),
        (∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom) →
        ∃ e : RibbonDiagramB C .unit .unit, (Recolour.closed hF Λ).IsPresentedBy e ∧
          RibbonDiagramB.eval θ e = evalPath (F.obj ∘ Λ.colouring.ribbon)
            (fun s t b => (endsIso hF Λ.colouring.ribbon s).inv ≫
              F.map (ownColour Λ.colouring b) ≫ (endsIso hF Λ.colouring.ribbon t).hom)
            d.slices d.isPath := by
  obtain ⟨R⟩ := Λ.exists_realisation
  let S := R.embedded (ownLabelling Λ.graph) isEmbeddingOn_ofCoords3 (subset_univ _)
    Λ.not_isFree_empty
  obtain ⟨S', d, hiso, hdraw, -, -⟩ := Skein.RibbonTangle.exists_isIsotopic_isDrawing S
  refine ⟨d, fun r hr Us hU hU' => ?_, fun c => ?_, fun {C} _ _ _ _ _ F hF θ hθ => ?_⟩
  · obtain ⟨eL, eE, he⟩ := hiso.exists_strandEquiv
    let ψ := R.strandEquiv (ownLabelling Λ.graph) isEmbeddingOn_ofCoords3 (subset_univ _)
      Λ.not_isFree_empty
    have key : ∀ x, S'.1.strandColour x = ψ ((Equiv.sumCongr eL eE).symm x) := fun x => by
      obtain ⟨x, rfl⟩ := (Equiv.sumCongr eL eE).surjective x
      rw [he, Equiv.symm_apply_apply]
      exact R.strandColour_embedded ..
    obtain ⟨j, hj⟩ : ∃ j, ψ.symm r = Sum.inr j := by
      have h := R.annular_strandEquiv (ownLabelling Λ.graph) isEmbeddingOn_ofCoords3 (subset_univ _)
        Λ.not_isFree_empty (ψ.symm r)
      rw [show R.strandEquiv _ _ _ _ (ψ.symm r) = r from ψ.apply_symm_apply r, hr] at h
      generalize ψ.symm r = x at h
      obtain _ | j := x
      · simp at h
      · exact ⟨j, rfl⟩
    let φ := (Equiv.sumCongr eL eE).symm.trans ψ
    have hφ : φ.symm r = Sum.inr (eE j) := congrArg (Equiv.sumCongr eL eE) hj
    obtain ⟨h₁, h₂⟩ := Canon.Skein.isPreconnected_colourSet_edge (eE j)
      ((key (Sum.inr (eE j))).trans (φ.symm_apply_eq.1 hφ).symm) fun x hx =>
        (φ.eq_symm_apply.2 ((key x).symm.trans hx)).trans hφ
    exact hdraw.exists_eq_constChain_of_isPreconnected h₂ h₁ hU hU'
  · obtain ⟨x, hx, s, t, box, hgen, h⟩ := Skein.IsDrawing.exists_couponLabel hiso hdraw
      (fun l => l.box.1 = c) (j := c) rfl
    exact ⟨x, hx, s, t, box, hgen, h⟩
  · have hS : ClosedEmbeddedRibbonGraph.IsIsotopic
        ((mapRealisation hF R).embedded
          ((idTransfer C).labelling (Recolour.closed hF Λ).colouring)
          isEmbeddingOn_ofCoords3 (subset_univ _) (Recolour.closed hF Λ).not_isFree_empty)
        (S'.substitute (F.obj ∘ Λ.colouring.ribbon) (imageColour Λ.colouring hF)) := by
      refine .trans _ _ _ (ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces ?_)
        (hiso.substitute (f := F.obj ∘ Λ.colouring.ribbon) (g := imageColour Λ.colouring hF))
      exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun c => (labelling_mapColouring Λ.colouring hF c).symm,
        fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨e, he, h⟩ := exists_isPresentedBy_eval (mapRealisation hF R) hdraw _ _ hS θ hθ
    exact ⟨e, he, h.trans (congrArg (fun G : ∀ ⦃s t : List (TangleEnd (Fin Λ.graph.ribbons))⦄,
      OwnBox Λ.graph s t → (endsObject (F.obj ∘ Λ.colouring.ribbon) s ⟶
        endsObject (F.obj ∘ Λ.colouring.ribbon) t) => evalPath _ G d.slices d.isPath)
      (funext fun s => funext fun t => funext fun b =>
        pullCoupon_imageColour Λ.colouring hF b))⟩

end FurtherTheorems.GeneralisedOrbifolds

end
