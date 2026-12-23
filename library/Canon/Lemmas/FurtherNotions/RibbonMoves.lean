/-
The moves on expressions in elementary graphs are deformations of coloured ribbon graphs.
-/
import Canon.Lemmas.Export.Skein.DeformedStack
import Canon.Lemmas.Export.Skein.DeformedTensor
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.FurtherNotions.RibbonPresentation
import Canon.Lemmas.RibbonDiagram.RowSlides
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Structure
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.RibbonGraph.RowJoin

/-!
# The moves present the isotopy of coloured ribbon graphs

An expression in elementary ribbon graphs (`RibbonDiagramB`) is drawn by ribbon diagrams over the
square. Two expressions are related by the moves `RibbonDiagramB.IsotopicB` exactly when their
drawings can be deformed into each other through ribbon diagrams.

That deformable drawings are related by the moves is proved in
`Canon/Lemmas/FurtherNotions/RibbonPresentation.lean`. For the other direction every move is a
deformation: stacks and juxtapositions of deformable diagrams are deformable, the classes of ribbon
diagrams form a ribbon category, and a coupon absorbs the rebracketing of its rows.

## Main results

* `FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo`: the moves present the isotopy of
  coloured ribbon graphs.
* `FurtherNotions.RibbonPresentation.isDeformableTo_iff_isotopies`: deformations are finite sequences
  of isotopies, each fixed outside the interior of a 3-ball.
* `FurtherNotions.RibbonPresentation.isomorphic_iff_isotopies`: so are the isomorphisms of diagrams.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

universe v u

noncomputable section

namespace FurtherNotions.RibbonPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)}

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory

/-! ### The classes of drawings -/

/-- The class of the drawings of an expression in the category of classes of ribbon diagrams. -/
def drawnClass (T : RibbonDiagramB C X Y) : boundaryObject ℤ X ⟶ boundaryObject ℤ Y :=
  (isDrawn T).choose.toHom ℤ

/-- Every drawing of an expression has its class. -/
theorem drawnClass_eq {T : RibbonDiagramB C X Y} {D : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = T.figure) : drawnClass T = D.toHom ℤ :=
  Diagram.toHom_eq_of_figure_eq ℤ (hD.trans (isDrawn T).choose_spec.symm)

/-- Parallel ribbons are the identity. -/
theorem drawnClass_id (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.id X) = 𝟙 (boundaryObject ℤ X) :=
  (RibbonCat.idHom_eq ℤ (isDrawn (RibbonDiagramB.id X)).choose_spec).symm

/-- Stacks are composites. -/
theorem drawnClass_comp (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C Y Z) :
    drawnClass (f.comp g) = drawnClass f ≫ drawnClass g :=
  (RibbonCat.stackHom_toHom ℤ (by
    constructor <;> rw [(isDrawn (f.comp g)).choose_spec, (isDrawn f).choose_spec,
      (isDrawn g).choose_spec] <;> rfl)).symm

/-- Juxtapositions are tensor products. -/
theorem drawnClass_tensor (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C X' Y') :
    drawnClass (f.tensor g) = drawnClass f ⊗ₘ drawnClass g :=
  (RibbonCat.tensorHom_toHom ℤ (by
    show (isDrawn (f.tensor g)).choose.figure = _
    rw [(isDrawn (f.tensor g)).choose_spec, (isDrawn f).choose_spec, (isDrawn g).choose_spec]
    rfl)).symm

/-- Rebracketings are slides. -/
theorem drawnClass_struct (s : X ⟶ Y) :
    drawnClass (RibbonDiagramB.struct s : RibbonDiagramB C X Y) = slide ℤ (ends_eq_of_hom s) :=
  toHom_struct ℤ s (isDrawn (RibbonDiagramB.struct s)).choose_spec

/-- Two rebracketings one after the other are composites. -/
theorem drawnClass_struct_comp (s : X ⟶ Y) (s' : Y ⟶ Z) :
    drawnClass (RibbonDiagramB.struct (s ≫ s') : RibbonDiagramB C X Z) =
      drawnClass (RibbonDiagramB.struct s : RibbonDiagramB C X Y) ≫
        drawnClass (RibbonDiagramB.struct s' : RibbonDiagramB C Y Z) := by
  rw [drawnClass_struct, drawnClass_struct, drawnClass_struct, slide_comp]

/-- The rebracketing of three rows is the associator. -/
theorem drawnClass_associator (X Y Z : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.struct (α_ X Y Z).hom : RibbonDiagramB C _ _) =
      (α_ (boundaryObject ℤ X) (boundaryObject ℤ Y) (boundaryObject ℤ Z)).hom :=
  (drawnClass_struct _).trans (associator_eq_slide ℤ X Y Z).symm

/-- The rebracketing of three rows back is the inverse associator. -/
theorem drawnClass_associator_inv (X Y Z : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.struct (α_ X Y Z).inv : RibbonDiagramB C _ _) =
      (α_ (boundaryObject ℤ X) (boundaryObject ℤ Y) (boundaryObject ℤ Z)).inv :=
  (drawnClass_struct _).trans (inv_eq_slide ℤ (X := (X.tensor Y).tensor Z)
    (Y := X.tensor (Y.tensor Z)) (α_ _ _ _) _ (associator_eq_slide ℤ X Y Z)).symm

/-- Removing an empty row on the left is the left unitor. -/
theorem drawnClass_leftUnitor (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.struct (λ_ X).hom : RibbonDiagramB C _ _) =
      (λ_ (boundaryObject ℤ X)).hom :=
  (drawnClass_struct _).trans (leftUnitor_eq_slide ℤ X).symm

/-- Adding an empty row on the left is the inverse left unitor. -/
theorem drawnClass_leftUnitor_inv (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.struct (λ_ X).inv : RibbonDiagramB C _ _) =
      (λ_ (boundaryObject ℤ X)).inv :=
  (drawnClass_struct _).trans (inv_eq_slide ℤ (X := FreeMonoidalCategory.unit.tensor X) (Y := X)
    (λ_ _) _ (leftUnitor_eq_slide ℤ X)).symm

/-- Removing an empty row on the right is the right unitor. -/
theorem drawnClass_rightUnitor (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.struct (ρ_ X).hom : RibbonDiagramB C _ _) =
      (ρ_ (boundaryObject ℤ X)).hom :=
  (drawnClass_struct _).trans (rightUnitor_eq_slide ℤ X).symm

/-- Adding an empty row on the right is the inverse right unitor. -/
theorem drawnClass_rightUnitor_inv (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.struct (ρ_ X).inv : RibbonDiagramB C _ _) =
      (ρ_ (boundaryObject ℤ X)).inv :=
  (drawnClass_struct _).trans (inv_eq_slide ℤ (X := X.tensor FreeMonoidalCategory.unit) (Y := X)
    (ρ_ _) _ (rightUnitor_eq_slide ℤ X)).symm

/-- Crossings are braidings. -/
theorem drawnClass_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.crossing X Y) =
      (β_ (boundaryObject ℤ X) (boundaryObject ℤ Y)).hom :=
  (RibbonCat.braidHom_eq ℤ _ _ (isDrawn (RibbonDiagramB.crossing X Y)).choose_spec).symm

/-- Opposite crossings are inverse braidings. -/
theorem drawnClass_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.crossingInv X Y) =
      (β_ (boundaryObject ℤ X) (boundaryObject ℤ Y)).inv := by
  have h := (isDrawn (RibbonDiagramB.crossingInv X Y)).choose_spec
  have e : RibbonCat.braidInvHom ℤ (boundary X) (boundary Y) = Diagram.toHom ℤ _ :=
    RibbonCat.pathHom_eq ℤ _ _ _ (h.trans (by
      rw [iSup_fin_two, sup_comm]
      exact congrArg₂ (· ⊔ ·)
        (congrArg _ (funext fun t => (Block.slide3_one_sub _ _ _ _ t).symm))
        (congrArg _ (funext fun t => (Block.slide3_one_sub _ _ _ _ t).symm))))
  exact e.symm

/-- Full turns are twists. -/
theorem drawnClass_twist (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.twist X) =
      (RibbonCat.twistIso ℤ C).hom.app (boundaryObject ℤ X) :=
  (RibbonCat.twistHom_eq ℤ _ (isDrawn (RibbonDiagramB.twist X)).choose_spec).symm

/-- Opposite full turns are inverse twists. -/
theorem drawnClass_twistInv (X : FreeMonoidalCategory (C × Bool)) :
    drawnClass (RibbonDiagramB.twistInv X) =
      (RibbonCat.twistIso ℤ C).inv.app (boundaryObject ℤ X) :=
  (RibbonCat.twistInvHom_eq ℤ _ (isDrawn (RibbonDiagramB.twistInv X)).choose_spec).symm

/-- The pairings of a point, with its dual point given by an equal set of points. -/
theorem pairing_laws {P R : Boundary C} (h : P.dual = R) {c : ℝ} (hc : P.IsPush c)
    {E : Diagram Boundary.empty (P.tensor R)} (hE : E.figure = P.arcsFigure true c)
    {F : Diagram (R.tensor P) Boundary.empty} (hF : F.figure = P.arcsFigure false c) :
    let p : RibbonCat ℤ C := P
    let r : RibbonCat ℤ C := R
    let u : 𝟙_ (RibbonCat ℤ C) ⟶ p ⊗ r := E.toHom ℤ
    let n : r ⊗ p ⟶ 𝟙_ (RibbonCat ℤ C) := F.toHom ℤ
    (u ⊗ₘ 𝟙 p) ≫ (α_ p r p).hom ≫ (𝟙 p ⊗ₘ n) = (λ_ p).hom ≫ (ρ_ p).inv ∧
      (𝟙 r ⊗ₘ u) ≫ (α_ r p r).inv ≫ (n ⊗ₘ 𝟙 r) = (ρ_ r).hom ≫ (λ_ r).inv ∧
      u ≫ ((RibbonCat.twistIso ℤ C).hom.app p ⊗ₘ 𝟙 r) =
        u ≫ (𝟙 p ⊗ₘ (RibbonCat.twistIso ℤ C).hom.app r) := by
  subst h
  intro p r u n
  have hu : u = η_ p pᘁ := (RibbonCat.capHom_eq ℤ P hc hE).symm
  have hn : n = ε_ p pᘁ := (RibbonCat.cupHom_eq ℤ P hc hF).symm
  rw [hu, hn]
  simp only [tensorHom_id, id_tensorHom]
  refine ⟨ExactPairing.evaluation_coevaluation p pᘁ, ExactPairing.coevaluation_evaluation p pᘁ, ?_⟩
  have h := coevaluation_comp_rightAdjointMate ((RibbonCat.twistIso ℤ C).hom.app p)
  rw [(RibbonCat.isRibbon_twistIso ℤ C).2 p] at h
  exact h.symm

/-- Cups, caps and twists satisfy the laws of pairings. -/
theorem drawnClass_cup_cap (V : C) :
    let p : RibbonCat ℤ C := boundaryObject ℤ (.of (V, true))
    let r : RibbonCat ℤ C := boundaryObject ℤ (.of (V, false))
    let u : 𝟙_ (RibbonCat ℤ C) ⟶ p ⊗ r := drawnClass (RibbonDiagramB.cup V)
    let n : r ⊗ p ⟶ 𝟙_ (RibbonCat ℤ C) := drawnClass (RibbonDiagramB.cap V)
    (u ⊗ₘ 𝟙 p) ≫ (α_ p r p).hom ≫ (𝟙 p ⊗ₘ n) = (λ_ p).hom ≫ (ρ_ p).inv ∧
      (𝟙 r ⊗ₘ u) ≫ (α_ r p r).inv ≫ (n ⊗ₘ 𝟙 r) = (ρ_ r).hom ≫ (λ_ r).inv ∧
      u ≫ ((RibbonCat.twistIso ℤ C).hom.app p ⊗ₘ 𝟙 r) =
        u ≫ (𝟙 p ⊗ₘ (RibbonCat.twistIso ℤ C).hom.app r) :=
  pairing_laws (Boundary.eq_of_pts_eq (dual_point_pts V true))
    (Boundary.isPush_zero_point _ RibbonDiagramB.centre_mem_openSquare V true)
    (isDrawn (RibbonDiagramB.cup V)).choose_spec (isDrawn (RibbonDiagramB.cap V)).choose_spec

/-! ### Moves are deformations -/

/-- Expressions with one class have drawings that deform into each other. -/
theorem isDeformableTo_of_drawnClass_eq {T T' : RibbonDiagramB C X Y}
    (h : drawnClass T = drawnClass T') {D D' : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = T.figure) (hD' : D'.figure = T'.figure) : D.IsDeformableTo D' :=
  RibbonIsotopy.isDeformableTo_of_isomorphic (RibbonCat.isomorphic_of_toHom_eq
    ((drawnClass_eq hD).symm.trans (h.trans (drawnClass_eq hD'))))

/-- **Every move is a deformation.** If two expressions are related by the moves, then their
drawings can be deformed into each other through ribbon diagrams. -/
theorem isDeformableTo_of_isotopicB {T T' : RibbonDiagramB C X Y} (h : IsotopicB T T')
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure)
    (hD' : D'.figure = T'.figure) : D.IsDeformableTo D' := by
  induction h with
  | refl f => exact Diagram.isDeformableTo_of_figure_eq (hD.trans hD'.symm)
  | symm _ ih => exact (ih hD' hD).symm
  | @trans _ _ f g h _ _ ih ih' =>
    obtain ⟨E, hE⟩ := isDrawn g
    exact (ih hD hE).trans (ih' hE hD')
  | @comp _ _ _ f f' g g' _ _ ih ih' =>
    obtain ⟨F, hF⟩ := isDrawn f
    obtain ⟨F', hF'⟩ := isDrawn f'
    obtain ⟨G, hG⟩ := isDrawn g
    obtain ⟨G', hG'⟩ := isDrawn g'
    refine Export.isDeformableTo_of_isStack (ih hF hF') (ih' hG hG') ?_ ?_
    · constructor <;> rw [hD, hF, hG] <;> rfl
    · constructor <;> rw [hD', hF', hG'] <;> rfl
  | @tensor _ _ _ _ f f' g g' _ _ ih ih' =>
    obtain ⟨F, hF⟩ := isDrawn f
    obtain ⟨F', hF'⟩ := isDrawn f'
    obtain ⟨G, hG⟩ := isDrawn g
    obtain ⟨G', hG'⟩ := isDrawn g'
    refine Export.isDeformableTo_of_isTensor (ih hF hF') (ih' hG hG') ?_ ?_
    · show D.figure = _
      rw [hD, hF, hG]
      rfl
    · show D'.figure = _
      rw [hD', hF', hG']
      rfl
  | coupon_struct s f s' => exact CouponLegs.isDeformableTo_coupon s f s' hD hD'
  | id_comp f =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_id, Category.id_comp]
  | comp_id f =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_id, Category.comp_id]
  | assoc f g h =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    simp only [drawnClass_comp, Category.assoc]
  | tensor_id X Y =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_tensor, drawnClass_id, drawnClass_id, drawnClass_id]
    exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_tensor, drawnClass_comp, drawnClass_comp, drawnClass_comp, drawnClass_tensor,
      drawnClass_tensor]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_struct, drawnClass_id]
    exact slide_self ℤ X
  | struct_comp s s' =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_struct_comp]
  | struct_tensor s s' =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_tensor, drawnClass_struct, drawnClass_struct, drawnClass_struct]
    exact (slide_tensor ℤ _ _).symm
  | alpha_naturality f g h =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_tensor, drawnClass_tensor,
      drawnClass_tensor, drawnClass_associator, drawnClass_associator]
    exact associator_naturality _ _ _
  | lambda_naturality f =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_id, drawnClass_leftUnitor,
      drawnClass_leftUnitor]
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_id, drawnClass_rightUnitor,
      drawnClass_rightUnitor]
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | crossing_crossingInv X Y =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_crossing, drawnClass_crossingInv, drawnClass_id]
    exact Iso.hom_inv_id _
  | crossingInv_crossing X Y =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_crossing, drawnClass_crossingInv, drawnClass_id]
    exact Iso.inv_hom_id _
  | crossing_naturality f g =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_tensor,
      drawnClass_crossing, drawnClass_crossing]
    exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    simp only [drawnClass_comp, drawnClass_tensor, drawnClass_id, drawnClass_crossing,
      drawnClass_associator]
    have h := BraidedCategory.hexagon_forward (boundaryObject ℤ X) (boundaryObject ℤ Y)
      (boundaryObject ℤ Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    simp only [drawnClass_comp, drawnClass_tensor, drawnClass_id, drawnClass_crossing,
      drawnClass_associator_inv]
    have h := BraidedCategory.hexagon_reverse (boundaryObject ℤ X) (boundaryObject ℤ Y)
      (boundaryObject ℤ Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_twist, drawnClass_twistInv, drawnClass_id]
    exact (RibbonCat.twistIso ℤ C).hom_inv_id_app _
  | twistInv_twist X =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_twist, drawnClass_twistInv, drawnClass_id]
    exact (RibbonCat.twistIso ℤ C).inv_hom_id_app _
  | twist_naturality f =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_twist, drawnClass_twist]
    exact (RibbonCat.twistIso ℤ C).hom.naturality (drawnClass f)
  | twist_tensor X Y =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_crossing,
      drawnClass_crossing, drawnClass_twist, drawnClass_twist, drawnClass_twist]
    exact (RibbonCat.isRibbon_twistIso ℤ C).1 (boundaryObject ℤ X) (boundaryObject ℤ Y)
  | cup_cap V =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_tensor, drawnClass_id,
      drawnClass_associator, drawnClass_struct_comp, drawnClass_leftUnitor,
      drawnClass_rightUnitor_inv]
    exact (drawnClass_cup_cap V).1
  | cap_cup V =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_tensor, drawnClass_id,
      drawnClass_associator_inv, drawnClass_struct_comp, drawnClass_rightUnitor,
      drawnClass_leftUnitor_inv]
    exact (drawnClass_cup_cap V).2.1
  | twist_cup V =>
    refine isDeformableTo_of_drawnClass_eq ?_ hD hD'
    rw [drawnClass_comp, drawnClass_comp, drawnClass_tensor, drawnClass_tensor, drawnClass_id,
      drawnClass_id, drawnClass_twist, drawnClass_twist]
    exact (drawnClass_cup_cap V).2.2

/-! ### Isotopies of ribbon graphs -/

section Isotopies

variable {A B : Boundary C}

/-- A smooth family of ribbon diagrams over `[0, 1]` is fixed outside the interior of the set `K`:
the points of the ribbons, with their framing vectors, and the points of the coupons that do not
lie in the interior of `K` at the time `0` do not move. -/
def IsFixedOutside (K : Set (ℝ × ℝ × ℝ)) (F : Diagram.Family A B (Icc (0 : ℝ) 1)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, F.strand r (0, s) ∉ interior K →
      F.strand r (t, s) = F.strand r (0, s) ∧ F.framing r (t, s) = F.framing r (0, s)) ∧
    ∀ c, ∀ q ∈ unitSquare, F.plaque c (0, q) ∉ interior K → F.plaque c (t, q) = F.plaque c (0, q)

/-- A smooth family of ribbon diagrams is fixed outside the interior of the cube: only the free
ends of the ribbons lie there, and they stay at the points of the boundaries. -/
theorem isFixedOutside_cube (F : Diagram.Family A B (Icc (0 : ℝ) 1)) :
    IsFixedOutside (Icc 0 1) F := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine fun t ht => ⟨fun r s hs h => ?_, fun c q hq h => ?_⟩
  · obtain ⟨e, he, rfl⟩ : ∃ e, F.graph.IsFree (r, e) ∧ s = level e := by
      by_contra hne
      exact h (openCube_subset_interior_cube ((F.diagram 0 h₀).strand_mem_openCube r s hs
        fun e he hse => hne ⟨e, he, hse⟩))
    have hp := F.strand_free_eq isPreconnected_Icc (b := (r, e)) he ht h₀
    refine ⟨hp, ?_⟩
    obtain ⟨top, a, ha, -, -, h1, h2, -⟩ := (F.diagram t ht).free_end (r, e) he
    obtain ⟨top', a', ha', -, -, h1', h2', -⟩ := (F.diagram 0 h₀).free_end (r, e) he
    have e₁ := h1.symm.trans (hp.trans h1')
    simp only [Prod.mk.injEq] at e₁
    obtain rfl : top = top' := level_injective e₁.2.2
    obtain rfl : a = a' := by
      cases top
      · exact A.position_injective a ha a' ha' (Prod.ext e₁.1 e₁.2.1)
      · exact B.position_injective a ha a' ha' (Prod.ext e₁.1 e₁.2.1)
    exact h2.trans h2'.symm
  · exact absurd (openCube_subset_interior_cube ((F.diagram 0 h₀).plaque_mem_openCube c q hq)) h

/-- **Deformations are isotopies fixed outside balls.** One ribbon diagram can be deformed into
another exactly when finitely many isotopies in succession lead from the one to the other, each of
them a smooth family of ribbon diagrams on one coloured ribbon graph that is fixed outside the
interior of a 3-ball of the cube. This is the relation of Cooke, Definition 1.4, for diagrams over
the square; diagrams with the same figure count as equal. -/
theorem isDeformableTo_iff_isotopies {D D' : Diagram A B} :
    D.IsDeformableTo D' ↔ Relation.EqvGen (fun E E' : Diagram A B => E.figure = E'.figure ∨
      ∃ (F : Diagram.Family A B (Icc (0 : ℝ) 1)) (K : Set (ℝ × ℝ × ℝ)), IsThreeBall K ∧
        K ⊆ Icc 0 1 ∧ IsFixedOutside K F ∧ E.shape = F.shapeAt 0 ∧ E'.shape = F.shapeAt 1)
        D D' := by
  have h : ∀ E E' : Diagram A B, E.IsDeformationStep E' ↔
      ∃ (F : Diagram.Family A B (Icc (0 : ℝ) 1)) (K : Set (ℝ × ℝ × ℝ)), IsThreeBall K ∧
        K ⊆ Icc 0 1 ∧ IsFixedOutside K F ∧ E.shape = F.shapeAt 0 ∧ E'.shape = F.shapeAt 1 := by
    refine fun E E' => Diagram.isDeformationStep_iff_exists_family.trans ⟨?_, ?_⟩
    · rintro ⟨F, h⟩
      exact ⟨F, Icc 0 1, isThreeBall_cube, subset_rfl, isFixedOutside_cube F, h⟩
    · rintro ⟨F, -, -, -, -, h⟩
      exact ⟨F, h⟩
  simp only [Diagram.IsDeformableTo, h]

/-- **Isomorphic diagrams are joined by isotopies fixed outside balls**: finitely many isotopies in
succession lead from one diagram to the other, each of them a smooth family of ribbon diagrams on
one coloured ribbon graph that is fixed outside the interior of a 3-ball of the cube. So motions of
space and smooth families of diagrams generate the same relation as these families alone. -/
theorem isomorphic_iff_isotopies {D D' : Diagram A B} :
    D.Isomorphic D' ↔ Relation.EqvGen (fun E E' : Diagram A B => E.figure = E'.figure ∨
      ∃ (F : Diagram.Family A B (Icc (0 : ℝ) 1)) (K : Set (ℝ × ℝ × ℝ)), IsThreeBall K ∧
        K ⊆ Icc 0 1 ∧ IsFixedOutside K F ∧ E.shape = F.shapeAt 0 ∧ E'.shape = F.shapeAt 1)
        D D' :=
  Iff.trans ⟨RibbonIsotopy.isDeformableTo_of_isomorphic, Diagram.IsDeformableTo.isomorphic⟩
    isDeformableTo_iff_isotopies

end Isotopies

/-! ### The presentation -/

/-- **The moves present the isotopy of coloured ribbon graphs.** Let two expressions in elementary
ribbon graphs be drawn by ribbon diagrams over the square. Then the expressions are related by the
moves exactly when one drawing can be deformed into the other through ribbon diagrams, that is,
when their coloured ribbon graphs are isotopic (`isDeformableTo_iff_isotopies`). Every expression
is drawn by some diagram, `RibbonDiagramB.isDrawn`. -/
theorem isotopicB_iff_isDeformableTo {T T' : RibbonDiagramB C X Y}
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure)
    (hD' : D'.figure = T'.figure) : IsotopicB T T' ↔ D.IsDeformableTo D' :=
  ⟨fun h => isDeformableTo_of_isotopicB h hD hD', isotopicB_of_isDeformableTo hD hD'⟩

end FurtherNotions.RibbonPresentation
