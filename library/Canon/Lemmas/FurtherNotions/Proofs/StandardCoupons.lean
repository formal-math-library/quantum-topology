/-
Isotopy of the coloured ribbon graphs that are composed of standard elementary graphs.
-/
import Canon.Lemmas.FurtherNotions.Proofs.RibbonPresentation
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Isotopy of ribbon graphs with standard coupons

A motion of space carries a coupon along point by point, so it keeps the places at which the
ribbons are attached to it. In an isotopy of ribbon graphs the ribbons may slide along the bases of
the coupons. This file shows that the two notions agree for the graphs composed of standard
elementary graphs, in which all coupons with the same ends are attached to their ribbons in the
same way, and that every coloured ribbon graph can be deformed into one of these.

An expression in elementary graphs is made standard by rebracketing the rows of its coupons. The
class under motions of space of the graph that is drawn then does not change under the moves, and
the moves present the isotopy of ribbon graphs.

## Main definitions

* `FurtherNotions.StandardCoupons.IsStandard`: all coupons of an expression stand between rows that are
  bracketed to the right.
* `FurtherNotions.StandardCoupons.standard`: the standard expression of an expression.

## Main results

* `FurtherNotions.StandardCoupons.isomorphic_iff_isDeformableTo`: standard graphs are isomorphic,
  `RibbonGraphB.Diagram.Isomorphic`, exactly when they can be deformed into each other through
  ribbon graphs.
* `FurtherNotions.StandardCoupons.exists_isStandard`: every graph can be deformed into a standard one.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

noncomputable section

namespace FurtherNotions.StandardCoupons

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory RibbonDiagramB.OtherBridge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Standard expressions -/

/-- An expression in elementary graphs is standard when all its coupons stand between rows that
are bracketed to the right. -/
def IsStandard : ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y → Prop
  | _, _, .comp f g => IsStandard f ∧ IsStandard g
  | _, _, .tensor f g => IsStandard f ∧ IsStandard g
  | _, _, .coupon X Y _ => X = listRow (ends X) ∧ Y = listRow (ends Y)
  | _, _, _ => True

/-- The rebracketing of a row to the right. -/
def toRight (X : FreeMonoidalCategory (C × Bool)) : X ⟶ listRow (ends X) :=
  inv (exists_rowMap_eq_rowIso X).choose

/-- The expression in which every coupon is replaced by a coupon between rows that are bracketed
to the right, after and before the rebracketings of its rows. -/
def standard : ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y →
    RibbonDiagramB C X Y
  | _, _, .comp f g => .comp (standard f) (standard g)
  | _, _, .tensor f g => .tensor (standard f) (standard g)
  | _, _, .coupon X Y f => .comp (.struct (toRight X)) (.comp
      (.coupon (listRow (ends X)) (listRow (ends Y))
        (rowMap (inv (toRight X)) ≫ f ≫ rowMap (toRight Y))) (.struct (inv (toRight Y))))
  | _, _, .id X => .id X
  | _, _, .struct s => .struct s
  | _, _, .crossing X Y => .crossing X Y
  | _, _, .crossingInv X Y => .crossingInv X Y
  | _, _, .twist X => .twist X
  | _, _, .twistInv X => .twistInv X
  | _, _, .cup V => .cup V
  | _, _, .cap V => .cap V

/-- The standard expression is standard. -/
theorem isStandard_standard {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    IsStandard (standard T) := by
  induction T with
  | comp f g hf hg => exact ⟨hf, hg⟩
  | tensor f g hf hg => exact ⟨hf, hg⟩
  | coupon X Y f =>
    exact ⟨trivial, ⟨by rw [ends_listRow], by rw [ends_listRow]⟩, trivial⟩
  | _ => exact trivial

/-- A rebracketing followed by its inverse does nothing to the objects of the rows. -/
theorem rowMap_comp_inv {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    rowMap s ≫ rowMap (inv s) = 𝟙 (obj X) := by
  rw [← rowMap_comp, IsIso.hom_inv_id, rowMap_id]

/-- The colour of a standard coupon, read between the rows of the coupon that it replaces. -/
theorem conj_toRight {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y) :
    rowMap (toRight X) ≫ (rowMap (inv (toRight X)) ≫ f ≫ rowMap (toRight Y)) ≫
      rowMap (inv (toRight Y)) = f := by
  simp only [Category.assoc]
  rw [rowMap_comp_inv, Category.comp_id, ← Category.assoc, rowMap_comp_inv, Category.id_comp]

/-- An expression is related by the moves to the standard one. -/
theorem isotopicB_standard {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y) :
    RibbonDiagramB.IsotopicB (standard T) T := by
  induction T with
  | comp f g hf hg => exact .comp hf hg
  | tensor f g hf hg => exact .tensor hf hg
  | coupon X Y f =>
    have h := IsotopicB.coupon_struct (toRight X)
      (rowMap (inv (toRight X)) ≫ f ≫ rowMap (toRight Y)) (inv (toRight Y))
    exact (congrArg (fun g => RibbonDiagramB.IsotopicB (standard (.coupon X Y f))
      (.coupon X Y g)) (conj_toRight f)).mp h
  | _ => exact .refl _

/-! ### The classes of standard expressions -/

/-- The class of a coupon between rows that are bracketed to the right, after and before
rebracketings. -/
def placed {X Y : FreeMonoidalCategory (C × Bool)} {l m : List (C × Bool)} (a : X ⟶ listRow l)
    (g : obj (listRow l) ⟶ obj (listRow m)) (b : listRow m ⟶ Y) :
    rowsReading.row X ⟶ rowsReading.row Y :=
  rowsReading.value (.comp (.struct a) (.comp (.coupon (listRow l) (listRow m) g) (.struct b)))

/-- The class of such a coupon depends only on the composite of its colour with the
rebracketings. -/
theorem placed_eq {X Y : FreeMonoidalCategory (C × Bool)} {l l' m m' : List (C × Bool)}
    (hl : l = l') (hm : m = m') {a : X ⟶ listRow l} {g : obj (listRow l) ⟶ obj (listRow m)}
    {b : listRow m ⟶ Y} {a' : X ⟶ listRow l'} {g' : obj (listRow l') ⟶ obj (listRow m')}
    {b' : listRow m' ⟶ Y} (h : rowMap a ≫ g ≫ rowMap b = rowMap a' ≫ g' ≫ rowMap b') :
    placed a g b = placed a' g' b' := by
  subst hl hm
  obtain rfl : a = a' := Subsingleton.elim _ _
  obtain rfl : b = b' := Subsingleton.elim _ _
  obtain rfl : g = g' := (cancel_mono (rowMap b)).1 ((cancel_epi (rowMap a)).1 h)
  rfl

/-- Composites of five morphisms. -/
theorem assoc_five {D : Type*} [Category D] {a b c d e f : D} (s : a ⟶ b) (x : b ⟶ c) (g : c ⟶ d)
    (y : d ⟶ e) (s' : e ⟶ f) : s ≫ (x ≫ g ≫ y) ≫ s' = (s ≫ x) ≫ g ≫ y ≫ s' := by
  simp only [Category.assoc]

/-- Expressions related by the moves become, after all their coupons are made standard, one class
of sliced diagrams. -/
theorem value_standard_eq {X Y : FreeMonoidalCategory (C × Bool)} {T T' : RibbonDiagramB C X Y}
    (h : RibbonDiagramB.IsotopicB T T') :
    rowsReading.value (standard T) = rowsReading.value (standard T') := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact congrArg₂ (· ≫ ·) ih ih'
  | tensor _ _ ih ih' => exact congrArg₂ (· ⊗ₘ ·) ih ih'
  | @coupon_struct X X' Y Y' s f s' =>
    have e : rowsReading.value (standard (.comp (.struct s) (.comp (.coupon X Y f) (.struct s')))) =
        placed (s ≫ toRight X) (rowMap (inv (toRight X)) ≫ f ≫ rowMap (toRight Y))
          (inv (toRight Y) ≫ s') := by
      exact (assoc_five _ _ _ _ _).trans (congrArg₂ (fun a b => a ≫ _ ≫ b)
        ((FreeMonoidalCategory.project endLine).map_comp s (toRight X)).symm
        ((FreeMonoidalCategory.project endLine).map_comp (inv (toRight Y)) s').symm)
    refine e.trans (placed_eq (ends_eq_of_hom s).symm (ends_eq_of_hom s') ?_)
    rw [conj_toRight, rowMap_comp, rowMap_comp]
    have := conj_toRight f
    simp only [Category.assoc] at this ⊢
    rw [reassoc_of% this]
    rfl
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id X Y => exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X => exact (FreeMonoidalCategory.project endLine).map_id X
  | struct_comp s s' => exact (FreeMonoidalCategory.project endLine).map_comp s s'
  | struct_tensor s s' => exact project_map_tensor endLine s s'
  | alpha_naturality f g h => exact associator_naturality _ _ _
  | lambda_naturality f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | crossing_crossingInv X Y => exact Iso.hom_inv_id _
  | crossingInv_crossing X Y => exact Iso.inv_hom_id _
  | crossing_naturality f g => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward (rowsReading.row X) (rowsReading.row Y)
      (rowsReading.row Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse (rowsReading.row X) (rowsReading.row Y)
      (rowsReading.row Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X => exact Iso.hom_inv_id _
  | twistInv_twist X => exact Iso.inv_hom_id _
  | twist_naturality f => exact RibbonCategory.twist_naturality (rowsReading.value (standard f))
  | twist_tensor X Y => exact RibbonCategory.twist_tensor _ _
  | cup_cap V =>
    have h := ExactPairing.evaluation_coevaluation (endLine (V, true)) (endLine (V, true))ᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup V =>
    have h := ExactPairing.coevaluation_evaluation (endLine (V, true)) (endLine (V, true))ᘁ
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup V =>
    have h := coevaluation_comp_rightAdjointMate (RibbonCategory.twist (endLine (V, true))).hom
    rw [← RibbonCategory.twist_rightDual, ← tensorHom_id, ← id_tensorHom] at h
    exact h.symm

/-- Making the coupons of a standard expression standard does not change its class. -/
theorem value_standard {X Y : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C X Y}
    (hT : IsStandard T) : rowsReading.value (standard T) = rowsReading.value T := by
  induction T with
  | comp f g hf hg => exact congrArg₂ (· ≫ ·) (hf hT.1) (hg hT.2)
  | tensor f g hf hg => exact congrArg₂ (· ⊗ₘ ·) (hf hT.1) (hg hT.2)
  | coupon X Y f =>
    obtain ⟨hX, hY⟩ := hT
    generalize ends X = l at hX
    generalize ends Y = m at hY
    subst hX hY
    have e : rowsReading.value (RibbonDiagramB.coupon (listRow l) (listRow m) f) =
        placed (𝟙 (listRow l)) f (𝟙 (listRow m)) :=
      ((congrArg₂ (fun a b => a ≫ _ ≫ b) ((FreeMonoidalCategory.project endLine).map_id (listRow l))
        ((FreeMonoidalCategory.project endLine).map_id (listRow m))).trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm
    refine Eq.trans ?_ e.symm
    refine placed_eq (ends_listRow l) (ends_listRow m) ?_
    rw [conj_toRight, rowMap_id, rowMap_id, Category.comp_id, Category.id_comp]
  | _ => rfl

/-! ### Isotopies of standard graphs -/

/-- **Two graphs with standard coupons are related by motions of space exactly when they can be
deformed into each other** through ribbon graphs, in which the ribbons may slide along the bases of
the coupons. -/
theorem isomorphic_iff_isDeformableTo {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (hT : IsStandard T) (hT' : IsStandard T')
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure)
    (hD' : D'.figure = T'.figure) : D.Isomorphic D' ↔ D.IsDeformableTo D' :=
  ⟨fun h => h.isDeformableTo (isCentred_boundary X) (isCentred_boundary Y), fun h =>
    isomorphic_of_rowsValue_eq ((value_standard hT).symm.trans ((value_standard_eq
      (RibbonPresentation.isotopicB_of_isDeformableTo hD hD' h)).trans (value_standard hT')))
      hD hD'⟩

/-- Every coloured ribbon graph can be deformed into one that is composed of standard elementary
graphs. -/
theorem exists_isStandard {X Y : FreeMonoidalCategory (C × Bool)}
    (D : Diagram (boundary X) (boundary Y)) :
    ∃ (T : RibbonDiagramB C X Y) (E : Diagram (boundary X) (boundary Y)),
      IsStandard T ∧ E.figure = T.figure ∧ D.IsDeformableTo E := by
  obtain ⟨T, E, hE, h⟩ := D.exists_isDeformableTo_drawn
  obtain ⟨E', hE'⟩ := isDrawn (standard T)
  exact ⟨standard T, E', isStandard_standard T, hE', h.trans
    (RibbonPresentation.isDeformableTo_of_isotopicB (isotopicB_standard T).symm hE hE')⟩

end FurtherNotions.StandardCoupons
