/-
Substitution of rows for the letters of an expression for a coloured ribbon graph.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.RibbonDiagram.Basic

/-!
# Substitution of rows for letters

An expression for a coloured ribbon graph (`RibbonDiagramB`) runs between rows of signed colours.
In a strict ribbon category every signed colour may be replaced by a row with the same object, if
arcs and coupons between these rows are given.  The value of the expression does not change.

## Main definitions

* `FurtherNotions.KirbyPlug.Substitution θ`: rows for the signed colours, with arcs and coupons.
* `FurtherNotions.KirbyPlug.Substitution.diagram`: the expression with the rows put in.

## Main results

* `FurtherNotions.KirbyPlug.Substitution.arrow_eval_diagram`: its value.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [IsStrict V]

/-- In a strict category the rebracketings are equalities of objects. -/
theorem exists_project_map_eq {α : Type u} (f : α → V) {X Y : FreeMonoidalCategory α} (s : X ⟶ Y) :
    ∃ h, (FreeMonoidalCategory.project f).map s = eqToHom h := by
  induction s using Quotient.inductionOn with
  | h s =>
    induction s with
    | id X => exact ⟨rfl, (FreeMonoidalCategory.project f).map_id X⟩
    | α_hom X Y Z =>
      obtain ⟨h, e⟩ := IsStrict.exists_associator_eq ((FreeMonoidalCategory.project f).obj X)
        ((FreeMonoidalCategory.project f).obj Y) ((FreeMonoidalCategory.project f).obj Z)
      exact ⟨h, congrArg Iso.hom e⟩
    | α_inv X Y Z =>
      obtain ⟨h, e⟩ := IsStrict.exists_associator_eq ((FreeMonoidalCategory.project f).obj X)
        ((FreeMonoidalCategory.project f).obj Y) ((FreeMonoidalCategory.project f).obj Z)
      exact ⟨h.symm, congrArg Iso.inv e⟩
    | l_hom X =>
      obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq ((FreeMonoidalCategory.project f).obj X)
      exact ⟨h, congrArg Iso.hom e⟩
    | l_inv X =>
      obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq ((FreeMonoidalCategory.project f).obj X)
      exact ⟨h.symm, congrArg Iso.inv e⟩
    | ρ_hom X =>
      obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq ((FreeMonoidalCategory.project f).obj X)
      exact ⟨h, congrArg Iso.hom e⟩
    | ρ_inv X =>
      obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq ((FreeMonoidalCategory.project f).obj X)
      exact ⟨h.symm, congrArg Iso.inv e⟩
    | @comp X Y Z s t hs ht =>
      obtain ⟨h, e⟩ := hs
      obtain ⟨h', e'⟩ := ht
      exact ⟨h.trans h', ((FreeMonoidalCategory.project f).map_comp (⟦s⟧ : X ⟶ Y) ⟦t⟧).trans
        (by rw [e, e', eqToHom_trans])⟩
    | whiskerLeft X s hs =>
      obtain ⟨h, e⟩ := hs
      exact ⟨congrArg (_ ⊗ ·) h, (congrArg (_ ◁ ·) e).trans (whiskerLeft_eqToHom _ _)⟩
    | whiskerRight s Y hs =>
      obtain ⟨h, e⟩ := hs
      exact ⟨congrArg (· ⊗ _) h, (congrArg (· ▷ _) e).trans (eqToHom_whiskerRight _ _)⟩
    | tensor s t hs ht =>
      obtain ⟨h, e⟩ := hs
      obtain ⟨h', e'⟩ := ht
      refine ⟨congrArg₂ (· ⊗ ·) h h', (congrArg₂ (· ⊗ₘ ·) e e').trans ?_⟩
      rw [tensorHom_def, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]
      rfl

variable [RightRigidCategory V]

omit [IsStrict V] in
/-- The object of a row does not change when rows with the same objects are put in for its
letters. -/
theorem obj_project_eq {row : V × Bool → FreeMonoidalCategory (V × Bool)}
    (h : ∀ a, obj (row a) = signedObj a) :
    ∀ X, obj ((FreeMonoidalCategory.project row).obj X) = obj X
  | .of a => h a
  | .unit => rfl
  | .tensor X Y => congrArg₂ (· ⊗ ·) (obj_project_eq h X) (obj_project_eq h Y)

variable [BraidedCategory V]

/-- **Rows for the signed colours**, with the same objects, and arcs and coupons between these rows,
with the same values. -/
structure Substitution (θ : 𝟭 V ≅ 𝟭 V) where
  /-- The row for a signed colour. -/
  row (a : V × Bool) : FreeMonoidalCategory (V × Bool)
  /-- The arcs with both ends at the top. -/
  cup (A : V) : RibbonDiagramB V .unit ((row (A, true)).tensor (row (A, false)))
  /-- The arcs with both ends at the bottom. -/
  cap (A : V) : RibbonDiagramB V ((row (A, false)).tensor (row (A, true))) .unit
  /-- The coupons. -/
  coupon {X Y : FreeMonoidalCategory (V × Bool)} (f : obj X ⟶ obj Y) :
    RibbonDiagramB V ((FreeMonoidalCategory.project row).obj X)
      ((FreeMonoidalCategory.project row).obj Y)
  obj_row (a : V × Bool) : obj (row a) = signedObj a
  arrow_eval_cup (A : V) : Arrow.mk (eval θ (cup A)) = Arrow.mk (η_ A Aᘁ)
  arrow_eval_cap (A : V) : Arrow.mk (eval θ (cap A)) = Arrow.mk (ε_ A Aᘁ)
  arrow_eval_coupon {X Y : FreeMonoidalCategory (V × Bool)} (f : obj X ⟶ obj Y) :
    Arrow.mk (eval θ (coupon f)) = Arrow.mk f

namespace Substitution

variable {θ : 𝟭 V ≅ 𝟭 V} (σ : Substitution θ)

/-- Rows of signed colours with the rows put in. -/
abbrev rows : FreeMonoidalCategory (V × Bool) ⥤ FreeMonoidalCategory (V × Bool) :=
  FreeMonoidalCategory.project σ.row

/-- An expression with the rows put in. -/
def diagram : {X Y : FreeMonoidalCategory (V × Bool)} → RibbonDiagramB V X Y →
    RibbonDiagramB V (σ.rows.obj X) (σ.rows.obj Y)
  | _, _, .id X => .id (σ.rows.obj X)
  | _, _, .comp f g => (diagram f).comp (diagram g)
  | _, _, .tensor f g => (diagram f).tensor (diagram g)
  | _, _, .struct s => .struct (σ.rows.map s)
  | _, _, .crossing X Y => .crossing (σ.rows.obj X) (σ.rows.obj Y)
  | _, _, .crossingInv X Y => .crossingInv (σ.rows.obj X) (σ.rows.obj Y)
  | _, _, .twist X => .twist (σ.rows.obj X)
  | _, _, .twistInv X => .twistInv (σ.rows.obj X)
  | _, _, .cup A => σ.cup A
  | _, _, .cap A => σ.cap A
  | _, _, .coupon _ _ f => σ.coupon f

omit [IsStrict V] in
/-- The object of a row does not change. -/
theorem obj_rows (X : FreeMonoidalCategory (V × Bool)) : obj (σ.rows.obj X) = obj X :=
  obj_project_eq σ.obj_row X

/-- **The value of an expression with the rows put in.** -/
theorem arrow_eval_diagram {X Y : FreeMonoidalCategory (V × Bool)} (D : RibbonDiagramB V X Y) :
    Arrow.mk (eval θ (σ.diagram D)) = Arrow.mk (eval θ D) := by
  have app : ∀ {F G : V ⥤ V} (t : F ⟶ G) {A B : V}, A = B →
      Arrow.mk (t.app A) = Arrow.mk (t.app B) := by
    rintro F G t A _ rfl
    rfl
  have eq : ∀ {A B A' B' : V} (h : A = B) (h' : A' = B'), A = A' →
      Arrow.mk (eqToHom h) = Arrow.mk (eqToHom h') := by
    rintro A _ _ _ rfl rfl rfl
    rfl
  induction D with
  | id X => exact app (𝟙 (𝟭 V)) (σ.obj_rows X)
  | comp f g hf hg => exact arrow_mk_comp_congr hf hg
  | tensor f g hf hg =>
    exact congrArg₂ (fun a b : Arrow V => Arrow.mk (a.hom ⊗ₘ b.hom)) hf hg
  | @struct X Y s =>
    obtain ⟨h, e⟩ := exists_project_map_eq signedObj s
    obtain ⟨h', e'⟩ := exists_project_map_eq signedObj (σ.rows.map s)
    exact (congrArg Arrow.mk e').trans ((eq h' h (σ.obj_rows X)).trans (congrArg Arrow.mk e).symm)
  | crossing X Y =>
    exact congrArg₂ (fun A B : V => Arrow.mk (β_ A B).hom) (σ.obj_rows X) (σ.obj_rows Y)
  | crossingInv X Y =>
    exact congrArg₂ (fun A B : V => Arrow.mk (β_ A B).inv) (σ.obj_rows X) (σ.obj_rows Y)
  | twist X => exact app θ.hom (σ.obj_rows X)
  | twistInv X => exact app θ.inv (σ.obj_rows X)
  | cup A => exact σ.arrow_eval_cup A
  | cap A => exact σ.arrow_eval_cap A
  | coupon X Y f => exact σ.arrow_eval_coupon f

end Substitution

end FurtherNotions.KirbyPlug

end
