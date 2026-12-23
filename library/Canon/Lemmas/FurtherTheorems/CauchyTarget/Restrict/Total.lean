/-
The cells of a bicategory with their boundaries, and the operations on them.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Cells with their boundaries

Two 2-morphisms of a bicategory can be compared when their boundaries are equal, and that may hold
without being true by definition.  The type `TotalCell M` of all 2-morphisms of `M` with their
boundaries has the operations of the bicategory as partially defined operations, so an equation
between pasted 2-morphisms becomes an equation without dependent types.

## Main definitions

* `TotalHom M`, `TotalCell M`, `TotalIso M`: the 1-morphisms, the 2-morphisms and the invertible
  2-morphisms of `M` with their boundaries.
* `TotalHom.comp`, `TotalCell.comp`, `TotalCell.whiskerLeft`, `TotalCell.whiskerRight`,
  `TotalIso.associator`: the operations, with arbitrary values where they are not defined.
* `TotalCell.mk_rules`: the pasting operations of `M` are these operations.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace CategoryTheory.Bicategory

variable (M : Type u) [Bicategory.{w, v} M]

/-- A 1-morphism of `M` with its ends. -/
structure TotalHom where
  /-- The source. -/
  {src : M}
  /-- The target. -/
  {tgt : M}
  /-- The 1-morphism. -/
  hom : src ⟶ tgt

/-- A 2-morphism of `M` with its boundary. -/
structure TotalCell where
  /-- The source. -/
  {src : M}
  /-- The target. -/
  {tgt : M}
  /-- The 1-morphism from which the 2-morphism starts. -/
  {dom : src ⟶ tgt}
  /-- The 1-morphism at which it ends. -/
  {cod : src ⟶ tgt}
  /-- The 2-morphism. -/
  cell : dom ⟶ cod

/-- An invertible 2-morphism of `M` with its boundary. -/
structure TotalIso where
  /-- The source. -/
  {src : M}
  /-- The target. -/
  {tgt : M}
  /-- The 1-morphism from which the 2-morphism starts. -/
  {dom : src ⟶ tgt}
  /-- The 1-morphism at which it ends. -/
  {cod : src ⟶ tgt}
  /-- The invertible 2-morphism. -/
  iso : dom ≅ cod

variable {M} {a b c d : M}

/-- 2-morphisms with one boundary are equal when they are so with their boundaries. -/
theorem TotalCell.eq_of_mk_eq {f g : a ⟶ b} {η θ : f ⟶ g} (h : TotalCell.mk η = .mk θ) :
    η = θ := by
  cases h
  rfl

/-- The value of the partial function with the graph `R`, or `e` where it is not defined. -/
def ofGraph {β : Type*} (R : β → Prop) (e : β) : β :=
  open Classical in if h : ∃ y, R y then h.choose else e

/-- Where the graph has one value, that value is taken. -/
theorem ofGraph_eq {β : Type*} {R : β → Prop} {e y : β} (h : R y) (hR : ∀ y', R y' → y' = y) :
    ofGraph R e = y := by
  have h' : ∃ y, R y := ⟨y, h⟩
  rw [ofGraph, dif_pos h']
  exact hR _ h'.choose_spec

namespace TotalHom

/-- `z` is the composite of `x` and `y`. -/
inductive IsComp : TotalHom M → TotalHom M → TotalHom M → Prop
  | mk {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : IsComp ⟨f⟩ ⟨g⟩ ⟨f ≫ g⟩

/-- The identity of an object. -/
def id (a : M) : TotalHom M := ⟨𝟙 a⟩

/-- The composite of two 1-morphisms. -/
def comp (x y : TotalHom M) : TotalHom M := ofGraph (IsComp x y) x

/-- A composite with its ends. -/
theorem mk_comp (f : a ⟶ b) (g : b ⟶ c) : mk (f ≫ g) = (mk f).comp (mk g) :=
  (ofGraph_eq (.mk f g) (by rintro _ ⟨⟩; rfl)).symm

end TotalHom

namespace TotalIso

/-- The 2-morphism of an invertible 2-morphism. -/
def hom (x : TotalIso M) : TotalCell M := ⟨x.iso.hom⟩

/-- The inverse of an invertible 2-morphism. -/
def inv (x : TotalIso M) : TotalCell M := ⟨x.iso.inv⟩

/-- `t` is the associator of `x`, `y` and `z`. -/
inductive IsAssociator : TotalHom M → TotalHom M → TotalHom M → TotalIso M → Prop
  | mk {a b c d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : IsAssociator ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨α_ f g h⟩

/-- The left unitor. -/
def leftUnitor (x : TotalHom M) : TotalIso M := ⟨λ_ x.hom⟩

/-- The right unitor. -/
def rightUnitor (x : TotalHom M) : TotalIso M := ⟨ρ_ x.hom⟩

/-- The associator of three 1-morphisms. -/
def associator (x y z : TotalHom M) : TotalIso M := ofGraph (IsAssociator x y z) (leftUnitor x)

/-- The associator with its boundary. -/
theorem mk_associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    mk (α_ f g h) = associator (.mk f) (.mk g) (.mk h) :=
  (ofGraph_eq (.mk f g h) (by rintro _ ⟨⟩; rfl)).symm

end TotalIso

namespace TotalCell

/-- `z` is the composite of `x` and `y`. -/
inductive IsComp : TotalCell M → TotalCell M → TotalCell M → Prop
  | mk {a b : M} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) : IsComp ⟨η⟩ ⟨θ⟩ ⟨η ≫ θ⟩

/-- `z` is `y` whiskered by `x` on the left. -/
inductive IsWhiskerLeft : TotalHom M → TotalCell M → TotalCell M → Prop
  | mk {a b c : M} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : IsWhiskerLeft ⟨f⟩ ⟨η⟩ ⟨f ◁ η⟩

/-- `z` is `x` whiskered by `y` on the right. -/
inductive IsWhiskerRight : TotalCell M → TotalHom M → TotalCell M → Prop
  | mk {a b c : M} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : IsWhiskerRight ⟨η⟩ ⟨h⟩ ⟨η ▷ h⟩

/-- The identity 2-morphism. -/
def id (x : TotalHom M) : TotalCell M := ⟨𝟙 x.hom⟩

/-- The composite of two 2-morphisms. -/
def comp (x y : TotalCell M) : TotalCell M := ofGraph (IsComp x y) x

/-- A 2-morphism whiskered by a 1-morphism on the left. -/
def whiskerLeft (x : TotalHom M) (y : TotalCell M) : TotalCell M := ofGraph (IsWhiskerLeft x y) y

/-- A 2-morphism whiskered by a 1-morphism on the right. -/
def whiskerRight (x : TotalCell M) (y : TotalHom M) : TotalCell M :=
  ofGraph (IsWhiskerRight x y) x

/-- A composite with its boundary. -/
theorem mk_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) : mk (η ≫ θ) = (mk η).comp (mk θ) :=
  (ofGraph_eq (.mk η θ) (by rintro _ ⟨⟩; rfl)).symm

/-- A 2-morphism whiskered on the left, with its boundary. -/
theorem mk_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    mk (f ◁ η) = whiskerLeft (.mk f) (.mk η) :=
  (ofGraph_eq (.mk f η) (by rintro _ ⟨⟩; rfl)).symm

/-- A 2-morphism whiskered on the right, with its boundary. -/
theorem mk_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    mk (η ▷ h) = whiskerRight (.mk η) (.mk h) :=
  (ofGraph_eq (.mk η h) (by rintro _ ⟨⟩; rfl)).symm

variable (M) in
/-- The pasting operations of a bicategory, with their boundaries, are the operations on cells with
boundaries. -/
theorem mk_rules :
    (∀ a : M, TotalHom.mk (𝟙 a) = .id a) ∧
    (∀ {a b c : M} (f : a ⟶ b) (g : b ⟶ c), TotalHom.mk (f ≫ g) = .comp ⟨f⟩ ⟨g⟩) ∧
    (∀ {a b : M} (f : a ⟶ b), TotalCell.mk (𝟙 f) = .id ⟨f⟩) ∧
    (∀ {a b : M} {f g : a ⟶ b} (e : f ≅ g), TotalCell.mk e.hom = (TotalIso.mk e).hom) ∧
    (∀ {a b : M} {f g : a ⟶ b} (e : f ≅ g), TotalCell.mk e.inv = (TotalIso.mk e).inv) ∧
    (∀ {a b : M} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
      TotalCell.mk (η ≫ θ) = .comp ⟨η⟩ ⟨θ⟩) ∧
    (∀ {a b c : M} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
      TotalCell.mk (f ◁ η) = .whiskerLeft ⟨f⟩ ⟨η⟩) ∧
    (∀ {a b c : M} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
      TotalCell.mk (η ▷ h) = .whiskerRight ⟨η⟩ ⟨h⟩) ∧
    (∀ {a b : M} (f : a ⟶ b), TotalIso.mk (λ_ f) = .leftUnitor ⟨f⟩) ∧
    (∀ {a b : M} (f : a ⟶ b), TotalIso.mk (ρ_ f) = .rightUnitor ⟨f⟩) ∧
    ∀ {a b c d : M} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
      TotalIso.mk (α_ f g h) = .associator ⟨f⟩ ⟨g⟩ ⟨h⟩ :=
  ⟨fun _ => rfl, TotalHom.mk_comp, fun _ => rfl, fun _ => rfl, fun _ => rfl, mk_comp,
    mk_whiskerLeft, mk_whiskerRight, fun _ => rfl, fun _ => rfl, TotalIso.mk_associator⟩

end TotalCell

end CategoryTheory.Bicategory
