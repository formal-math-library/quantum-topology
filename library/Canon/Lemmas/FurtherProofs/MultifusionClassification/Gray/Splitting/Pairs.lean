/-
Pairs of splittings of separable monads.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Hom
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Pairs of splittings

A pair of separable monads is a separable monad in the product of two bicategories.

* `FurtherProofs.GrayCategories.pairs`: pairs of cells.
* `FurtherProofs.GrayCategories.Splitting.pair`,
  `FurtherProofs.GrayCategories.Splitting.Hom.pair`,
  `FurtherProofs.GrayCategories.Splitting.Hom.pairMap`: pairs of splittings, of 1-morphisms and of
  2-morphisms.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace FurtherProofs.GrayCategories

section

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- Pairs of cells, as cells of the product of two bicategories. -/
def pairs (S : Cells B) (T : Cells C) : Cells (B × C) :=
  {c | (⟨c.src.1, c.tgt.1, c.dom.1, c.cod.1, c.hom.1⟩ : TotalCell B) ∈ S ∧
    (⟨c.src.2, c.tgt.2, c.dom.2, c.cod.2, c.hom.2⟩ : TotalCell C) ∈ T}

/-- The cell of a pair of 2-morphisms. -/
theorem cell_pair {x y : B × C} {f g : x ⟶ y} (θ : f ⟶ g) :
    cell θ = pairs (cell θ.1) (cell θ.2) := by
  obtain ⟨x, x'⟩ := x
  obtain ⟨y, y'⟩ := y
  obtain ⟨f, f'⟩ := f
  obtain ⟨g, g'⟩ := g
  obtain ⟨θ, θ'⟩ := θ
  ext c
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨p, p'⟩, ⟨q, q'⟩, ⟨s, s'⟩⟩ := c
    rintro ⟨h, h'⟩
    cases h
    cases h'
    rfl

/-- Vertical products of pairs. -/
theorem pairs_vert (S S' : Cells B) (T T' : Cells C) :
    pairs S T ++ pairs S' T' = pairs (S ++ S') (T ++ T') := by
  ext c
  constructor
  · rintro ⟨θ, κ, hθ, hκ⟩
    exact ⟨⟨θ.1, κ.1, hθ.1, hκ.1⟩, ⟨θ.2, κ.2, hθ.2, hκ.2⟩⟩
  · obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨p, p'⟩, ⟨q, q'⟩, ⟨s, s'⟩⟩ := c
    rintro ⟨h, h'⟩
    generalize hd : (⟨a, b, p, q, s⟩ : TotalCell B) = d at h
    generalize hd' : (⟨a', b', p', q', s'⟩ : TotalCell C) = d' at h'
    obtain ⟨θ, κ, hθ, hκ⟩ := h
    obtain ⟨θ', κ', hθ', hκ'⟩ := h'
    cases hd
    cases hd'
    exact VertComp.mk (B := B × C) (x := (a, a')) (y := (b, b')) (f := (p, p')) (g := (_, _))
      (h := (q, q')) (θ, θ') (κ, κ') ⟨hθ, hθ'⟩ ⟨hκ, hκ'⟩

/-- Horizontal products of pairs. -/
theorem pairs_horiz (S S' : Cells B) (T T' : Cells C) :
    pairs S T * pairs S' T' = pairs (S * S') (T * T') := by
  ext c
  constructor
  · rintro ⟨θ, κ, hθ, hκ⟩
    exact ⟨⟨θ.1, κ.1, hθ.1, hκ.1⟩, ⟨θ.2, κ.2, hθ.2, hκ.2⟩⟩
  · obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨p, p'⟩, ⟨q, q'⟩, ⟨s, s'⟩⟩ := c
    rintro ⟨h, h'⟩
    generalize hd : (⟨a, b, p, q, s⟩ : TotalCell B) = d at h
    generalize hd' : (⟨a', b', p', q', s'⟩ : TotalCell C) = d' at h'
    obtain ⟨θ, κ, hθ, hκ⟩ := h
    obtain ⟨θ', κ', hθ', hκ'⟩ := h'
    cases hd
    cases hd'
    exact HorizComp.mk (B := B × C) (x := (a, a')) (y := (_, _)) (z := (b, b')) (f := (_, _))
      (f' := (_, _)) (g := (_, _)) (g' := (_, _)) (θ, θ') (κ, κ') ⟨hθ, hθ'⟩ ⟨hκ, hκ'⟩

end

namespace Splitting

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- A pair of splittings, as a splitting of the product. -/
abbrev pair (P : Splitting B) (Q : Splitting C) : Splitting (B × C) where
  obj := (P.obj, Q.obj)
  one := (P.one, Q.one)
  one_eq := Prod.ext P.one_eq Q.one_eq
  fn := (P.fn, Q.fn)
  sq := (P.sq, Q.sq)
  sq_eq := Prod.ext P.sq_eq Q.sq_eq
  unit := (P.unit, Q.unit)
  mul := (P.mul, Q.mul)
  unit_mul := by
    simp only [cell_pair, pairs_vert, pairs_horiz]
    exact congrArg₂ pairs P.unit_mul Q.unit_mul
  mul_unit := by
    simp only [cell_pair, pairs_vert, pairs_horiz]
    exact congrArg₂ pairs P.mul_unit Q.mul_unit
  mul_mul := by
    simp only [cell_pair, pairs_vert, pairs_horiz]
    exact congrArg₂ pairs P.mul_mul Q.mul_mul
  separable := by
    obtain ⟨s, h₁, h₂, h₃⟩ := P.separable
    obtain ⟨t, h₁', h₂', h₃'⟩ := Q.separable
    refine ⟨(s, t), ?_, ?_, ?_⟩ <;> simp only [cell_pair, pairs_vert, pairs_horiz]
    exacts [congrArg₂ pairs h₁ h₁', congrArg₂ pairs h₂ h₂', congrArg₂ pairs h₃ h₃']

variable {P P' P'' : Splitting B} {Q Q' Q'' : Splitting C}

/-- Pairs of maps of free right modules. -/
theorem IsRightLinear.pair {a : B} {b : C} {p q p' q' : a ⟶ P.obj} {t : p' ⟶ q'}
    {u v u' v' : b ⟶ Q.obj} {s : u' ⟶ v'} (h : P.IsRightLinear p q t)
    (h' : Q.IsRightLinear u v s) :
    (pair P Q).IsRightLinear (a := (a, b)) (p, u) (q, v) (p' := (p', u')) (q' := (q', v'))
      (t, s) := by
  simp only [IsRightLinear, cell_pair, pairs_vert, pairs_horiz]
  exact congrArg₂ pairs h h'

/-- Pairs of maps of free left modules. -/
theorem IsLeftLinear.pair {a : B} {b : C} {p q p' q' : P.obj ⟶ a} {t : p' ⟶ q'}
    {u v u' v' : Q.obj ⟶ b} {s : u' ⟶ v'} (h : P.IsLeftLinear p q t)
    (h' : Q.IsLeftLinear u v s) :
    (pair P Q).IsLeftLinear (z := (a, b)) (p, u) (q, v) (u' := (p', u')) (v' := (q', v'))
      (t, s) := by
  simp only [IsLeftLinear, cell_pair, pairs_vert, pairs_horiz]
  exact congrArg₂ pairs h h'

variable [Strict B] [Strict C]

namespace Hom

/-- The isomorphism of a pair. -/
abbrev pairIso (F : Hom P P') (G : Hom Q Q') :
    ((F.lft, G.lft) : (P.obj, Q.obj) ⟶ (P'.obj, Q'.obj)) ≅ (F.car, G.car) :=
  Iso.prod F.iso G.iso

/-- A pair of 1-morphisms between splittings. -/
abbrev pair (F : Hom P P') (G : Hom Q Q') : Hom (pair P Q) (pair P' Q') where
  head := (F.head, G.head)
  tail := (F.tail, G.tail)
  car := (F.car, G.car)
  car_eq := Prod.ext F.car_eq G.car_eq
  lft := (F.lft, G.lft)
  lft_eq := Prod.ext F.lft_eq G.lft_eq
  iso := pairIso F G
  comm := by
    have h₁ := F.comm
    have h₂ := G.comm
    rw [IsLeftLinear, cell_rightAction] at h₁ h₂ ⊢
    simp only [cell_pair, pairs_vert, pairs_horiz]
    exact congrArg₂ pairs h₁ h₂

variable {F F' F'' : Hom P P'} {G G' G'' : Hom Q Q'}

/-- A pair of 2-morphisms. -/
def pairMap (θ : F ⟶ F') (κ : G ⟶ G') : pair F G ⟶ pair F' G' :=
  ⟨(θ.1, κ.1), θ.2.1.pair κ.2.1, θ.2.2.pair κ.2.2⟩

/-- Pairs respect composition. -/
theorem pair_comp (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'') :
    (pair F G).comp (pair F' G') = pair (F.comp F') (G.comp G') :=
  ext_cell rfl rfl (by
    rw [cell_compIso_hom]
    simp only [cell_pair, pairs_vert, pairs_horiz]
    exact congrArg₂ pairs (cell_compIso_hom F F').symm (cell_compIso_hom G G').symm)

/-- Pairs respect composition with a 1-morphism on the right. -/
theorem cell_pair_whiskerRight {F₁ : Hom P' P''} {G₁ : Hom Q' Q''} (θ : F ⟶ F') (κ : G ⟶ G') :
    cell (whiskerRight (pairMap θ κ) (pair F₁ G₁)).1 =
      cell (pairMap (whiskerRight θ F₁) (whiskerRight κ G₁)).1 := by
  rw [whiskerRight_cell]
  simp only [cell_pair, pairs_vert, pairs_horiz]
  exact congrArg₂ pairs (whiskerRight_cell θ F₁).symm (whiskerRight_cell κ G₁).symm

end Hom

end Splitting

end FurtherProofs.GrayCategories
