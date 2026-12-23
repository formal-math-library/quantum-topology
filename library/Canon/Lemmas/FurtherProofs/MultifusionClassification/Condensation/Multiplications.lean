/-
Multiplications on strict 2-functors and the 1-morphisms that commute with them.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Multiplications on a strict 2-functor

Let `L` be a strict 2-functor from a linear 2-category to itself with a transformation `one` from
the identity, such that whiskering with `one` is faithful.  Maps `mul s : L (L s) ⟶ L s` of which
`one` is a left unit commute in at most one way with a 1-morphism `L s ⟶ L t` such that the
commutation is compatible with the units.  These commutations compose, and they are the associative
ones.

## Main definitions

* `Cells.IsHom f g x`: the element `x` of the universal monoid is a 2-morphism from `f` to `g`.
* `Multiplication L`: the maps `one` and `mul`.
* `Multiplication.HasDefect g x d`: the commutation `x` of `g` is compatible with the units up to
  `d`.
* `Multiplication.IsUnital g x`: it is compatible with the units.

## Main results

* `Multiplication.natural_iff`: commutations are natural for the 2-morphisms that respect defects.
* `Multiplication.IsUnital.unique`: unital commutations are unique.
* `Multiplication.isUnital_iff`: a commutation is unital if and only if it is associative.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

namespace Cells

variable {B : Type*} [Bicategory B] {a b c : B}

/-- The element `x` is that of a 2-morphism from `f` to `g`. -/
def IsHom (f g : a ⟶ b) (x : Cells B) : Prop := ∃ θ : f ⟶ g, cell θ = x

variable {f g h : a ⟶ b} {x y : Cells B}

theorem isHom_cell (θ : f ⟶ g) : IsHom f g (cell θ) := ⟨θ, rfl⟩

theorem IsHom.mul (hx : IsHom f g x) (hy : IsHom g h y) : IsHom f h (x * y) := by
  obtain ⟨θ, rfl⟩ := hx
  obtain ⟨κ, rfl⟩ := hy
  exact ⟨θ ≫ κ, cell_comp θ κ⟩

theorem IsHom.left {f g : b ⟶ c} (hx : IsHom f g x) (p : a ⟶ b) :
    IsHom (p ≫ f) (p ≫ g) (left p x) := by
  obtain ⟨θ, rfl⟩ := hx
  exact ⟨p ◁ θ, (left_cell p θ).symm⟩

theorem IsHom.right (hx : IsHom f g x) (p : b ⟶ c) : IsHom (f ≫ p) (g ≫ p) (right p x) := by
  obtain ⟨θ, rfl⟩ := hx
  exact ⟨θ ▷ p, (right_cell p θ).symm⟩

/-- The ends of a 2-morphism may be renamed. -/
theorem IsHom.congr {f' g' : a ⟶ b} (hx : IsHom f g x) (hf : f = f') (hg : g = g') :
    IsHom f' g' x := by
  subst hf hg
  exact hx

/-- Elements of parallel 2-morphisms that agree after a faithful whiskering are equal. -/
theorem IsHom.eq_of_left {f g : b ⟶ c} {p : a ⟶ b}
    (hp : ∀ θ κ : f ⟶ g, p ◁ θ = p ◁ κ → θ = κ) (hx : IsHom f g x) (hy : IsHom f g y)
    (h : Cells.left p x = Cells.left p y) : x = y := by
  obtain ⟨θ, rfl⟩ := hx
  obtain ⟨κ, rfl⟩ := hy
  rw [left_cell, left_cell] at h
  rw [hp θ κ (cell_injective h)]

end Cells

namespace MultifusionClassification

open Cells (left right mapFun left_comp_apply right_comp_apply left_right_apply IsHom)
open CoherentSections (isUnit_cell)

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {F : B → B}

/-- A strict 2-functor `L` with a transformation `one` from the identity, and maps from `L (L s)` to
`L s` of which it is a left unit. -/
structure Multiplication (L : LinearTwoFun B B F) where
  /-- The values of the transformation. -/
  one (s : B) : s ⟶ F s
  /-- It is natural up to isomorphisms. -/
  swap {s t : B} (g : s ⟶ t) : one s ≫ (L.map s t).obj g ≅ g ≫ one t
  /-- These are natural. -/
  swap_natural {s t : B} {g g' : s ⟶ t} (η : g ⟶ g') :
    left (one s) (mapFun L (Cells.cell η)) * Cells.cell (swap g').hom =
      Cells.cell (swap g).hom * right (one t) (Cells.cell η)
  /-- They compose. -/
  swap_comp {s t r : B} (g : s ⟶ t) (h : t ⟶ r) : Cells.cell (swap (g ≫ h)).hom =
    right ((L.map t r).obj h) (Cells.cell (swap g).hom) * left g (Cells.cell (swap h).hom)
  /-- Whiskering with the values is faithful. -/
  faithful {s t : B} {g h : F s ⟶ t} (θ κ : g ⟶ h) : one s ◁ θ = one s ◁ κ → θ = κ
  /-- The maps. -/
  mul (s : B) : F (F s) ⟶ F s
  /-- The transformation is a left unit. -/
  unit (s : B) : one (F s) ≫ mul s ≅ 𝟙 (F s)

namespace Multiplication

theorem reassoc {G : Type*} [Semigroup G] {x y z : G} (e : x * y = z) (w : G) :
    x * (y * w) = z * w := by
  rw [← mul_assoc, e]

variable {L : LinearTwoFun B B F} (M : Multiplication L) {s t : B} {g : F s ⟶ F t}

/-- The defect `d` of a commutation `x` of a 1-morphism with the maps, in words: the commutation is
compatible with the units up to `d`. -/
def HasDefect (g : F s ⟶ F t) (x d : Cells B) : Prop :=
  left (M.one (F s)) x * right (M.mul t) (Cells.cell (M.swap g).hom) *
    left g (Cells.cell (M.unit t).hom) = right g (Cells.cell (M.unit s).hom) * d

/-- A commutation of a 1-morphism with the maps, in words, is compatible with the units. -/
abbrev IsUnital (g : F s ⟶ F t) (x : Cells B) : Prop := M.HasDefect g x 1

/-- The ends of a commutation of a 1-morphism with the maps. -/
abbrev IsSquare (g : F s ⟶ F t) (x : Cells B) : Prop :=
  IsHom (M.mul s ≫ g) ((L.map _ _).obj g ≫ M.mul t) x

/-- The isomorphism by which commutations are compared. -/
theorem isUnit_compare (g : F s ⟶ F t) : IsUnit (right (M.mul t) (Cells.cell (M.swap g).hom) *
    left g (Cells.cell (M.unit t).hom)) :=
  ((isUnit_cell (M.swap g)).map (right (M.mul t))).mul ((isUnit_cell (M.unit t)).map (left g))

variable {M} {x y d e : Cells B} {r : B} {h : F t ⟶ F r} {g' : F s ⟶ F t}

/-- The ends of a composite. -/
theorem IsSquare.comp (hx : M.IsSquare g x) (hy : M.IsSquare h y) :
    M.IsSquare (g ≫ h) (right h x * left ((L.map _ _).obj g) y) :=
  ((hx.right h).congr (Strict.assoc _ _ _) (Strict.assoc _ _ _)).mul ((hy.left _).congr rfl
    ((Strict.assoc _ _ _).symm.trans (congrArg (· ≫ M.mul r) (L.map_comp g h).symm)))

/-- The defect of a composite. -/
theorem HasDefect.comp (hx : M.HasDefect g x d) (hy : M.HasDefect h y e) (hy' : M.IsSquare h y) :
    M.HasDefect (g ≫ h) (right h x * left ((L.map _ _).obj g) y) (right h d * left g e) := by
  obtain ⟨y, rfl⟩ := hy'
  have h₁ := Cells.exchange (M.swap g).hom y
  have h₂ := congrArg (left g) hy
  have h₃ := congrArg (right h) hx
  simp only [HasDefect, M.swap_comp, left_comp_apply, right_comp_apply, map_mul, left_right_apply,
    mul_assoc] at h₁ h₂ h₃ ⊢
  rw [reassoc h₁]
  simp only [mul_assoc]
  rw [h₂, ← mul_assoc (right h _) (right h _), ← mul_assoc, ← mul_assoc, mul_assoc (right h _), h₃]

/-- **Commutations are natural** for the 2-morphisms that respect their defects. -/
theorem natural_iff (hx : M.HasDefect g x d) (hx' : M.IsSquare g x) (hy : M.HasDefect g' y e)
    (hy' : M.IsSquare g' y) (κ : g ⟶ g') : left (M.mul s) (Cells.cell κ) * y =
      x * right (M.mul t) (mapFun L (Cells.cell κ)) ↔ Cells.cell κ * e = d * Cells.cell κ := by
  have h₁ := Cells.exchange (M.unit s).hom κ
  have h₂ := congrArg (right (M.mul t)) (M.swap_natural κ)
  have h₃ := Cells.exchange κ (M.unit t).hom
  have h₄ : left (M.one (F s)) (left (M.mul s) (Cells.cell κ) * y) *
      (right (M.mul t) (Cells.cell (M.swap g').hom) * left g' (Cells.cell (M.unit t).hom)) =
        right g (Cells.cell (M.unit s).hom) * (Cells.cell κ * e) := by
    simp only [HasDefect, left_comp_apply, map_mul, mul_assoc, Cells.left_id_cell] at hy h₁ ⊢
    rw [hy, reassoc h₁, mul_assoc]
  have h₅ : left (M.one (F s)) (x * right (M.mul t) (mapFun L (Cells.cell κ))) *
      (right (M.mul t) (Cells.cell (M.swap g').hom) * left g' (Cells.cell (M.unit t).hom)) =
        right g (Cells.cell (M.unit s).hom) * (d * Cells.cell κ) := by
    simp only [HasDefect, right_comp_apply, map_mul, left_right_apply, mul_assoc,
      Cells.right_id_cell] at hx h₂ h₃ ⊢
    rw [reassoc h₂, mul_assoc, ← h₃, ← mul_assoc (right g _), ← hx]
    simp only [mul_assoc]
  refine ⟨fun h => ((isUnit_cell (M.unit s)).map (right g)).mul_left_cancel ?_, fun h =>
    (((Cells.isHom_cell κ).left (M.mul s)).mul hy').eq_of_left M.faithful
      (hx'.mul ((Cells.isHom_cell ((L.map _ _).map κ)).right (M.mul t)))
        ((M.isUnit_compare g').mul_right_cancel ?_)⟩
  · rw [← h₄, ← h₅, h]
  · rw [h₄, h, ← h₅]

namespace IsUnital

/-- Unital commutations are natural. -/
theorem natural (hx : M.IsUnital g x) (hx' : M.IsSquare g x) (hy : M.IsUnital g' y)
    (hy' : M.IsSquare g' y) (κ : g ⟶ g') :
    left (M.mul s) (Cells.cell κ) * y = x * right (M.mul t) (mapFun L (Cells.cell κ)) :=
  (natural_iff hx hx' hy hy' κ).2 (by rw [mul_one, one_mul])

/-- **Unital commutations are unique.** -/
theorem unique (hx : M.IsUnital g x) (hx' : M.IsSquare g x) (hy : M.IsUnital g y)
    (hy' : M.IsSquare g y) : x = y := by
  have h := natural hx hx' hy hy' (𝟙 g)
  rw [Cells.cell_id, map_one, map_one, map_one, one_mul, mul_one] at h
  exact h.symm

/-- The composite of two unital commutations. -/
theorem comp (hx : M.IsUnital g x) (hy : M.IsUnital h y) (hy' : M.IsSquare h y) :
    M.IsUnital (g ≫ h) (right h x * left ((L.map _ _).obj g) y) := by
  have h := HasDefect.comp hx hy hy'
  rwa [map_one, map_one, mul_one] at h

end IsUnital

/-- Every commutation has a defect. -/
theorem exists_defect (hx : M.IsSquare g x) : ∃ δ : g ⟶ g, M.HasDefect g x (Cells.cell δ) := by
  have e : Cells.cell (M.unit s).hom * Cells.cell (M.unit s).inv = 1 := by
    rw [← Cells.cell_comp, Iso.hom_inv_id, Cells.cell_id]
  obtain ⟨δ, hδ⟩ := ((((Cells.isHom_cell (M.unit s).inv).right g).congr (Strict.id_comp g)
    (Strict.assoc _ _ _)).mul ((hx.left (M.one (F s))).congr rfl (Strict.assoc _ _ _).symm)).mul
      ((((Cells.isHom_cell (M.swap g).hom).right (M.mul t)).congr rfl (Strict.assoc _ _ _)).mul
        (((Cells.isHom_cell (M.unit t).hom).left g).congr rfl (Strict.comp_id g)))
  refine ⟨δ, ?_⟩
  rw [HasDefect, hδ, mul_assoc, ← mul_assoc (right g _), ← mul_assoc (right g _), ← map_mul, e,
    map_one, one_mul]

/-- **A commutation is associative if and only if it is unital.** -/
theorem isUnital_iff (ν : M.mul s ≫ g ≅ (L.map _ _).obj g ≫ M.mul t) {a a' c : Cells B}
    (ha : M.IsUnital (M.mul s) a) (ha' : M.IsUnital (M.mul t) a')
    (hc : M.IsUnital ((L.map _ _).obj g) c) (hs : M.IsSquare (M.mul s) a)
    (hs' : M.IsSquare (M.mul t) a') (hs'' : M.IsSquare ((L.map _ _).obj g) c) :
    M.IsUnital g (Cells.cell ν.hom) ↔ left (M.mul (F s)) (Cells.cell ν.hom) *
        (right (M.mul t) c * left ((L.map _ _).obj ((L.map _ _).obj g)) a') =
      right g a * (left ((L.map _ _).obj (M.mul s)) (Cells.cell ν.hom) *
        right (M.mul t) (mapFun L (Cells.cell ν.hom))) := by
  obtain ⟨δ, hδ⟩ := M.exists_defect (Cells.isHom_cell ν.hom)
  have h₁ := natural_iff (HasDefect.comp ha hδ (Cells.isHom_cell ν.hom)) (IsSquare.comp hs ⟨_, rfl⟩)
    (IsUnital.comp hc ha' hs') (IsSquare.comp hs'' hs') ν.hom
  have h₃ := Cells.exchange (M.unit s).hom δ
  rw [map_one, one_mul, mul_one, mul_assoc] at h₁
  rw [h₁]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₂ := ((isUnit_cell (M.unit s)).map (right g)).mul_left_cancel (hδ.symm.trans h)
    rw [h₂, map_one, one_mul]
  · have h₂ : left (M.mul s) (Cells.cell δ) = 1 :=
      (isUnit_cell ν).mul_right_cancel (h.symm.trans (one_mul _).symm)
    rw [left_comp_apply, h₂, map_one, one_mul, Cells.left_id_cell] at h₃
    rw [IsUnital, HasDefect, hδ, ← h₃, mul_one]

end Multiplication

end MultifusionClassification

end FurtherProofs
