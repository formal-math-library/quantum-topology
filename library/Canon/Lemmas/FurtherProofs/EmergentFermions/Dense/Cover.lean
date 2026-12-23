/-
Objects covered by 1-morphisms from given objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum

/-!
# Covers of objects

An object `X` of a bicategory is covered by given objects if its identity is a sum of composites
through identities of 1-morphisms `X ⟶ R i ⟶ X`; this only has to hold after a pseudofunctor `F`.
Then 2-morphisms out of `F X` are determined at the 1-morphisms of the cover.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectCover`: covers.
* `FurtherProofs.EmergentFermions.ObjectCover.hom_ext`: 2-morphisms that agree at the points of a
  cover agree.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]

/-- An object with finitely many 1-morphisms from given objects and back, and 2-morphisms from and
to its identity. -/
structure ObjectCover {ι : Type*} (R : ι → M) (X : M) where
  /-- The indices. -/
  index : Type
  [fintype : Fintype index]
  /-- The objects that cover `X`. -/
  obj (i : index) : ι
  /-- The 1-morphisms to `X`. -/
  point (i : index) : R (obj i) ⟶ X
  /-- The 1-morphisms back. -/
  back (i : index) : X ⟶ R (obj i)
  /-- The 2-morphisms from the identity. -/
  sec (i : index) : 𝟙 X ⟶ back i ≫ point i
  /-- The 2-morphisms to the identity. -/
  ret (i : index) : back i ≫ point i ⟶ 𝟙 X

namespace ObjectCover

variable {ι : Type*} {R : ι → M} {X : M}

instance (c : ObjectCover R X) : Fintype c.index := c.fintype

/-- The composites at the indices. -/
abbrev part (c : ObjectCover R X) (i : c.index) : 𝟙 X ⟶ 𝟙 X :=
  c.sec i ≫ c.ret i

/-- The covers of two objects give one of their pair. -/
def prod {ι' : Type*} {R' : ι' → N} {Y : N} (c : ObjectCover R X) (d : ObjectCover R' Y) :
    ObjectCover (fun p : ι × ι' => (R p.1, R' p.2)) (X, Y) where
  index := c.index × d.index
  obj i := (c.obj i.1, d.obj i.2)
  point i := c.point i.1 ×ₘ d.point i.2
  back i := c.back i.1 ×ₘ d.back i.2
  sec i := c.sec i.1 ×ₘ d.sec i.2
  ret i := c.ret i.1 ×ₘ d.ret i.2

variable (c : ObjectCover R X) [∀ a b : N, Preadditive (a ⟶ b)]

/-- The identity is the sum of the images of the composites through the objects of the cover. -/
def Splits (F : M ⥤ᵖ N) : Prop := ∑ i, F.map₂ (c.part i) = 𝟙 (F.map (𝟙 X))

variable {F : M ⥤ᵖ N} {T : N}

variable (F) in
/-- A 2-morphism at a point of a cover, carried to its object. -/
def spread (i : c.index) {g h : F.obj X ⟶ T}
    (β : F.map (c.point i) ≫ g ⟶ F.map (c.point i) ≫ h) : g ⟶ h :=
  (λ_ g).inv ≫ ((F.mapId X).inv ≫ F.map₂ (c.sec i) ≫ (F.mapComp _ _).hom) ▷ g ≫
    (α_ _ _ _).hom ≫ F.map (c.back i) ◁ β ≫ (α_ _ _ _).inv ≫
      ((F.mapComp _ _).inv ≫ F.map₂ (c.ret i) ≫ (F.mapId X).hom) ▷ h ≫ (λ_ h).hom

omit [∀ a b : N, Preadditive (a ⟶ b)] in
theorem spread_whiskerLeft (i : c.index) {g h : F.obj X ⟶ T} (u : g ⟶ h) :
    c.spread F i (F.map (c.point i) ◁ u) =
      (λ_ g).inv ≫ ((F.mapId X).inv ≫ F.map₂ (c.part i) ≫ (F.mapId X).hom) ▷ g ≫
        (λ_ g).hom ≫ u := by
  rw [spread, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

variable (k : Type w) [Field k] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]

include k in
theorem sum_spread_whiskerLeft (hc : c.Splits F) {g h : F.obj X ⟶ T} (u : g ⟶ h) :
    ∑ i, c.spread F i (F.map (c.point i) ◁ u) = u := by
  simp only [spread_whiskerLeft, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← sum_whiskerRight (k := k)]
  rw [show ∑ i, F.map₂ (c.part i) = 𝟙 _ from hc]
  simp

include k in
/-- 2-morphisms out of a value agree if they agree at the points of a cover. -/
theorem hom_ext (hc : c.Splits F) {g h : F.obj X ⟶ T} {u v : g ⟶ h}
    (huv : ∀ i, F.map (c.point i) ◁ u = F.map (c.point i) ◁ v) : u = v := by
  rw [← c.sum_spread_whiskerLeft k hc u, ← c.sum_spread_whiskerLeft k hc v]
  simp only [huv]

end ObjectCover

end FurtherProofs.EmergentFermions

end
