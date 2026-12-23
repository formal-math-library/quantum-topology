/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Contract
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Sectors

/-!
# The colours at a coupon and at an end of an arc

The value of the strands of a dressed graph is a product with a factor for every coupon and for
every end of an arc on the boundary.  It depends on the colours there only.

## Main definitions

* `FurtherTheory.GraphHQFT.StrandColours`: the colours of a strand.
* `FurtherTheory.GraphHQFT.CouponColours`: the colours at a coupon.
* `FurtherTheory.GraphHQFT.CouponColours.weight`: the factor of a coupon.

## Main results

* `FurtherTheory.GraphHQFT.Dress.value_strandVec`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C)

/-- **The colours of a strand**: in the middle of the arc and at its end `e`, and its way behind the
faces between both. -/
structure StrandColours (e : Bool) where
  /-- The colour in the middle of the arc. -/
  mid : D
  /-- The colour at the end. -/
  near : D
  /-- The way behind a face. -/
  pass (A : C) : A ⊗ F.obj (signed (e != false) mid) ⟶ F.obj (signed (e != false) near) ⊗ A

variable {n : Bool → ℕ}

/-- **The colours at a coupon.** -/
structure CouponColours (e : Port n → Bool) where
  /-- The colours of the strands. -/
  strand (p : Port n) : StrandColours F (e p)
  /-- The morphism of the coupon. -/
  hom : tensorObj (fun i => signed (e ⟨false, i⟩ != false) (strand ⟨false, i⟩).near) ⟶
    tensorObj fun i => signed (e ⟨true, i⟩ != true) (strand ⟨true, i⟩).near

variable {F}

/-- The objects at a base of a coupon, from left to right, for the objects on both sides of its
strands. -/
def baseObjects (ob : Port n → Bool → Bool → Fin 3 → C) (top : Bool) : Fin (n top + 1) → C :=
  Fin.cons (if h : 0 < n false then ob ⟨false, ⟨0, h⟩⟩ true true 1
    else if h : 0 < n true then ob ⟨true, ⟨0, h⟩⟩ true false 1
    else 𝟙_ C) fun i => ob ⟨top, i⟩ true top 1

/-- The objects next to the strands at a coupon agree in the gaps between them. -/
structure IsTight (ob : Port n → Bool → Bool → Fin 3 → C) : Prop where
  bottom : ∀ i, baseObjects ob false i.castSucc = ob ⟨false, i⟩ true true 1
  top : ∀ i, baseObjects ob true i.castSucc = ob ⟨true, i⟩ true false 1

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

theorem IsMatched.isTight {ob : Γ.Leg → Bool → Bool → Fin 3 → C} (hm : IsMatched ob)
    (c : Fin Γ.coupons) : IsTight fun p => ob ⟨c, p⟩ :=
  ⟨hm.bottom c, hm.top c⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [F.Monoidal]

variable (k) in
/-- The vector of a strand, for objects and states on its sides. -/
def StrandColours.vector {e : Bool} (a : StrandColours F e) (ρ : Bool → Bool)
    (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m : ℕ) :
      ob true true 1 ⟶ F.obj (signed (e != false) a.near) ⊗ ob true false 1 :=
  halfStrand k (fun L R => fromMiddle k F a.mid m L R e) a.pass ρ ob s

variable (k) in
/-- The vectors of the strands at a coupon. -/
def CouponColours.vector {e : Port n → Bool} (a : CouponColours F e) (ρ : Port n → Bool → Bool)
    (ob : Port n → Bool → Bool → Fin 3 → C) (s : Port n → Bool → Bool → ℕ) (m : Port n → ℕ)
    (p : Port n) : ob p true true 1 ⟶
      F.obj (signed (e p != false) (a.strand p).near) ⊗ ob p true false 1 :=
  (a.strand p).vector k (ρ p) (ob p) (s p) (m p)

variable (k) in
/-- **The factor of a coupon**, for objects and states on the sides of its strands, which are in the
states `m` in the middles of the arcs. -/
def CouponColours.weight {e : Port n → Bool} (a : CouponColours F e) (ρ : Port n → Bool → Bool)
    {ob : Port n → Bool → Bool → Fin 3 → C} (h : IsTight ob) (s : Port n → Bool → Bool → ℕ)
    (m : Port n → ℕ) : k :=
  couponWeight k F a.hom (baseObjects ob false) (baseObjects ob true)
    (fun i => eqToHom (h.bottom i) ≫ a.vector k ρ ob s m ⟨false, i⟩)
    fun i => asOutput F _ _ (a.vector k ρ ob s m ⟨true, i⟩) ≫ eqToHom (h.top i).symm

variable (k) in
/-- The factor of an end on the boundary in the state `b`. -/
def StrandColours.endWeight {e : Bool} (a : StrandColours F e) (out : Bool) (b : ℕ)
    (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m : ℕ) : k :=
  if out then StateSum.sphericalTrace k _ (a.vector k ρ ob s m ≫ covec k _ _ b)
  else StateSum.sphericalTrace k _ (vec k _ _ b ≫ asOutput F a.near e (a.vector k ρ ob s m))

namespace Dress

variable {ι : Type} {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip)

/-- The colours of the strand at an end of an arc. -/
def strand (h : Γ.Leg ⊕ ι) : StrandColours F (endOf tip h).2 :=
  ⟨d.mid _, d.near h, d.pass h⟩

/-- The colours at a coupon. -/
def coupon (c : Fin Γ.coupons) : CouponColours F fun p => (RibbonGraph.Leg.tip (Γ := Γ) ⟨c, p⟩).2 :=
  ⟨fun p => d.strand (.inl ⟨c, p⟩), d.hom c⟩

variable (ρ : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ)
  {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C} (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ)
  (hm : IsMatched fun l => ob (.inl l)) (m : Fin Γ.arcs → ℕ)

/-- **The value of the strands is a product** over the coupons and the ends on the boundary. -/
theorem value_strandVec : d.value (k := k) out b hm (d.strandVec (k := k) ρ ob s m) =
    (∏ c, (d.coupon c).weight k (fun p o => ρ (RibbonGraph.Leg.tip (Γ := Γ) ⟨c, p⟩, !o))
      (hm.isTight c) (fun p => s (.inl ⟨c, p⟩))
        fun p => m (RibbonGraph.Leg.tip (Γ := Γ) ⟨c, p⟩).1) *
    ∏ᶠ a, (d.strand (.inr a)).endWeight k (out a) (b a) (fun o => ρ (tip a, !o)) (ob (.inr a))
      (s (.inr a)) (m (tip a).1) :=
  rfl

end Dress

end FurtherTheory.GraphHQFT

end
