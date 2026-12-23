/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Colouring
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid

/-!
# Colourings with other tracks of the coupons

When the track of a coupon changes by an element of the group, this element moves the morphism of
the coupon.

## Main definitions

* `FurtherTheorems.GraphHQFT.movedHom`: a morphism between rows moved by a group element.
* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.withCouponTracks`: a colouring with other tracks of the
  coupons.
-/

open CategoryTheory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- **A morphism between rows, moved by a group element.** -/
def movedHom {ι : Type} {V : ι → C} (g : G) {r r' : List (G × ι)}
    (f : rowObj S V r ⟶ rowObj S V r') :
    rowObj S V (r.map (moveLabel g)) ⟶ rowObj S V (r'.map (moveLabel g)) :=
  (rowMoveIso S V g r).hom ≫ (S.action.F g).map f ≫ (rowMoveIso S V g r').inv

theorem map_moveLabel_ofFn {ι : Type} (g : G) {n : ℕ} (a : Fin n → G) (r : Fin n → ι) :
    (List.ofFn fun i => (a i, r i)).map (moveLabel g) = List.ofFn fun i => (g * a i, r i) :=
  List.map_ofFn

namespace CutGraph.Colouring

variable {S} {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g)
  (T : ∀ c, Path x (g (Γ.couponBase c)))

/-- The element by which another track of a coupon differs from its track. -/
def couponElem (c : Fin Γ.coupons) : G :=
  quot φ (.mk (T c)) (.mk (u.couponTrack c))

theorem couponElem_mul (c : Fin Γ.coupons) {y : X} (p : Path (g (Γ.couponBase c)) y)
    (q : Path x y) : u.couponElem T c *
      φ (FundamentalGroup.Concat.mk (((u.couponTrack c).trans p).trans q.symm)) =
        φ (FundamentalGroup.Concat.mk (((T c).trans p).trans q.symm)) :=
  (congrArg (· * _) (quot_trans φ (.mk (T c)) (.mk (u.couponTrack c)) (.mk p)).symm).trans
    (quot_mul φ ((Path.Homotopic.Quotient.mk (T c)).trans (.mk p)) _ (.mk q))

/-- **The colouring with other tracks of the coupons**, whose morphisms are moved. -/
def withCouponTracks : Γ.Colouring S φ g where
  strandTrack := u.strandTrack
  couponTrack := T
  degree := u.degree
  degree_eq := u.degree_eq
  colour := u.colour
  colour_mem := u.colour_mem
  inElem c i := u.couponElem T c * u.inElem c i
  inElem_eq c i := by
    obtain ⟨p, hp, h⟩ := u.inElem_eq c i
    exact ⟨p, hp, by rw [← h, u.couponElem_mul]⟩
  outElem c j := u.couponElem T c * u.outElem c j
  outElem_eq c j := by
    obtain ⟨y, p, q, hp, hq, h⟩ := u.outElem_eq c j
    exact ⟨y, p, q, hp, hq, by rw [← h, u.couponElem_mul]⟩
  hom c := eqToHom (congrArg (rowObj S u.colour) (map_moveLabel_ofFn _ _ _).symm) ≫
    movedHom S (u.couponElem T c) (u.hom c) ≫
      eqToHom (congrArg (rowObj S u.colour) (map_moveLabel_ofFn _ _ _))

end CutGraph.Colouring

end FurtherTheorems.GraphHQFT

end
