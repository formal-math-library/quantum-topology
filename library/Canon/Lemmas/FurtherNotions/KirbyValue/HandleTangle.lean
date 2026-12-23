/-
A Kirby tangle that is moved from one foot of a 1-handle to the other.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedValue

/-!
# Tangles at the two feet of a handle

A tangle above the coupon of one foot of a 1-handle may be replaced by the tangle that is turned by
a half turn, above the coupon of the other foot; and in the same way below the coupons.

## Main definitions

* `FurtherNotions.KirbyValue.IsExtended`: an arrow is the composite of two others, in one of the two
  orders.
* `FurtherNotions.KirbyValue.sidePlug`: the coupon of a foot as an arrow.

## Main results

* `FurtherNotions.KirbyValue.exists_turned_colours`: the tensor products of the colours of both coupons
  agree.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Kirby FurtherNotions.KirbyPlug
open FurtherNotions.KirbyPlug.Enlargement

noncomputable section

namespace FurtherNotions.KirbyValue

attribute [local instance] rightRigidCategory

/-- The last arrow is composed of the other two: `x` comes after `y` for `true`, and before `y` for
`false`. -/
inductive IsExtended {C : Type*} [Category C] : Bool → Arrow C → Arrow C → Arrow C → Prop
  | after {X Y Z : C} (x : Y ⟶ Z) (y : X ⟶ Y) :
    IsExtended true (Arrow.mk x) (Arrow.mk y) (Arrow.mk (y ≫ x))
  | before {X Y Z : C} (x : X ⟶ Y) (y : Y ⟶ Z) :
    IsExtended false (Arrow.mk x) (Arrow.mk y) (Arrow.mk (x ≫ y))

variable {N : ℕ} (j : Fin N)

/-- The coupon in the foot `e` of a handle with `k` strands on one side, and `m` strands on the
upper side for `top = true`, on the lower side for `top = false`. -/
def sidePlug (top e : Bool) (k m : ℕ) : Arrow (KirbyFeet N) :=
  if top then Arrow.mk (plug j e k m) else Arrow.mk (plug j e m k)

/-- Kirby tangles above the coupons of a handle are moved through it. -/
theorem plug_comp_tensorHom (k : ℕ) {m n : ℕ} (x : KirbyTangleCat.mk m ⟶ KirbyTangleCat.mk n) :
    (plug j false k m ≫ (incl x : (KirbyPlug.strands m : KirbyFeet N) ⟶ KirbyPlug.strands n)) ⊗ₘ
      plug j true k m = plug j false k n ⊗ₘ (plug j true k n ≫
        (incl (rightAdjointMate x) : (KirbyPlug.strands n : KirbyFeet N) ⟶
          KirbyPlug.strands m)) := by
  have h := plug_exchange j (𝟙 (KirbyTangleCat.mk k)) x
  rw [rightAdjointMate_id] at h
  exact (congrArg (· ⊗ₘ plug j true k m) (Category.id_comp _).symm).trans
    (h.trans (congrArg (plug j false k n ⊗ₘ ·) (Category.id_comp _)))

/-- Kirby tangles below the coupons of a handle are moved through it. -/
theorem comp_plug_tensorHom (k : ℕ) {m n : ℕ} (x : KirbyTangleCat.mk m ⟶ KirbyTangleCat.mk n) :
    ((incl (rightAdjointMate x) : (KirbyPlug.strands n : KirbyFeet N) ⟶ KirbyPlug.strands m) ≫
      plug j false m k) ⊗ₘ plug j true m k = plug j false n k ⊗ₘ
        ((incl x : (KirbyPlug.strands m : KirbyFeet N) ⟶ KirbyPlug.strands n) ≫
          plug j true n k) := by
  have h := plug_exchange j x (𝟙 (KirbyTangleCat.mk k))
  rw [rightAdjointMate_id] at h
  exact (congrArg (fun y => ((incl (rightAdjointMate x) : (KirbyPlug.strands n : KirbyFeet N) ⟶
    KirbyPlug.strands m) ≫ y) ⊗ₘ plug j true m k) (Category.comp_id _).symm).trans
      (h.trans (congrArg (fun y => plug j false n k ⊗ₘ ((incl x : (KirbyPlug.strands m :
        KirbyFeet N) ⟶ KirbyPlug.strands n) ≫ y)) (Category.comp_id _)))

/-- The number of strands is determined by their object. -/
theorem strands_injective {m n : ℕ}
    (h : (KirbyPlug.strands m : KirbyFeet N) = KirbyPlug.strands n) : m = n :=
  congrArg (fun X : KirbyFeet N => KirbyTangleCat.ends X.base) h

variable {P Q P' Q' : Boundary (KirbyFeet N)} {T : Diagram P Q} {T' : Diagram P' Q'}

/-- **A tangle is moved from one foot of a handle to the other.** -/
theorem exists_turned_colours (top : Bool) (k : ℕ) {m n : ℕ} (h0 : T.graph.coupons = 0)
    (hX : IsColoured (KirbyPlug.strands 1) T) (h0' : T'.graph.coupons = 0)
    (hX' : IsColoured (KirbyPlug.strands 1) T') (h : T'.figure = T.figure.map halfTurn)
    (h' : T.figure = T'.figure.map halfTurn) (hP : P.IsCentred) (hQ : Q.IsCentred)
    (hP' : P'.IsCentred) (hQ' : Q'.IsCentred)
    (hm : (if top then P else Q).evalObj = KirbyPlug.strands m)
    (hn : (if top then Q else P).evalObj = KirbyPlug.strands n) :
    ∃ (Y Z : Bool → KirbyFeet N) (p q : ∀ e, Y e ⟶ Z e), p false ⊗ₘ p true = q false ⊗ₘ q true ∧
      IsExtended top (Arrow.mk (T.presentedVal (isRibbon_twistIso _ isRibbon_twist) hP hQ))
        (sidePlug j top false k m) (Arrow.mk (p false)) ∧
      sidePlug j top true k m = Arrow.mk (p true) ∧ sidePlug j top false k n = Arrow.mk (q false) ∧
      IsExtended top (Arrow.mk (T'.presentedVal (isRibbon_twistIso _ isRibbon_twist) hP' hQ'))
        (sidePlug j top true k n) (Arrow.mk (q true)) := by
  cases top
  · obtain ⟨m', n', x, hx', hx⟩ := exists_presentedVal_halfTurn h0' hX' h' hP' hQ' hP hQ
    obtain ⟨x1, x2, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hx
    obtain rfl : m = m' := strands_injective (hm.symm.trans x2)
    obtain rfl : n = n' := strands_injective (hn.symm.trans x1)
    refine ⟨fun e => KirbyPlug.strands (bif e then m else n), fun _ => KirbyPlug.strands k,
      fun e => match e with
        | false => incl (rightAdjointMate x) ≫ plug j false m _
        | true => plug j true m _,
      fun e => match e with
        | false => plug j false n _
        | true => incl x ≫ plug j true n _, comp_plug_tensorHom j _ x, ?_, rfl, rfl, ?_⟩
    · rw [hx]
      exact .before _ _
    · rw [hx']
      exact .before _ _
  · obtain ⟨m', n', x, hx, hx'⟩ := exists_presentedVal_halfTurn h0 hX h hP hQ hP' hQ'
    obtain ⟨x1, x2, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hx
    obtain rfl : m = m' := strands_injective (hm.symm.trans x1)
    obtain rfl : n = n' := strands_injective (hn.symm.trans x2)
    refine ⟨fun _ => KirbyPlug.strands k, fun e => KirbyPlug.strands (bif e then m else n),
      fun e => match e with
        | false => plug j false _ m ≫ incl x
        | true => plug j true _ m,
      fun e => match e with
        | false => plug j false _ n
        | true => plug j true _ n ≫ incl (rightAdjointMate x), plug_comp_tensorHom j _ x, ?_, rfl,
      rfl, ?_⟩
    · rw [hx]
      exact .after _ _
    · rw [hx']
      exact .after _ _

end FurtherNotions.KirbyValue

end
