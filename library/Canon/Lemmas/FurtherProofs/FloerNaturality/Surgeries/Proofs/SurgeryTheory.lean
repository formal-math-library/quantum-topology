/-
The laws of Floer complexes of pairs of handlebodies under surgeries on one circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory

/-!
# Theories of bends with surgeries

Let one circle of a complete system of a handlebody be exchanged for a circle that crosses it once
and no other circle of the system.  For a closed manifold with a splitting this is a surgery, and
the product with a top class is the map of its two-handle.  The circle may belong to either of the
two handlebodies.  Both kinds of maps are natural for diffeomorphisms and bends, and they commute
where the circles of one handle are exchanged.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.IsCrossed`: cuts along circles that are dual to each other.
* `FurtherProofs.FloerNaturality.SurgeryTheory`.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The circles of two cuts are dual to each other, and `θ` carries the class of a loop off both
circles after the first surgery to its class after the second one. -/
structure Cut.IsCrossed (K L : Cut F) (θ : Diffeo K.base L.base) : Prop where
  isTransverse : K.curve.IsTransverse L.curve
  crossing : ∃ x, K.curve.range ∩ L.curve.range = {x}
  loops_eq {p : Path F.point F.point} {q : Path K.base.point K.base.point}
    {q' : Path L.base.point L.base.point} (hp : ∀ t, p t ∉ K.curve.range ∪ L.curve.range)
    (hq : ∀ t, q t = K.cap.toFun (p t)) (hq' : ∀ t, q' t = L.cap.toFun (p t)) :
    θ.loops (FundamentalGroup.fromPath (.mk q)) = FundamentalGroup.fromPath (.mk q')

/-- The circle of the other cut as a dual circle. -/
def Cut.IsCrossed.dual {K L : Cut F} {θ : Diffeo K.base L.base} (h : K.IsCrossed L θ) : K.Dual :=
  ⟨L.curve, L.notMem, h.isTransverse, h.crossing⟩

/-- A theory of bends with surgeries on either side. -/
structure SurgeryTheory (C : Type u) [Category.{v} C] extends BendTheory C where
  /-- One circle of the second handlebody is exchanged for a dual one. -/
  UpperSurgery {F : BasedSurface} : Pair F → Pair F → Prop
  upperSurgery_symm {F : BasedSurface} {P Q : Pair F} (h : UpperSurgery P Q) : UpperSurgery Q P
  upperSurgery_move {F F' : BasedSurface} (g : Diffeo F F') {P Q : Pair F} (h : UpperSurgery P Q) :
    UpperSurgery (move g P) (move g Q)
  upperSurgery_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : UpperSurgery P Q) : UpperSurgery (bend K e P) (bend K e Q)
  upperSurgery_sum {F : BasedSurface} (K : Cut F) {P Q : Pair K.base} (h : UpperSurgery P Q) :
    UpperSurgery (sum K P) (sum K Q)
  upperSurgery_neck {F : BasedSurface} {K : Cut F} (e : K.Dual) {P Q : Pair K.base}
    (h : UpperSurgery P Q) : UpperSurgery (sum K Q) (bend K e Q)
  /-- The map of the surgery. -/
  upperHom {F : BasedSurface} {P Q : Pair F} (h : UpperSurgery P Q) : obj P ⟶ obj Q
  upperHom_map {F F' : BasedSurface} (g : Diffeo F F') {P Q : Pair F} {P' Q' : Pair F'}
    (h : UpperSurgery P Q) (h' : UpperSurgery P' Q') (hP : move g P = P') (hQ : move g Q = Q') :
    upperHom h ≫ (map g hQ).hom = (map g hP).hom ≫ upperHom h'
  bendIso_upperHom {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : UpperSurgery P Q) : (bendIso K e P).hom ≫ upperHom (upperSurgery_bend K e h) =
      upperHom h ≫ (bendIso K e Q).hom
  right_upperHom {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : UpperSurgery P Q) : right (exchange_bend_sum K e (exchange_refl P)) ≫
      upperHom (upperSurgery_sum K h) = upperHom (upperSurgery_bend K e h) ≫
        right (exchange_bend_sum K e (exchange_refl Q))
  /-- One circle of the first handlebody is exchanged for a dual one. -/
  LowerSurgery {F : BasedSurface} : Pair F → Pair F → Prop
  lowerSurgery_symm {F : BasedSurface} {P Q : Pair F} (h : LowerSurgery P Q) : LowerSurgery Q P
  lowerSurgery_move {F F' : BasedSurface} (g : Diffeo F F') {P Q : Pair F} (h : LowerSurgery P Q) :
    LowerSurgery (move g P) (move g Q)
  lowerSurgery_bend {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : LowerSurgery P Q) : LowerSurgery (bend K e P) (bend K e Q)
  /-- The map of the surgery. -/
  lowerHom {F : BasedSurface} {P Q : Pair F} (h : LowerSurgery P Q) : obj P ⟶ obj Q
  lowerHom_map {F F' : BasedSurface} (g : Diffeo F F') {P Q : Pair F} {P' Q' : Pair F'}
    (h : LowerSurgery P Q) (h' : LowerSurgery P' Q') (hP : move g P = P') (hQ : move g Q = Q') :
    lowerHom h ≫ (map g hQ).hom = (map g hP).hom ≫ lowerHom h'
  bendIso_lowerHom {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : LowerSurgery P Q) : (bendIso K e P).hom ≫ lowerHom (lowerSurgery_bend K e h) =
      lowerHom h ≫ (bendIso K e Q).hom
  lowerSurgery_crossed {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base}
    (hθ : K.IsCrossed L θ) {P Q : Pair K.base} (h : UpperSurgery P Q) :
    LowerSurgery (bend K hθ.dual Q) (sum L (move θ Q))
  /-- The surgeries on either side commute at the circles of one handle. -/
  lowerHom_right {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ)
    (e : L.Dual) {P : Pair F} {Q : Pair K.base} (h : LowerSurgery P (bend L e (move θ Q)))
    (h' : UpperSurgery P (bend K hθ.dual Q))
    (h'' : LowerSurgery (bend K hθ.dual Q) (sum L (move θ Q))) :
    lowerHom h ≫ right (exchange_bend_sum L e (exchange_refl (move θ Q))) =
      upperHom h' ≫ lowerHom h''
  /-- The exchange of the two circles of a handle commutes with surgeries on the second handlebody
  without the handle. -/
  lowerHom_upperHom {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base}
    (hθ : K.IsCrossed L θ) {P Q : Pair K.base} (h : UpperSurgery P Q)
    (h' : LowerSurgery (bend K hθ.dual P) (sum L (move θ P)))
    (h'' : LowerSurgery (bend K hθ.dual Q) (sum L (move θ Q))) :
    lowerHom h' ≫ upperHom (upperSurgery_sum L (upperSurgery_move θ h)) =
      upperHom (upperSurgery_bend K hθ.dual h) ≫ lowerHom h''

end FurtherProofs.FloerNaturality

end
