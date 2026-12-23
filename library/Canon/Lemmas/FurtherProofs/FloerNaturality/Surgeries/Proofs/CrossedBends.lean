/-
Bends along the two circles of a crossed pair and the surgeries that exchange them.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Arrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryTheory

/-!
# Bends at crossed circles

A surgery on the second handlebody becomes one on the first handlebody when a handle is added whose
circle crosses the circle of the surgery.

## Main definitions

* `FurtherProofs.FloerNaturality.SurgeryTheory.ComparesBirths`: endomorphisms that compare the
  births on either side.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.BirthsAgree.bendIso_eq`: bends see only the class of
  the dual circle.
* `FurtherProofs.FloerNaturality.SurgeryTheory.ComparesBirths.bendIso_lowerHom_of_isCrossed`: the
  two surgeries.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {C : Type u} [Category.{v} C] {F : BasedSurface}

/-- The product that exchanges the dual circle of a bend for the circle is a monomorphism. -/
theorem BendTheory.mono_right (T : BendTheory C) (K : Cut F) (e : K.Dual) (P : T.Pair K.base) :
    Mono (T.right (T.exchange_bend_sum K e (T.exchange_refl P))) := by
  have h : T.right (T.exchange_bend_sum K e (T.exchange_refl P)) =
      (T.bendIso K e P).inv ≫ T.birth K e P := by simp [BendTheory.birth]
  rw [h]
  infer_instance

/-- **Bends see only the class of the dual circle** in the second handlebody. -/
theorem BendTheory.BirthsAgree.bendIso_eq {T : BendTheory C} (hB : T.BirthsAgree) {K : Cut F}
    {e e' : K.Dual} {P : T.Pair K.base} (h : e.Near (T.upper P) e')
    (hP : T.bend K e P = T.bend K e' P) :
    (T.bendIso K e P).hom ≫ eqToHom (congrArg T.obj hP) = (T.bendIso K e' P).hom := by
  have := T.mono_right K e' P
  rw [← cancel_mono (T.right (T.exchange_bend_sum K e' (T.exchange_refl P))), Category.assoc,
    ← BendTheory.right_eqToHom (T.exchange_bend_sum K e (T.exchange_refl P)) _ hP rfl, eqToHom_refl,
    Category.comp_id]
  exact hB K e e' P h

namespace SurgeryTheory

variable (T : SurgeryTheory C)

/-- Births are natural for surgeries on the second handlebody. -/
theorem birth_upperHom (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : T.UpperSurgery P Q) :
    T.birth K e P ≫ T.upperHom (T.upperSurgery_sum K h) = T.upperHom h ≫ T.birth K e Q := by
  rw [BendTheory.birth, Category.assoc, T.right_upperHom K e h, ← Category.assoc,
    T.bendIso_upperHom, Category.assoc]
  rfl

/-- The maps of surgeries on the second handlebody are carried along equalities of pairs. -/
theorem upperHom_eqToHom {P Q Q' : T.Pair F} (h : T.UpperSurgery P Q) (h' : T.UpperSurgery P Q')
    (hQ : Q = Q') : T.upperHom h ≫ eqToHom (congrArg T.obj hQ) = T.upperHom h' := by
  subst hQ
  simp

/-- The endomorphisms `τ` commute with diffeomorphisms and with surgeries on the second handlebody,
and they make births into those on the side of the first handlebody. -/
structure ComparesBirths (τ : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ⟶ T.obj P) : Prop where
  comp_map {F F' : BasedSurface} (g : Diffeo F F') {P Q : T.Pair F} {Q' : T.Pair F'}
    (h : T.UpperSurgery P Q) (hQ : T.move g Q = Q') :
    τ Q ≫ (T.map g hQ).hom = (T.map g hQ).hom ≫ τ Q'
  comp_upperHom {F : BasedSurface} {P Q : T.Pair F} (h : T.UpperSurgery P Q) :
    τ P ≫ T.upperHom h = T.upperHom h ≫ τ Q
  bendIso_lowerHom {F : BasedSurface} {K L : Cut F} {θ : Diffeo K.base L.base}
    (hθ : K.IsCrossed L θ) {e : L.Dual} (he : e.curve.range = K.curve.range) {P Q : T.Pair K.base}
    (h : T.UpperSurgery P Q) (l : T.LowerSurgery (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))) :
    (T.bendIso K hθ.dual Q).hom ≫ T.lowerHom l =
      τ Q ≫ (T.map θ rfl).hom ≫ T.birth L e (T.move θ Q)

variable {T} {K L : Cut F} {θ : Diffeo K.base L.base}
  {τ : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ⟶ T.obj P}

/-- **Surgeries at crossed circles.** A surgery on the second handlebody, followed by a handle along
one of two crossed circles, is a handle along the other one, followed by the surgery on the first
handlebody that exchanges the two circles, up to the endomorphism that compares births. -/
theorem ComparesBirths.bendIso_lowerHom_of_isCrossed (hτ : T.ComparesBirths τ) (hB : T.BirthsAgree)
    (hθ : K.IsCrossed L θ) {P Q : T.Pair K.base} (h : T.UpperSurgery P Q) {e : K.Dual}
    {d p : L.Dual} (hd : d.curve.range = K.curve.range)
    (hQ : T.bend K e Q = T.bend K hθ.dual Q) (heQ : e.Near (T.upper Q) hθ.dual)
    (hdP : d.Near (T.upper (T.move θ P)) p)
    (l : T.LowerSurgery (T.bend K e P) (T.bend L p (T.move θ Q))) :
    (T.bendIso K e P).hom ≫ T.lowerHom l =
      T.upperHom h ≫ τ Q ≫ (T.map θ rfl).hom ≫ (T.bendIso L p (T.move θ Q)).hom := by
  have := T.mono_right L p (T.move θ Q)
  have h' : T.UpperSurgery (T.bend K e P) (T.bend K hθ.dual Q) := hQ ▸ T.upperSurgery_bend K e h
  have e₁ : (T.bendIso K e P).hom ≫ T.upperHom h' = T.upperHom h ≫ (T.bendIso K hθ.dual Q).hom := by
    rw [← T.upperHom_eqToHom (T.upperSurgery_bend K e h) h' hQ, ← Category.assoc,
      T.bendIso_upperHom, Category.assoc, hB.bendIso_eq heQ hQ]
  have e₂ := T.upperHom_map θ h (T.upperSurgery_move θ h) rfl rfl
  have e₃ : T.upperHom (T.upperSurgery_move θ h) ≫ T.birth L d (T.move θ Q) =
      T.upperHom (T.upperSurgery_move θ h) ≫ T.birth L p (T.move θ Q) := by
    rw [← T.birth_upperHom, ← T.birth_upperHom, hB L d p _ hdP]
  rw [← cancel_mono (T.right (T.exchange_bend_sum L p (T.exchange_refl (T.move θ Q)))),
    Category.assoc, T.lowerHom_right hθ p l h' (T.lowerSurgery_crossed hθ h), ← Category.assoc, e₁,
    Category.assoc, hτ.bendIso_lowerHom hθ hd h, ← reassoc_of% hτ.comp_upperHom h,
    reassoc_of% e₂, e₃, ← reassoc_of% e₂, reassoc_of% hτ.comp_upperHom h]
  simp only [BendTheory.birth, Category.assoc]

end SurgeryTheory

end FurtherProofs.FloerNaturality

end
