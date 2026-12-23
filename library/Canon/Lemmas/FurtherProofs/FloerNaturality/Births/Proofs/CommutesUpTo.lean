/-
Disjoint bends that commute up to a natural automorphism.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory

/-!
# Bends that commute up to a natural automorphism

The automorphism is natural for diffeomorphisms and for bends. When it is the identity, disjoint
bends commute.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo`.
-/

noncomputable section

open CategoryTheory Set Canon

universe u v

namespace FurtherProofs.FloerNaturality.BendTheory

open BasedSurface

variable {C : Type u} [Category.{v} C] (T : BendTheory C)

/-- Disjoint bends commute up to the natural automorphism `ε`. -/
structure CommutesUpTo (ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P) : Prop where
  map {F F' : BasedSurface} (g : Diffeo F F') {P : T.Pair F} {P' : T.Pair F'}
    (h : T.move g P = P') : ε P ≪≫ T.map g h = T.map g h ≪≫ ε P'
  bendIso {F : BasedSurface} (K : Cut F) (e : K.Dual) (P : T.Pair K.base) :
    ε P ≪≫ T.bendIso K e P = T.bendIso K e P ≪≫ ε (T.bend K e P)
  square {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual}
    {d : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (P : T.Pair L'.base) :
    T.bendIso L' d' P ≪≫ T.bendIso K e (T.bend L' d' P) ≪≫
        eqToIso (congrArg T.obj (T.bend_bend hK he he' hd P)) =
      ε P ≪≫ T.map h rfl ≪≫ T.bendIso L d (T.move h P) ≪≫
        T.bendIso K' e' (T.bend L d (T.move h P))

variable {T}

/-- When the automorphism is the identity, disjoint bends commute. -/
theorem CommutesUpTo.commutes {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}
    (h : T.CommutesUpTo ε) (hε : ∀ {F : BasedSurface} (P : T.Pair F), ε P = Iso.refl _) :
    T.Commutes := by
  intro F K K' L' L g hK e e' d d' he he' hd P
  rw [h.square hK he he' hd P, hε, Iso.refl_trans]

end FurtherProofs.FloerNaturality.BendTheory

end
