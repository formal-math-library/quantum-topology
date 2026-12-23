/-
Bends along dual circles that are exchanged by half a turn.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BentArrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CommutesUpTo

/-!
# Half turns of two handles

Two handles are attached to a surface along one annulus. Half a turn of the annulus exchanges the
two feet of each handle, and it is isotopic to the identity. It exchanges the two dual circles of a
handle that run round the annulus on either side. When disjoint bends commute, up to a natural
automorphism, both dual circles give the same bend.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.birth_eq_of_halfTurn`.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {F₀ F F' : BasedSurface}
  {P : T.Pair F₀}

namespace Arrow

/-- An automorphism of every object after the morphism. -/
def twist (ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P) (x : T.Arrow P F) :
    T.Arrow P F :=
  x.act fun _ => ε

/-- A morphism before an automorphism of every object. -/
theorem pre_twist (a : T.obj P ⟶ T.obj P)
    (ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P) (x : T.Arrow P F) :
    (x.pre a).twist ε = (x.twist ε).pre a :=
  pre_act a _ x

/-- Equal bends give equal births. -/
theorem birth_eq_of_bend_eq {K : Cut F} {e e' : K.Dual} {Q : T.Pair K.base}
    (h : (refl Q).bend K e = (refl Q).bend K e') :
    T.birth K e Q = T.birth K e' Q := by
  obtain ⟨h1, h2⟩ := exists_comp_eqToHom h
  have h3 := right_eqToHom (T.exchange_bend_sum K e (T.exchange_refl Q))
    (T.exchange_bend_sum K e' (T.exchange_refl Q)) h1 rfl
  rw [eqToHom_refl, Category.comp_id] at h3
  have h4 : (T.bendIso K e Q).hom ≫ eqToHom (congrArg T.obj h1) = (T.bendIso K e' Q).hom := by
    simpa [bend, refl] using h2
  rw [birth, birth, h3, ← Category.assoc]
  exact congrArg (· ≫ T.right (T.exchange_bend_sum K e' (T.exchange_refl Q))) h4

end Arrow

open Arrow

variable {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

namespace CommutesUpTo

variable (hT : T.CommutesUpTo ε)
include hT

/-- The automorphism commutes with diffeomorphisms. -/
theorem twist_move (g : Diffeo F F') (x : T.Arrow P F) :
    (x.twist ε).move g = (x.move g).twist ε := by
  have h := congrArg Iso.hom (hT.map g (P := x.pair) rfl)
  rw [Iso.trans_hom, Iso.trans_hom] at h
  simp [twist, act, move, h]

/-- The automorphism commutes with bends. -/
theorem twist_bend (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base) :
    (x.twist ε).bend K e = (x.bend K e).twist ε := by
  have h := congrArg Iso.hom (hT.bendIso K e x.pair)
  rw [Iso.trans_hom, Iso.trans_hom] at h
  simp [twist, act, bend, h]

/-- **Disjoint bends commute** up to the automorphism. -/
theorem bend_bend {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base} {h : Diffeo L'.base L.base}
    (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual} {d : L.Dual} {d' : L'.Dual}
    (he : e.IsCarried d) (he' : e'.IsCarried d') (hd : Disjoint e.curve.range e'.curve.range)
    (x : T.Arrow P L'.base) :
    (x.bend L' d').bend K e = (((x.twist ε).move h).bend L d).bend K' e' := by
  refine ext (T.bend_bend hK he he' hd x.pair) ?_
  have h1 := congrArg Iso.hom (hT.square hK he he' hd x.pair)
  simp only [Iso.trans_hom, eqToIso.hom] at h1
  simp only [bend, move, twist, act, Category.assoc]
  rw [h1]

/-- **Half turns.** Two handles with circles `K`, `K'` are attached to a surface. The dual circles
`a`, `a'` of the second one are exchanged by a diffeomorphism `r` that is trivial on the surface.
It exchanges the feet of the first handle, so it comes from a diffeomorphism `s` of the surface with
both handles, which carries the dual circle `m` to `m'` and keeps `n`. The first handle with `m`,
`m'` is the second one with `a`, `a'` in another place. Then `a` and `a'` give the same birth. -/
theorem birth_eq_of_halfTurn {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {a a' : L'.Dual} {b : K'.Dual}
    (hb : b.IsCarried a) {m m' n : K.Dual} {d d' : L.Dual} (hm : m.IsCarried d)
    (hm' : m'.IsCarried d') (hmb : Disjoint m.curve.range b.curve.range)
    (hmb' : Disjoint m'.curve.range b.curve.range) {t r₀ : Diffeo L'.base L'.base}
    (ht : t.IsTrivial) {σ : Diffeo K.base K'.base} (hσ : L'.Induces L σ (t.trans h))
    (hd : σ '' a.curve.range = d.curve.range) (hd' : σ '' a'.curve.range = d'.curve.range)
    (hr₀ : r₀.IsTrivial) {r : Diffeo K.base K.base} (hr : L'.Induces L' r r₀)
    (ha : r '' a.curve.range = a'.curve.range) (ha' : r '' a'.curve.range = a.curve.range)
    {s : Diffeo F F} (hs : K.Induces K s r) (hsm : s '' m.curve.range = m'.curve.range)
    (hsn : s '' n.curve.range = n.curve.range) {P : T.Pair L'.base}
    (hP : T.bend L' a P = T.bend L' a' P)
    (hn : T.bend K m (T.bend L' a P) = T.bend K n (T.bend L' a P)) :
    T.birth L' a P = T.birth L' a' P := by
  let x : T.Arrow P L'.base := refl P
  refine birth_eq_of_bend_eq (?_ : x.bend L' a = x.bend L' a')
  have h1 : (x.bend L' a).move r = x.bend L' a' := by
    rw [move_bend hr ha, move_of_isTrivial hr₀]
  have h2 : (x.bend L' a').move r = x.bend L' a := by
    rw [move_bend hr ha', move_of_isTrivial hr₀]
  -- the first handle in the place of the second one
  have h3 : (x.bend L' a).bend K m = (((x.bend L' a).twist ε).move σ).bend K' b := by
    rw [hT.bend_bend hK hm hb hmb, ← hT.twist_bend, move_bend hσ hd, move_trans,
      move_of_isTrivial ht]
  have h4 : (x.bend L' a).bend K m' = (((x.bend L' a').twist ε).move σ).bend K' b := by
    rw [hT.bend_bend hK hm' hb hmb', ← hT.twist_bend, move_bend hσ hd', move_trans,
      move_of_isTrivial ht]
  have h5 : (x.bend L' a').bend K m' = (x.bend L' a).bend K m := by
    obtain ⟨w, hw⟩ := exists_eq_pre (x := x.bend L' a') (y := x.bend L' a) hP.symm
    have hw' : (x.bend L' a').pre w.hom = x.bend L' a := by
      rw [← h1, ← pre_move, ← hw, h2]
    rw [h3, ← hw', pre_twist, pre_move, pre_bend, ← h4, ← pre_bend, ← hw]
  have h6 : ((x.bend L' a).bend K m).move s = (x.bend L' a).bend K m := by
    rw [move_bend hs hsm, h1, h5]
  obtain ⟨v, hv⟩ := exists_eq_pre (x := (x.bend L' a).bend K n) (y := (x.bend L' a).bend K m)
    hn.symm
  refine eq_of_bend (K := K) (e := n) hP ?_
  rw [← h1, ← move_bend hs hsn, hv, pre_move, h6]

end CommutesUpTo

end BendTheory

end FurtherProofs.FloerNaturality

end
