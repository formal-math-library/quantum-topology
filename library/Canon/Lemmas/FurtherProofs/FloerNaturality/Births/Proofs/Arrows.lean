/-
Pairs of handlebodies with a morphism from a fixed pair, under diffeomorphisms and births.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs

/-!
# Pairs under a pair

Composites of births and diffeomorphisms that begin at one pair `P` end at pairs of other surfaces.
They are considered together with these pairs, so that two of them can be equal without a transport.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.Arrow`: a pair with a morphism from the object of `P`;
* `FurtherProofs.FloerNaturality.BendTheory.BirthsAgree`: births see only the class of the dual
  circle in the second handlebody.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.move_handle`: births are natural;
* `FurtherProofs.FloerNaturality.BendTheory.Arrow.handle_handle`: disjoint births commute.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

namespace BendTheory

variable {C : Type u} [Category.{v} C] (T : BendTheory C) {F₀ F F' F'' : BasedSurface}

/-- **Births see only the class of the dual circle** in the second handlebody. -/
def BirthsAgree : Prop :=
  ∀ {F : BasedSurface} (K : Cut F) (e e' : K.Dual) (P : T.Pair K.base), e.Near (T.upper P) e' →
    T.birth K e P = T.birth K e' P

/-- A pair on the surface `F` with a morphism from the object of `P`. -/
structure Arrow (P : T.Pair F₀) (F : BasedSurface) where
  /-- The pair. -/
  pair : T.Pair F
  /-- The morphism. -/
  hom : T.obj P ⟶ T.obj pair

variable {T}

/-- Births are natural for diffeomorphisms. -/
theorem birth_map {K : Cut F} {K' : Cut F'} {g : Diffeo F F'} {h : Diffeo K.base K'.base}
    (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual} (he : g '' e.curve.range = e'.curve.range)
    (P : T.Pair K.base) :
    T.birth K e P ≫ (T.map g (T.move_sum hK P)).hom =
      (T.map h rfl).hom ≫ T.birth K' e' (T.move h P) := by
  have h1 := congrArg Iso.hom (T.bendIso_map hK he rfl (T.move_bend hK he P))
  rw [Iso.trans_hom, Iso.trans_hom] at h1
  rw [birth, Category.assoc, T.right_map g (T.exchange_bend_sum K e (T.exchange_refl P))
    (T.exchange_bend_sum K' e' (T.exchange_refl (T.move h P))) (T.move_bend hK he P)
    (T.move_sum hK P), ← Category.assoc, h1, Category.assoc]
  rfl

/-- Two births in disjoint tori are two bends and one product. -/
theorem birth_birth {K : Cut F} {L' : Cut K.base} (e : K.Dual) (d' : L'.Dual) (P : T.Pair L'.base) :
    T.birth L' d' P ≫ T.birth K e (T.sum L' P) =
      ((T.bendIso L' d' P).hom ≫ (T.bendIso K e (T.bend L' d' P)).hom) ≫
        T.right (T.exchange_bend_sum K e (T.exchange_bend_sum L' d' (T.exchange_refl P))) := by
  rw [Category.assoc, T.bendIso_right_sum, ← Category.assoc]
  rfl

/-- Products with top classes are carried along equalities of pairs. -/
theorem right_eqToHom {P P' Q Q' : T.Pair F} (h : T.Exchange P Q) (h' : T.Exchange P' Q')
    (hP : P = P') (hQ : Q = Q') :
    T.right h ≫ eqToHom (congrArg T.obj hQ) = eqToHom (congrArg T.obj hP) ≫ T.right h' := by
  subst hP hQ
  simp

/-- **Disjoint births commute.** -/
theorem Commutes.birth_birth (hT : T.Commutes) {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual} {d : L.Dual}
    {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (P : T.Pair L'.base) :
    (T.birth L' d' P ≫ T.birth K e (T.sum L' P)) ≫ eqToHom (congrArg T.obj (T.sum_sum hK P)) =
      (T.map h rfl).hom ≫ T.birth L d (T.move h P) ≫ T.birth K' e' (T.sum L (T.move h P)) := by
  have h1 := congrArg Iso.hom (hT hK he he' hd P)
  simp only [Iso.trans_hom, eqToIso.hom] at h1
  rw [BendTheory.birth_birth, BendTheory.birth_birth, Category.assoc, right_eqToHom _
    (T.exchange_bend_sum K' e' (T.exchange_bend_sum L d (T.exchange_refl (T.move h P))))
    (T.bend_bend hK he he' hd P) (T.sum_sum hK P), ← Category.assoc,
    Category.assoc (T.bendIso L' d' P).hom, h1]
  simp only [Category.assoc]

variable {P : T.Pair F₀}

namespace Arrow

/-- Pairs under `P` are equal when the pairs are and the morphisms agree. -/
theorem ext {x y : T.Arrow P F} (h : x.pair = y.pair)
    (h' : x.hom ≫ eqToHom (congrArg T.obj h) = y.hom) : x = y := by
  obtain ⟨Q, b⟩ := x
  obtain ⟨Q', b'⟩ := y
  dsimp only at h h'
  subst h
  rw [eqToHom_refl, Category.comp_id] at h'
  rw [h']

/-- The morphisms of equal pairs under `P`. -/
theorem exists_comp_eqToHom {x y : T.Arrow P F} (h : x = y) :
    ∃ h : x.pair = y.pair, x.hom ≫ eqToHom (congrArg T.obj h) = y.hom := by
  subst h
  exact ⟨rfl, by simp⟩

/-- The image under a diffeomorphism. -/
def move (g : Diffeo F F') (x : T.Arrow P F) : T.Arrow P F' :=
  ⟨T.move g x.pair, x.hom ≫ (T.map g rfl).hom⟩

/-- The birth of a pair of circles. -/
def handle (K : Cut F) (e : K.Dual) (x : T.Arrow P K.base) : T.Arrow P F :=
  ⟨T.sum K x.pair, x.hom ≫ T.birth K e x.pair⟩

/-- Images under two diffeomorphisms. -/
theorem move_trans (g : Diffeo F F') (g' : Diffeo F' F'') (x : T.Arrow P F) :
    x.move (g.trans g') = (x.move g).move g' := by
  refine (ext (T.move_trans g g' x.pair).symm ?_).symm
  have h1 := congrArg Iso.hom
    (T.map_trans g g' rfl (T.move_trans g g' x.pair).symm (rfl : _ = T.move (g.trans g') x.pair))
  simp only [move, Category.assoc]
  rw [T.map_comp_eqToHom g' (T.move_trans g g' x.pair).symm, ← h1, Iso.trans_hom]

/-- Diffeomorphisms that are isotopic to the identity do nothing. -/
theorem move_of_isTrivial {g : Diffeo F F} (hg : g.IsTrivial) (x : T.Arrow P F) : x.move g = x := by
  refine ext (T.move_of_isTrivial g hg x.pair) ?_
  simp only [move, Category.assoc]
  rw [T.map_comp_eqToHom g (T.move_of_isTrivial g hg x.pair), T.map_of_isTrivial g hg,
    Iso.refl_hom, Category.comp_id]

/-- **Births are natural.** -/
theorem move_handle {K : Cut F} {K' : Cut F'} {g : Diffeo F F'} {h : Diffeo K.base K'.base}
    (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual} (he : g '' e.curve.range = e'.curve.range)
    (x : T.Arrow P K.base) : (x.handle K e).move g = (x.move h).handle K' e' := by
  refine ext (T.move_sum hK x.pair) ?_
  simp only [move, handle, Category.assoc]
  rw [T.map_comp_eqToHom g (T.move_sum hK x.pair), birth_map hK he]

/-- **Disjoint births commute.** -/
theorem handle_handle (hT : T.Commutes) {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual} {d : L.Dual}
    {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (x : T.Arrow P L'.base) :
    (x.handle L' d').handle K e = ((x.move h).handle L d).handle K' e' := by
  refine ext (T.sum_sum hK x.pair) ?_
  have h1 := hT.birth_birth hK he he' hd x.pair
  simp only [Category.assoc] at h1
  simp only [move, handle, Category.assoc]
  rw [h1]

/-- Births see only the class of the dual circle. -/
theorem handle_eq (hT : T.BirthsAgree) {K : Cut F} {e e' : K.Dual} {x : T.Arrow P K.base}
    (h : e.Near (T.upper x.pair) e') : x.handle K e = x.handle K e' :=
  congrArg (fun b => (⟨T.sum K x.pair, x.hom ≫ b⟩ : T.Arrow P F)) (hT K e e' x.pair h)

end Arrow

end BendTheory

end FurtherProofs.FloerNaturality

end
