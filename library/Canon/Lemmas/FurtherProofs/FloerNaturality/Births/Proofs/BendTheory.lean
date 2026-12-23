/-
The laws of Floer complexes of pairs of handlebodies under diffeomorphisms, bends and exchanges.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PairTheory
import Mathlib.CategoryTheory.EqToHom

/-!
# Theories of bends

A theory of bends has an object for every pair of handlebodies with a common boundary. Based
diffeomorphisms act, trivially when they are isotopic to the identity. For a circle `c` with a dual
circle `e` the pair `(V, X)` of the capped surface and the pair `(V + c, X + e)` have isomorphic
objects. Products with a top class exchange circles of the second handlebody. The composite

`(V, X) → (V + c, X + e) → (V + c, X + c)`

is the birth of a pair of circles.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.IsTwist`: twists about the circle of a cut;
* `FurtherProofs.FloerNaturality.BendTheory`;
* `FurtherProofs.FloerNaturality.BendTheory.birth`: births;
* `FurtherProofs.FloerNaturality.BendTheory.Commutes`: disjoint bends commute.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The diffeomorphism is a power of the twist about the circle of the cut: it turns a band off the
basepoint that has the circle beside its core, and after surgery it is isotopic to the identity. -/
def Cut.IsTwist {F : BasedSurface} (K : Cut F) (g : Diffeo F F) : Prop :=
  ∃ (b : ℝ × ℝ → F) (n : ℤ) (h : Diffeo K.base K.base), IsAnnularBand (𝓡 2) b ∧
    range (fun t => b (t, -1)) = K.curve.range ∧ F.point ∉ range b ∧
      (∀ x, g x = Band.twist b n x) ∧ K.Induces K g h ∧ h.IsTrivial

/-- A theory of bends with values in a category. -/
structure BendTheory (C : Type u) [Category.{v} C] extends PairTheory where
  /-- The object of a pair. -/
  obj {F : BasedSurface} : Pair F → C
  /-- The isomorphism of a diffeomorphism. -/
  map {F F' : BasedSurface} (g : Diffeo F F') {P : Pair F} {P' : Pair F'} (h : move g P = P') :
    obj P ≅ obj P'
  map_trans {F F' F'' : BasedSurface} (g : Diffeo F F') (g' : Diffeo F' F'') {P : Pair F}
    {P' : Pair F'} {P'' : Pair F''} (h : move g P = P') (h' : move g' P' = P'')
    (h'' : move (g.trans g') P = P'') : map g h ≪≫ map g' h' = map (g.trans g') h''
  map_of_isTrivial {F : BasedSurface} (g : Diffeo F F) (hg : g.IsTrivial) {P : Pair F}
    (h : move g P = P) : map g h = Iso.refl (obj P)
  /-- The isomorphism of a bend. -/
  bendIso {F : BasedSurface} (K : Cut F) (e : K.Dual) (P : Pair K.base) : obj P ≅ obj (bend K e P)
  bendIso_map {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
    {h : Diffeo K.base K'.base} (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual}
    (he : g '' e.curve.range = e'.curve.range) {P : Pair K.base} {P' : Pair K'.base}
    (hP : move h P = P') (hP' : move g (bend K e P) = bend K' e' P') :
    bendIso K e P ≪≫ map g hP' = map h hP ≪≫ bendIso K' e' P'
  /-- The product with the top class of the two second handlebodies. -/
  right {F : BasedSurface} {P Q : Pair F} (h : Exchange P Q) : obj P ⟶ obj Q
  right_refl {F : BasedSurface} (P : Pair F) : right (exchange_refl P) = 𝟙 (obj P)
  right_map {F F' : BasedSurface} (g : Diffeo F F') {P Q : Pair F} {P' Q' : Pair F'}
    (h : Exchange P Q) (h' : Exchange P' Q') (hP : move g P = P') (hQ : move g Q = Q') :
    right h ≫ (map g hQ).hom = (map g hP).hom ≫ right h'
  bendIso_right {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : Exchange P Q) : (bendIso K e P).hom ≫ right (exchange_bend K e h) =
      right h ≫ (bendIso K e Q).hom
  right_bend_sum {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : Exchange P Q) : right (exchange_bend_sum K e h) =
      right (exchange_bend K e h) ≫ right (exchange_bend_sum K e (exchange_refl Q))
  right_bend_sum' {F : BasedSurface} (K : Cut F) (e : K.Dual) {P Q : Pair K.base}
    (h : Exchange P Q) : right (exchange_bend_sum K e h) =
      right (exchange_bend_sum K e (exchange_refl P)) ≫ right (exchange_sum K h)
  mono_birth {F : BasedSurface} (K : Cut F) (e : K.Dual) (P : Pair K.base) :
    Mono ((bendIso K e P).hom ≫ right (exchange_bend_sum K e (exchange_refl P)))
  birth_twist {F : BasedSurface} {K : Cut F} {e e' : K.Dual} {g : Diffeo F F} (hg : K.IsTwist g)
    (he : g '' e.curve.range = e'.curve.range) (P : Pair K.base) :
    (bendIso K e P).hom ≫ right (exchange_bend_sum K e (exchange_refl P)) =
      (bendIso K e' P).hom ≫ right (exchange_bend_sum K e' (exchange_refl P))

namespace BendTheory

variable {C : Type u} [Category.{v} C] (T : BendTheory C) {F : BasedSurface}

/-- The birth of a pair of circles. -/
def birth (K : Cut F) (e : K.Dual) (P : T.Pair K.base) : T.obj P ⟶ T.obj (T.sum K P) :=
  (T.bendIso K e P).hom ≫ T.right (T.exchange_bend_sum K e (T.exchange_refl P))

instance (K : Cut F) (e : K.Dual) (P : T.Pair K.base) : Mono (T.birth K e P) :=
  T.mono_birth K e P

/-- The isomorphism of a diffeomorphism to an equal pair. -/
theorem map_comp_eqToHom {F F' : BasedSurface} (g : Diffeo F F') {P : T.Pair F} {P' : T.Pair F'}
    (h : T.move g P = P') :
    (T.map g rfl).hom ≫ eqToHom (congrArg T.obj h) = (T.map g h).hom := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- A bend followed by a product with a top class in which the dual circle is exchanged. -/
theorem bendIso_right_sum (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : T.Exchange P Q) :
    (T.bendIso K e P).hom ≫ T.right (T.exchange_bend_sum K e h) = T.right h ≫ T.birth K e Q := by
  rw [T.right_bend_sum K e h, ← Category.assoc, T.bendIso_right, Category.assoc]
  rfl

/-- Births are natural for products with top classes. -/
theorem birth_right (K : Cut F) (e : K.Dual) {P Q : T.Pair K.base} (h : T.Exchange P Q) :
    T.birth K e P ≫ T.right (T.exchange_sum K h) = T.right h ≫ T.birth K e Q := by
  rw [← T.bendIso_right_sum, T.right_bend_sum' K e h, ← Category.assoc]
  rfl

/-- **Disjoint bends commute.** -/
def Commutes : Prop :=
  ∀ {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) {e : K.Dual} {e' : K'.Dual}
    {d : L.Dual} {d' : L'.Dual} (he : e.IsCarried d) (he' : e'.IsCarried d')
    (hd : Disjoint e.curve.range e'.curve.range) (P : T.Pair L'.base),
    T.bendIso L' d' P ≪≫ T.bendIso K e (T.bend L' d' P) ≪≫
        eqToIso (congrArg T.obj (T.bend_bend hK he he' hd P)) =
      T.map h rfl ≪≫ T.bendIso L d (T.move h P) ≪≫ T.bendIso K' e' (T.bend L d (T.move h P))

end BendTheory

end FurtherProofs.FloerNaturality

end
