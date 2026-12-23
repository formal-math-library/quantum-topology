/-
Theories of bends over one surface of each genus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory
import Canon.Surface.Basic

/-!
# Theories of bends over model surfaces

The objects and maps of a theory of bends need to be given only for the pairs on one surface of each
genus and for one circle with a dual circle on each of these surfaces.

## Main definitions

* `FurtherProofs.FloerNaturality.ModelTheory`.
-/

noncomputable section

open CategoryTheory Set Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The objects and maps of a theory of bends over one surface of each genus, with one handle. -/
structure ModelTheory (T : PairTheory) (C : Type u) [Category.{v} C] where
  /-- The surface of genus `g`. -/
  surface : ℕ → BasedSurface
  isOfType (g : ℕ) : Surface.IsOfType (surface g) g 0 0
  /-- The circle of the handle. -/
  cut (g : ℕ) : Cut (surface (g + 1))
  /-- The dual circle of the handle. -/
  dual (g : ℕ) : (cut g).Dual
  /-- Without the handle the surface is the model of smaller genus. -/
  base (g : ℕ) : Diffeo (surface g) (cut g).base
  /-- The object of a pair. -/
  obj {g : ℕ} : T.Pair (surface g) → C
  /-- The isomorphism of a diffeomorphism. -/
  map {g : ℕ} (f : Diffeo (surface g) (surface g)) {P P' : T.Pair (surface g)}
    (h : T.move f P = P') : obj P ≅ obj P'
  map_trans {g : ℕ} (f f' : Diffeo (surface g) (surface g)) {P P' P'' : T.Pair (surface g)}
    (h : T.move f P = P') (h' : T.move f' P' = P'') (h'' : T.move (f.trans f') P = P'') :
    map f h ≪≫ map f' h' = map (f.trans f') h''
  map_of_isTrivial {g : ℕ} (f : Diffeo (surface g) (surface g)) (hf : f.IsTrivial)
    {P : T.Pair (surface g)} (h : T.move f P = P) : map f h = Iso.refl (obj P)
  /-- The isomorphism of the bend. -/
  bendIso {g : ℕ} (P : T.Pair (surface g)) :
    obj P ≅ obj (T.bend (cut g) (dual g) (T.move (base g) P))
  bendIso_map {g : ℕ} {f : Diffeo (surface (g + 1)) (surface (g + 1))}
    {h : Diffeo (surface g) (surface g)}
    (hf : (cut g).Induces (cut g) f ((base g).symm.trans (h.trans (base g))))
    (he : f '' (dual g).curve.range = (dual g).curve.range) {P P' : T.Pair (surface g)}
    (hP : T.move h P = P') (hP' : T.move f (T.bend (cut g) (dual g) (T.move (base g) P)) =
      T.bend (cut g) (dual g) (T.move (base g) P')) :
    bendIso P ≪≫ map f hP' = map h hP ≪≫ bendIso P'
  /-- The product with the top class of the two second handlebodies. -/
  right {g : ℕ} {P Q : T.Pair (surface g)} (h : T.Exchange P Q) : obj P ⟶ obj Q
  right_refl {g : ℕ} (P : T.Pair (surface g)) : right (T.exchange_refl P) = 𝟙 (obj P)
  right_map {g : ℕ} (f : Diffeo (surface g) (surface g)) {P Q P' Q' : T.Pair (surface g)}
    (h : T.Exchange P Q) (h' : T.Exchange P' Q') (hP : T.move f P = P') (hQ : T.move f Q = Q') :
    right h ≫ (map f hQ).hom = (map f hP).hom ≫ right h'
  bendIso_right {g : ℕ} {P Q : T.Pair (surface g)} (h : T.Exchange P Q) :
    (bendIso P).hom ≫ right (T.exchange_bend (cut g) (dual g) (T.exchange_move (base g) h)) =
      right h ≫ (bendIso Q).hom
  right_bend_sum {g : ℕ} {P Q : T.Pair (cut g).base} (h : T.Exchange P Q) :
    right (T.exchange_bend_sum (cut g) (dual g) h) = right (T.exchange_bend (cut g) (dual g) h) ≫
      right (T.exchange_bend_sum (cut g) (dual g) (T.exchange_refl Q))
  right_bend_sum' {g : ℕ} {P Q : T.Pair (cut g).base} (h : T.Exchange P Q) :
    right (T.exchange_bend_sum (cut g) (dual g) h) =
      right (T.exchange_bend_sum (cut g) (dual g) (T.exchange_refl P)) ≫
        right (T.exchange_sum (cut g) h)
  mono_birth {g : ℕ} (P : T.Pair (surface g)) : Mono ((bendIso P).hom ≫
    right (T.exchange_bend_sum (cut g) (dual g) (T.exchange_refl (T.move (base g) P))))
  birth_twist {g : ℕ} {f : Diffeo (surface (g + 1)) (surface (g + 1))} (hf : (cut g).IsTwist f)
    (P : T.Pair (surface g)) (h : T.move f (T.sum (cut g) (T.move (base g) P)) =
      T.sum (cut g) (T.move (base g) P)) :
    ((bendIso P).hom ≫
        right (T.exchange_bend_sum (cut g) (dual g) (T.exchange_refl (T.move (base g) P)))) ≫
        (map f h).hom =
      (bendIso P).hom ≫
        right (T.exchange_bend_sum (cut g) (dual g) (T.exchange_refl (T.move (base g) P)))

end FurtherProofs.FloerNaturality

end
