import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Join
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TwoCells

/-!
# Simplices of the 2-groupoid of braided fusion categories over super vector spaces

A simplex on an ordered set has a nondegenerate braided fusion category over `sVect` for each
element, a compatible equivalence for each relation and compatible isomorphisms for the composites,
which satisfy the cocycle equation.  Composable strings of compatible equivalences are simplices.

## Main definitions

* `FurtherProofs.MultifusionClassification.PseudoSimplex k I`: the simplices on `I`.
* `FurtherProofs.MultifusionClassification.pseudoSimplices k`: the simplices on all ordered sets.
* `FurtherProofs.MultifusionClassification.ofStrings k`: composable strings as simplices.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherFusion
  HigherFusion.SVectNondegenerate

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

/-- A simplex on an ordered set: categories, equivalences and isomorphisms for the composites. -/
structure PseudoSimplex (I : Type) [Preorder I] where
  /-- The categories. -/
  obj : I → SVectNondegenerate k
  /-- The equivalences. -/
  map {i j : I} (h : i ≤ j) : Hom (obj i) (obj j)
  /-- The isomorphisms for the composites. -/
  comp {i j l : I} (h : i ≤ j) (h' : j ≤ l) : HomIso ((map h).comp (map h')) (map (h.trans h'))
  assoc {i j l m : I} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ m) (X : (obj i).carrier) :
    (map h'').functor.map ((comp h h').app X) ≫ (comp (h.trans h') h'').app X =
      (comp h' h'').app ((map h).functor.obj X) ≫ (comp h (h'.trans h'')).app X

variable {k} {I J : Type} [Preorder I] [Preorder J]

/-- Reindexing of a simplex along a monotone map. -/
def PseudoSimplex.reindex (f : J →o I) (σ : PseudoSimplex k I) : PseudoSimplex k J where
  obj i := σ.obj (f i)
  map h := σ.map (f.monotone h)
  comp h h' := σ.comp (f.monotone h) (f.monotone h')
  assoc h h' h'' := σ.assoc (f.monotone h) (f.monotone h') (f.monotone h'')

variable (k) in
/-- The simplices on all ordered sets. -/
def pseudoSimplices : OrderSimplices.{u + 1} where
  obj I _ := PseudoSimplex k I
  map f := PseudoSimplex.reindex f
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The simplex of a functor. -/
def PseudoSimplex.ofFunctor (x : I ⥤ SVectNondegenerate k) : PseudoSimplex k I where
  obj := x.obj
  map h := x.map (homOfLE h)
  comp h h' := HomIso.ofEq (x.map_comp (homOfLE h) (homOfLE h')).symm
  assoc h h' h'' X := by
    rw [HomIso.ofEq_app, HomIso.ofEq_app, HomIso.ofEq_app, HomIso.ofEq_app]
    exact (congrArg (· ≫ _) (eqToHom_map _ _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm)

variable (k) in
/-- The composable strings of compatible equivalences, as simplices. -/
def ofStrings : nerve (SVectNondegenerate k) ⟶ (pseudoSimplices k).toSSet where
  app _ := ↾fun x => PseudoSimplex.ofFunctor x
  naturality _ _ _ := rfl

end FurtherProofs.MultifusionClassification
