/-
Tuples of open subsets in the proofs and finite families of open subsets in the library.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsAndOpens

/-!
# Tuples of open subsets

`Canon.OpenTuple X` and `FactorizationHomology.OpenFam X` are both the category of operators of the
operad of open subsets of the space `X`: a morphism is a map of pointed sets under which every
member is contained in its target and members with the same target are disjoint.  The two
categories are isomorphic over finite pointed sets.

## Main definitions

* `Published2.Links.OpenTuple.toOpenFam`, `Published2.Links.OpenTuple.ofOpenFam`: the two functors.

## Main statements

* `Published2.Links.OpenTuple.toOpenFam_comp_ofOpenFam`,
  `Published2.Links.OpenTuple.ofOpenFam_comp_toOpenFam`: they are inverse to each other.
* `Published2.Links.OpenTuple.index_map_toOpenFam`: they keep the maps of finite pointed sets.
-/

open CategoryTheory FactorizationHomology TopologicalSpace

namespace Published2.Links.OpenTuple

variable (X : Type) [TopologicalSpace X]

/-- The functor from the tuples of open subsets of the proofs to the official families. -/
def toOpenFam : Canon.OpenTuple X ⥤ OpenFam X where
  obj U := ⟨U.index.card, U.member⟩
  map f := ⟨f.1.toFun, f.2.1, fun i i' j h h' hne => Opens.coe_disjoint.2 (f.2.2 i i' j hne h h')⟩

/-- The functor from the official families of open subsets to the tuples of the proofs. -/
def ofOpenFam : OpenFam X ⥤ Canon.OpenTuple X where
  obj U := ⟨⟨U.card⟩, U.mem⟩
  map f := ⟨⟨f.1⟩, f.2.1, fun i i' j hne h h' => Opens.coe_disjoint.1 (f.2.2 i i' j h h' hne)⟩

/-- The two functors are inverse to each other. -/
theorem toOpenFam_comp_ofOpenFam : toOpenFam X ⋙ ofOpenFam X = 𝟭 (Canon.OpenTuple X) :=
  rfl

/-- The two functors are inverse to each other. -/
theorem ofOpenFam_comp_toOpenFam : ofOpenFam X ⋙ toOpenFam X = 𝟭 (OpenFam X) :=
  rfl

/-- The functor from the finite pointed sets of the proofs to the official ones. -/
def toFinPtd : Canon.SegalGamma ⥤ InfinityCat.FinPtd.{0} where
  obj m := .of m.card
  map f := f.toFun

/-- The isomorphism keeps the map of finite pointed sets under a morphism of tuples. -/
theorem index_map_toOpenFam {U V : Canon.OpenTuple X} (f : U ⟶ V) :
    (OpenFam.index X).map ((toOpenFam X).map f) = toFinPtd.map f.1 :=
  rfl

end Published2.Links.OpenTuple
