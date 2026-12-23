/-
Values of words in the pairs of elements of a group.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Universal
import Canon.Lemmas.StatementNotions.HabiroHopf.Pairs

/-!
# Values of words in the pairs of elements of a group

The pairs of elements of a group are a Habiro Hopf algebra among relations, so each morphism of the
free category is a relation between tuples of pairs.

## Main definitions

* `StatementNotions.FreeHabiroHopfCat.pairRel G f`: the relation of a morphism.
-/

open CategoryTheory PROB PROB.Presented CrossedSetRel

namespace StatementNotions.FreeHabiroHopfCat

/-- The relation between tuples of pairs of elements of a group to which the interpretation of words
in the pairs takes a morphism of the free category. -/
def pairRel (G : Type) [Group G] {a b : ℕ} (f : (⟨a⟩ : FreeHabiroHopfCat) ⟶ ⟨b⟩)
    (x : (tpow (pairs G) a).carrier) (y : (tpow (pairs G) b).carrier) : Prop :=
  ((liftOfInterp (pairHabiro G).interp_relation).map f).rel x y

end StatementNotions.FreeHabiroHopfCat
