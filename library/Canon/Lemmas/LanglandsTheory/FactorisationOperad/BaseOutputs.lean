import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad

/-!
# Outputs of base kind in the factorisation operad

An operation whose output is of base kind has inputs of base kind alone, so it compares no two
inputs: it is given by its map of positions and its maps of labels.  In particular nothing of
Hecke kind restricts to a colour of base kind.

## Main results

* `LanglandsTheory.FactorisationOperad.not_before_of_base`: base outputs order no inputs;
* `LanglandsTheory.FactorisationOperad.hom_ext_of_base`: maps to base colours are maps of labels;
* `LanglandsTheory.FactorisationOperad.index_eq_none_of_hecke`: Hecke inputs avoid base outputs.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsStatement.FactorisationOperad (Hom Meets)

namespace LanglandsTheory.FactorisationOperad

variable {X Y : LanglandsStatement.FactorisationOperad.{w}}

/-- A position of Hecke kind does not go to a position of base kind. -/
theorem not_eq_some_of_hecke (f : X ⟶ Y) {a : Fin X.index.card} {b : Fin Y.index.card}
    (ha : (X.colour a).isHecke = true) (hb : (Y.colour b).isHecke = false) :
    f.index a ≠ some b :=
  fun h => Bool.false_ne_true ((f.isHecke_eq_false a b h hb).symm.trans ha)

/-- At an output of base kind no input is before another. -/
theorem not_before_of_base (f : X ⟶ Y) {b : Fin Y.index.card}
    (hb : (Y.colour b).isHecke = false) (j : (Y.colour b).Label) (a a' : Fin X.index.card) :
    ¬ f.before b j a a' := fun h => by
  obtain ⟨⟨ha, h', -⟩, -⟩ := f.meets_of_before b j a a' h
  exact not_eq_some_of_hecke f ha hb h'

/-- Maps to tuples of base colours agree when their maps of positions and of labels do. -/
theorem hom_ext_of_base (hY : ∀ b, (Y.colour b).isHecke = false) {f g : X ⟶ Y}
    (hi : f.index = g.index) (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i) : f = g :=
  Hom.ext_of hi hl fun b j a a' =>
    iff_of_false (not_before_of_base f (hY b) j a a') (not_before_of_base g (hY b) j a a')

/-- A map from a position of Hecke kind to tuples of base colours forgets that position. -/
theorem index_eq_none_of_hecke (hY : ∀ b, (Y.colour b).isHecke = false) (f : X ⟶ Y)
    {a : Fin X.index.card} (ha : (X.colour a).isHecke = true) : f.index a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun b => not_eq_some_of_hecke f ha (hY b)

end LanglandsTheory.FactorisationOperad
