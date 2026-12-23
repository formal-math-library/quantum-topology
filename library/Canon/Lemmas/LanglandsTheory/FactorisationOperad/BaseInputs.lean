import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad

/-!
# Inputs of base kind in the factorisation operad

A colour of base kind may lie over an output of Hecke kind (it acts there), an output of base
kind needs no input, and a map of base colours keeps points of different clusters apart just as
one of Hecke colours does.

## Main results

* `LanglandsTheory.FactorisationOperad.exists_base_over_hecke`: base inputs may have Hecke outputs.
* `LanglandsTheory.FactorisationOperad.exists_hom_to_base`: base outputs may have no input.
* `LanglandsTheory.FactorisationOperad.index_eq_none_of_separated`: separated labels of any kind do
  not go to a colour with one cluster.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsStatement.FactorisationOperad (Hom Meets)

namespace LanglandsTheory.FactorisationOperad

/-- A base input and a Hecke input with one label each map to one Hecke colour, both over it. -/
theorem exists_base_over_hecke :
    ∃ f : (⟨FinPtd.of 2, ![.whole 0 false, .whole 0 true]⟩ :
          LanglandsStatement.FactorisationOperad.{w}) ⟶
        ⟨FinPtd.of 1, fun _ => .whole 0 true⟩,
      ∀ a, f.index a = some (0 : Fin 1) :=
  ⟨{  index := fun _ => some (0 : Fin 1)
      label := fun _ _ _ _ => (0 : Fin 1)
      reflects := fun a _ _ _ _ _ => by
        match a with
        | ⟨0, _⟩ => trivial
        | ⟨1, _⟩ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ _ => ⟨⟨1, Nat.one_lt_two⟩,
        congrArg some (Subsingleton.elim (0 : Fin 1) b), ⟨0, Nat.succ_pos _⟩, rfl,
        Subsingleton.elim (α := Fin 1) _ _⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
        hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ a a' ⟨h, _⟩ ⟨h', _⟩ hne => by
        match a, a' with
        | ⟨0, _⟩, _ => cases h
        | ⟨1, _⟩, ⟨0, _⟩ => cases h'
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne },
    fun _ => rfl⟩

/-- Every tuple of base colours receives a map from the empty tuple. -/
theorem exists_hom_to_base {Y : LanglandsStatement.FactorisationOperad.{w}}
    (hY : ∀ b, (Y.colour b).isHecke = false) :
    Nonempty ((⟨FinPtd.of 0, Fin.elim0⟩ : LanglandsStatement.FactorisationOperad.{w}) ⟶ Y) :=
  ⟨{  index := fun a => (a : Fin 0).elim0
      label := fun a => (a : Fin 0).elim0
      reflects := fun a => (a : Fin 0).elim0
      isHecke_eq_false := fun a => (a : Fin 0).elim0
      exists_eq_label := fun b h => absurd ((hY b).symm.trans h) Bool.false_ne_true
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a => (a : Fin 0).elim0
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ a => (a : Fin 0).elim0 }⟩

/-- A position with two labels in different clusters, of either kind, is forgotten by every map to
colours with one cluster each. -/
theorem index_eq_none_of_separated {X Y : LanglandsStatement.FactorisationOperad.{w}}
    (hY : ∀ b i j, (Y.colour b).cluster i j) (f : X ⟶ Y) {a : Fin X.index.card}
    {i i' : (X.colour a).Label} (h : ¬ (X.colour a).cluster i i') : f.index a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun b e => h (f.reflects a b e i i' (hY b _ _))

end LanglandsTheory.FactorisationOperad
