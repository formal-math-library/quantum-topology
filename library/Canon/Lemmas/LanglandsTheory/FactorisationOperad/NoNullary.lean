import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad

/-!
# No operation without inputs has a Hecke output

Every label of a Hecke output is the image of a label of a Hecke input, so the operad has no
units for convolution: on one label it is the associative operad without its nullary operation.

## Main results

* `LanglandsTheory.FactorisationOperad.exists_index_eq_some`: a Hecke output has an input over it.
* `LanglandsTheory.FactorisationOperad.isEmpty_hom_of_card_eq_zero`: no map from the empty tuple to
  a tuple with a Hecke colour.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace LanglandsTheory.FactorisationOperad

variable {X Y : LanglandsStatement.FactorisationOperad.{w}}

/-- Over a Hecke output lies an input of Hecke kind. -/
theorem exists_index_eq_some (f : X ⟶ Y) {b : Fin Y.index.card}
    (hb : (Y.colour b).isHecke = true) :
    ∃ a, f.index a = some b ∧ (X.colour a).isHecke = true := by
  obtain ⟨a, h, -, ha, -⟩ := f.exists_eq_label b hb ⟨0, Nat.succ_pos _⟩
  exact ⟨a, h, ha⟩

/-- The empty tuple has no map to a tuple with a colour of Hecke kind. -/
theorem isEmpty_hom_of_card_eq_zero (hX : X.index.card = 0)
    (hY : ∃ b, (Y.colour b).isHecke = true) : IsEmpty (X ⟶ Y) :=
  ⟨fun f => by
    obtain ⟨b, hb⟩ := hY
    obtain ⟨a, -, -⟩ := exists_index_eq_some f hb
    exact (Fin.cast hX a).elim0⟩

end LanglandsTheory.FactorisationOperad
