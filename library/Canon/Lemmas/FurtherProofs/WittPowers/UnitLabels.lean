import Canon.PrTensor.SubBrTens

/-!
# The identities of the unit object of a sub-4-category of braided tensor categories

## Main definitions

* `FurtherProofs.WittPowers.unitObj S`: the vector spaces, as an object of `S`.
* `FurtherProofs.WittPowers.unitOne S`, `unitTwo S`, `unitThree S`: its iterated identities.
-/

universe u

open CategoryTheory PrTensor

namespace FurtherProofs.WittPowers

variable {k : Type u} [Field k] (S : SubBrTens k)

/-- The vector spaces, as an object. -/
abbrev unitObj : S.Obj := ⟨BrTensCat.vect k, S.obj_vect⟩

/-- The identity of the vector spaces, a 1-morphism. -/
noncomputable abbrev unitOne : S.One (unitObj S) (unitObj S) :=
  ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩

/-- The identity of the identity of the vector spaces, a 2-morphism. -/
noncomputable abbrev unitTwo : S.Two (unitOne S) (unitOne S) :=
  ⟨CenteredBimod.regular (unitOne S).1, S.two_regular (unitOne S).2⟩

/-- The third iterated identity of the vector spaces, a 3-morphism. -/
noncomputable abbrev unitThree : S.Three (unitTwo S) (unitTwo S) :=
  ⟨𝟙 (unitTwo S).1, S.three_id (unitTwo S).2⟩

end FurtherProofs.WittPowers
