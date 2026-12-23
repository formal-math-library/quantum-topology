/-
Nilpotent fusion categories and their Grothendieck rings.
-/
import Canon.Lemmas.FurtherNotions.NilpotentTensor.BasedRing

/-!
# Nilpotency can be read off the Grothendieck ring

A fusion category is nilpotent exactly when its Grothendieck ring is a nilpotent based ring.

## Main result

* `FurtherNotions.isUpperCentralNilpotent_iff_isNilpotent_basedRing`

## See more

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Remark 4.14.15
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace FurtherNotions

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C] [IsFusion k C]

include k in
/-- **Nilpotency can be read off the Grothendieck ring**: the upper central series of a fusion
category ends with the multiples of the unit object exactly when that of the Grothendieck ring,
with the classes of the simple objects as its basis, ends with the multiples of `1`. -/
theorem isUpperCentralNilpotent_iff_isNilpotent_basedRing {ι : Type*}
    (R : BasedRing ι (GrothendieckRing C))
    (hR : Set.range R.basis = GrothendieckRing.simpleClasses C) :
    IsUpperCentralNilpotent C ↔ R.IsNilpotent :=
  (isUpperCentralNilpotent_iff_exists_isCentralSeries k).trans
    (exists_isCentralSeries_iff_isNilpotent_basedRing k R hR)

end FurtherNotions
