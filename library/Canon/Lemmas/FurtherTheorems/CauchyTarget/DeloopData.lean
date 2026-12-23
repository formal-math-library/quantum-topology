/-
Modular objects in the double delooping of `ℤ/4`.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.Bicategory.DeloopFourPseudomonoid

/-!
# Modular objects in the double delooping of `ℤ/4`

* `FurtherTheorems.CauchyTarget.deloopData l t a b`: data whose unitors have the value `l`, whose twist
  has the value `t`, and whose daggers `ε†`, `μ†` have the values `a`, `b`.
* `FurtherTheorems.CauchyTarget.isModular_deloopData`: they are a modular object for `t = 0` and
  `a = b = 2`.
-/

open CategoryTheory Bicategory DeloopFour

namespace FurtherTheorems.CauchyTarget

/-- The data on the object of the double delooping of `ℤ/4` whose unitors have the value `l` and
whose twist has the value `t`.  The daggers `ε†` and `μ†` have the values `a` and `b`, and `η†` and
`ν†` their negatives; the other 2-cells have the value `0`. -/
def deloopData (l t a b : ZMod 4) : ModularObjectData (symMonBicat 0 0 0) where
  obj := pt
  mul := ()
  comul := ()
  unit := ()
  counit := ()
  assoc := isoOf 0
  leftUnit := isoOf l
  rightUnit := isoOf l
  braid := isoOf 0
  twist := isoOf t
  eta := (0 : ZMod 4)
  epsilon := (0 : ZMod 4)
  etaDagger := -a
  epsilonDagger := a
  nu := (0 : ZMod 4)
  mu := (0 : ZMod 4)
  nuDagger := -b
  muDagger := b

/-- The data without twist whose daggers have the value `2` are a modular object: the twist closes
up to `2` on the cylinder, and so does its inverse. -/
theorem isModular_deloopData : (deloopData 0 0 2 2).IsModular :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

/-- Where `ε†` and `μ†` have the opposite values `1` and `3`, the data satisfy the relations of the
ribbon presentation. -/
theorem isRibbon_deloopData : (deloopData 0 0 1 3).IsRibbon :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl,
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

end FurtherTheorems.CauchyTarget
