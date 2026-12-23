import Canon.Lemmas.Links3.Proofs.Category.FusionSymbolSystem
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.PointedSymbols
import Canon.Published3.FusionCategory.PointedFSymbols
import Canon.Published3.FusionCategory.PointedGauge

/-!
# Abelian cocycles on the groups of order four

The labels of the simple objects of a pointed minimal modular extension of super vector spaces are
pairs of parities, with one of two group laws.  The changes of an abelian cocycle under a rescaling
of the bases, and the symbols of the cocycle, are the official ones of this group.

## Main results

* `gaugeAssociator_eq`, `gaugeBraiding_eq`: the gauge transformations.
* `equiv_symbols`: the symbols of a pointed fusion category.
-/

namespace Published3.Links.PointedCocycle

open Canon.PointedCocycle

/-- The group of the labels, in which the square of `(false, true)` is `(e, false)`. -/
@[reducible]
def labelGroup (e : Bool) : Group (Bool × Bool) where
  mul := op e
  one := (false, false)
  inv := inverse e
  mul_assoc := op_assoc e
  one_mul := op_unit_left e
  mul_one := op_unit_right e
  inv_mul_cancel x := (op_comm e _ _).trans (op_inverse e x)

section Gauge

variable {A : Type*} [CommGroup A] (u : Bool × Bool → Bool × Bool → A)

/-- **The change of the associator** under a rescaling of the bases. -/
theorem gaugeAssociator_eq (e : Bool) (w : Bool × Bool → Bool × Bool → Bool × Bool → A) :
    letI := labelGroup e
    gaugeAssociator u w = gaugeSymbol e u w := by
  funext x y z
  show u x y * u (op e x y) z * w x y z / (u y z * u x (op e y z)) = _
  rw [gaugeSymbol, div_eq_mul_inv, mul_inv]
  ac_rfl

/-- **The change of the braiding** under a rescaling of the bases.  The official R-symbol of `y` and
`x` is the scalar by which `x` and `y` are exchanged. -/
theorem gaugeBraiding_eq (c : Bool × Bool → Bool × Bool → A) :
    (fun x y => Published3.gaugeBraiding u (fun y x => c x y) y x) =
      Canon.PointedCocycle.gaugeBraiding u c := by
  funext x y
  rw [Published3.gaugeBraiding, Canon.PointedCocycle.gaugeBraiding, div_eq_mul_inv]
  ac_rfl

end Gauge

variable {e : Bool} {w : Bool × Bool → Bool × Bool → Bool × Bool → ℂˣ}
  {c : Bool × Bool → Bool × Bool → ℂˣ}

/-- The associator of an abelian cocycle is a normalized 3-cocycle of the group of the labels. -/
theorem isNormalizedMulCocycle₃ (h : IsAbelianCocycle e w c) :
    letI := labelGroup e
    groupCohomology.IsNormalizedMulCocycle₃ w :=
  letI := labelGroup e
  ⟨h.pentagon, h.unit_mid⟩

/-- The 6j-symbols of an abelian cocycle are the official F-symbols. -/
theorem symbols_eq (h : IsAbelianCocycle e w c) :
    letI := labelGroup e
    (symbols h).F = (pointedFSymbolSystem w (isNormalizedMulCocycle₃ h)).F := by
  let := labelGroup e
  funext x y z w' p q
  refine if_congr ?_ rfl rfl
  show p = op e x y ∧ q = op e y z ∧ w' = op e x (op e y z) ↔
    op e x y = p ∧ op e y z = q ∧ op e (op e x y) z = w'
  rw [op_assoc, eq_comm, @eq_comm _ q, @eq_comm _ w']

/-- Every label has an antiparticle. -/
theorem hasAntiparticles (h : IsAbelianCocycle e w c) :
    FusionSymbolSystem.HasAntiparticles (symbols h) := fun a => by
  let := labelGroup e
  obtain ⟨b, hb⟩ := (pointedFSymbolSystem w (isNormalizedMulCocycle₃ h)).exists_antiparticle a
  rw [← symbols_eq h] at hb
  exact ⟨b, hb⟩

/-- **The symbols of an abelian cocycle** are those of the pointed fusion category. -/
theorem equiv_symbols (h : IsAbelianCocycle e w c) :
    letI := labelGroup e
    FusionSymbolSystem.equiv ⟨symbols h, hasAntiparticles h⟩ =
      pointedFSymbolSystem w (isNormalizedMulCocycle₃ h) := by
  let := labelGroup e
  refine FSymbolSystem.eq_of_F_eq ?_ rfl (symbols_eq h)
  funext x y z
  exact propext (Finset.mem_singleton.trans eq_comm)

end Published3.Links.PointedCocycle
