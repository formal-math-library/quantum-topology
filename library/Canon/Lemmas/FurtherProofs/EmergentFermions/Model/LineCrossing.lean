import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Crossing
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines

/-!
# Crossings with the lines of a fermion

An object that passes the line of a fermion may absorb as many fermions as its charge. We say what
such crossings have to satisfy.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionLines.Carries`: an object changes a line by a multiple of
  its charge.
* `FurtherProofs.EmergentFermions.LineCrossing`: the crossings.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- The object changes the line of `a'` to that of `a`, by the multiple `b` of its charge. -/
def FermionLines.Carries (F : FermionLines M) (b : ZMod 2) (X : M) (a' a : ZMod 2) : Prop :=
  IsZero X ∨ ∃ e, F.HasCharge e X ∧ a' = a + b * e

/-- Crossings of objects with the lines of a fermion, in which an object of charge one may absorb a
fermion. -/
structure LineCrossing (F : FermionLines M) where
  /-- The crossing of an object that changes a line by the multiple `b` of its charge. -/
  cross (b : ZMod 2) {a' a : ZMod 2} (X : M) (h : F.Carries b X a' a) :
    X ⊗ F.line a' ≅ F.line a ⊗ X
  cross_natural {b a' a : ZMod 2} {X Y : M} (f : X ⟶ Y) (hX : F.Carries b X a' a)
    (hY : F.Carries b Y a' a) : Slides f f (cross b X hX) (cross b Y hY)
  cross_unit {b a : ZMod 2} (h : F.Carries b (𝟙_ M) a a) :
    cross b (𝟙_ M) h = λ_ (F.line a) ≪≫ (ρ_ (F.line a)).symm
  cross_tensor {b a'' a' a : ZMod 2} {X Y : M} (hX : F.Carries b X a' a) (hY : F.Carries b Y a'' a')
    (h : F.Carries b (X ⊗ Y) a'' a) :
    cross b (X ⊗ Y) h = crossTensor (cross b X hX) (cross b Y hY)
  cross_zero {a : ZMod 2} {X : M} (h : F.Carries 0 X a a) : cross 0 X h = β_ X (F.line a)
  cross_line {b a e : ZMod 2} (h : F.Carries b (F.line e) a a) :
    (cross b (F.line e) h).hom = sign (b * e) • (β_ (F.line e) (F.line a)).hom
  cross_mul {b b' a' a c' c s' s e : ZMod 2} {X : M} (hX : F.HasCharge e X)
    (ha : F.Carries b X a' a) (hc : F.Carries b' X c' c) (h : F.Carries (b + b') X s' s)
    (h' : a' + c' = s') (h'' : a + c = s) :
    X ◁ (F.mul h').hom ≫ (cross (b + b') X h).hom =
      (sign (e * a * b') * if e * b * b' = 0 then 1 else -Complex.I) •
        (crossPair (cross b X ha) (cross b' X hc)).hom ≫ (F.mul h'').hom ▷ X

theorem LineCrossing.cross_congr {F : FermionLines M} (P : LineCrossing F) {b b' a' a : ZMod 2}
    {X : M} (hb : b = b') (h : F.Carries b X a' a) (h' : F.Carries b' X a' a) :
    P.cross b X h = P.cross b' X h' := by
  subst hb
  rfl

end FurtherProofs.EmergentFermions
