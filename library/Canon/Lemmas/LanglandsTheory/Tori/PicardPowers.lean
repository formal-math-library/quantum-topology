import Canon.ClassicalLanglands.Picard.Prestack
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts

/-!
# Powers of the Picard stack

The moduli of torsors of a split torus of rank `r` on a curve are the `r`-th power of the Picard
stack.  The de Rham prestack of a power is the power of the de Rham prestack, so a point of
`Pic_dR` gives one in every power.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main definitions

* `LanglandsTheory.picardPower`: the powers;
* `LanglandsTheory.picardPowerPoint`: the point with one coordinate in every place.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Limits

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The powers of the Picard stack of a curve. -/
def picardPower : ℕ → ClassicalPrestack k
  | 0 => ClassicalPrestack.base k
  | r + 1 => (ClassicalLanglands.picardPrestack X).prod (picardPower r)

variable [CharZero k]

omit [CharZero k] in
/-- The de Rham prestack of the empty power is the point. -/
theorem isIso_toPoint_picardPower_zero :
    IsIso (Prestack.toPoint (picardPower X 0).deRham) := by
  have : IsIso (ClassicalPrestack.base k).pointsProjection :=
    inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
  have : IsIso (Prestack.Hom.points (Prestack.toPoint (picardPower X 0).deRham)) :=
    (isPullback_fibreProduct (ClassicalPrestack.base k).pointsProjection
      (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
  have : IsIso ((Over.forget _).map (Prestack.toPoint (picardPower X 0).deRham).hom) := this
  have : IsIso (Prestack.toPoint (picardPower X 0).deRham).hom :=
    isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map (Prestack.toPoint (picardPower X 0).deRham)) :=
    inferInstanceAs (IsIso (Prestack.toPoint (picardPower X 0).deRham).hom)
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

variable {X} in
/-- The point of the powers of `Pic_dR` with a given point of `Pic_dR` in every place. -/
def picardPowerPoint
    (q : Prestack.point k ⟶ (ClassicalLanglands.picardPrestack X).deRham) :
    ∀ r, Prestack.point k ⟶ (picardPower X r).deRham
  | 0 => @inv _ _ _ _ (Prestack.toPoint (picardPower X 0).deRham)
      (isIso_toPoint_picardPower_zero X)
  | r + 1 => Prestack.prod.lift q (picardPowerPoint q r) ≫
      @inv _ _ _ _ (deRhamProdComparison (ClassicalLanglands.picardPrestack X) (picardPower X r))
        (isIso_deRhamProdComparison _ _)

end LanglandsTheory

end
