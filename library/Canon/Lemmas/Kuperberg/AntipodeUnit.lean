/-
The antipode of a Hopf object with a system of integrals is invertible.
-/
import Canon.Lemmas.FieldTheoryResults.Kuperberg.ObjectTwisted

/-!
# The antipode and the tilt of a Hopf object with integrals are invertible

Kuperberg's Lemma 3.7: the antipode `𝒮` of a Hopf object with a system of integrals is invertible,
with inverse `a ↦ μ_R(a e₁) e₂` for `e = e_L`. The dual phase element is a character, so its
coadjoint action and the tilt are invertible, too.

## Main results

* `Kuperberg.Integrals.isUnit_antipode`, `Kuperberg.Integrals.isUnit_tilt`: the antipode and the
  tilt are units of `End H`, so negative powers of them never take the default value.
* `Kuperberg.coadjointEnd_eq`: the coadjoint action as a composite of two slices of the coproduct.
-/

open CategoryTheory MonoidalCategory FieldTheoryResults.Kuperberg
open scoped MonObj ComonObj HopfObj

universe v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism `x ↦ f(x₁) x₂ g(x₃)`: the slice by `g` on the right and the slice by `f` on the
left. -/
theorem coadjointEnd_eq {H : C} [ComonObj H] (f g : H ⟶ 𝟙_ C) :
    (coadjointEnd f g : H ⟶ H) = rightSlice g ≫ leftSlice f := by
  rw [rightSlice, leftSlice, coadjointEnd]
  simp only [Category.assoc]

namespace Integrals

variable [SymmetricCategory C] {H : C} [HopfObj H] (P : Integrals H)

include P in
/-- The antipode of a Hopf object with a system of integrals is a unit of `End H`: its negative
powers are powers of its inverse. -/
theorem isUnit_antipode : IsUnit (M := End H) 𝒮 :=
  (isUnit_iff_isIso _).2 P.antipodeIso.isIso_hom

variable [Preadditive C]

/-- The tilt of a system of integrals is a unit of `End H`: its negative powers are powers of its
inverse. -/
theorem isUnit_tilt : IsUnit P.tilt := by
  refine IsUnit.mul ?_ ?_
  · change IsUnit (Ring.inverse (M₀ := End H) 𝒮 ^ 2)
    exact (P.isUnit_antipode.ringInverse).pow 2
  · have : IsIso (rightSlice (P.dualPhasePow (-1))) :=
      ⟨⟨rightSlice (P.dualPhasePow 1), rightSlice_dualPhasePow_neg P 1, by
        simpa using rightSlice_dualPhasePow_neg P (-1)⟩⟩
    have : IsIso (leftSlice (P.dualPhasePow 1)) :=
      ⟨⟨leftSlice (P.dualPhasePow (-1)), by
        simpa using leftSlice_dualPhasePow_neg P (-1), leftSlice_dualPhasePow_neg P 1⟩⟩
    refine (isUnit_iff_isIso _).2 ?_
    rw [coadjointEnd_eq, ← dualPhasePow_neg_one, ← dualPhasePow_one]
    infer_instance

end Integrals

end Kuperberg
