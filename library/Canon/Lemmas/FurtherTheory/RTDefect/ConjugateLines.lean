/-
A linear category with a symmetric tensor product that is additive and not bilinear.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SplitSemisimple
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.TensorCat.Ribbon
import Mathlib.Analysis.Complex.Basic

/-!
# Lines with conjugate scalars

The complex lines with a parity form a symmetric category with duals.  Let the complex numbers act
on the morphisms of odd lines through conjugation.  The category stays linear and semisimple with
scalar endomorphisms, but the tensor product of odd lines is even, so it is not bilinear.

## Main results

* `FurtherTheory.RTDefect.ConjugateLines.isSplitSemisimple`
* `FurtherTheory.RTDefect.ConjugateLines.not_monoidalLinear`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

namespace FurtherTheory.RTDefect

/-- The complex lines with a parity. -/
abbrev ComplexLines : Type 1 :=
  Pointed (Pointed.trivialBicharacter ℂ (ULift.{1} (ZMod 2)))

/-- The complex lines with a parity, with conjugate scalars on the morphisms of odd lines. -/
def ConjugateLines : Type 1 :=
  ComplexLines

namespace ConjugateLines

instance instCategory : Category.{0} ConjugateLines := inferInstanceAs (Category ComplexLines)

instance instPreadditive : Preadditive ConjugateLines := inferInstanceAs (Preadditive ComplexLines)

instance instMonoidalCategory : MonoidalCategory ConjugateLines :=
  inferInstanceAs (MonoidalCategory ComplexLines)

instance instMonoidalPreadditive : MonoidalPreadditive ConjugateLines :=
  inferInstanceAs (MonoidalPreadditive ComplexLines)

instance instBraidedCategory : BraidedCategory ConjugateLines :=
  inferInstanceAs (BraidedCategory ComplexLines)

instance instRightRigidCategory : RightRigidCategory ConjugateLines :=
  inferInstanceAs (RightRigidCategory ComplexLines)

/-- The scalar by which a complex number acts on the morphisms of a line. -/
def scalars (g : ULift.{1} (ZMod 2)) : ℂ ≃+* ℂ :=
  if g = 0 then RingEquiv.refl ℂ else starRingAut

/-- The scalar of a morphism. -/
def scalar {X Y : ConjugateLines} (f : X ⟶ Y) : ℂ :=
  Pointed.scalar (b := Pointed.trivialBicharacter ℂ (ULift.{1} (ZMod 2))) f

instance instModule (X Y : ConjugateLines) : Module ℂ (X ⟶ Y) :=
  Module.compHom (M := (show ComplexLines from X) ⟶ (show ComplexLines from Y))
    (scalars (Pointed.deg X) : ℂ →+* ℂ)

theorem scalar_smul {X Y : ConjugateLines} (r : ℂ) (f : X ⟶ Y) :
    scalar (r • f) = scalars (Pointed.deg X) r * scalar f :=
  rfl

instance instLinear : Linear ℂ ConjugateLines where
  smul_comp X Y Z r f g := Pointed.hom_ext (mul_assoc (scalars (Pointed.deg X) r) (scalar f) _)
  comp_smul X Y Z f r g := Pointed.hom_ext (by
    change scalar f * (scalars (Pointed.deg Y) r * scalar g) =
      scalars (Pointed.deg X) r * (scalar f * scalar g)
    by_cases h : Pointed.deg X = Pointed.deg Y
    · rw [h]
      ring
    · rw [show scalar f = 0 from Pointed.scalar_eq_zero f h]
      ring)

/-- The category is semisimple, with scalar endomorphisms. -/
theorem isSplitSemisimple : IsSplitSemisimple ℂ ConjugateLines :=
  ⟨(IsSplitSemisimple.pointed (Pointed.trivialBicharacter ℂ (ULift.{1} (ZMod 2)))).1, fun X _ => by
    have h (r : ℂ) : scalar (algebraMap ℂ (End X) r) = scalars (Pointed.deg X) r :=
      mul_one (scalars (Pointed.deg X) r)
    refine ⟨fun a b hab => (scalars (Pointed.deg X)).injective ?_, fun f =>
      ⟨(scalars (Pointed.deg X)).symm (scalar f), Pointed.hom_ext ?_⟩⟩
    · rw [← h, hab, h]
    · exact (h _).trans ((scalars (Pointed.deg X)).apply_symm_apply _),
    (IsSplitSemisimple.pointed (Pointed.trivialBicharacter ℂ (ULift.{1} (ZMod 2)))).2.2⟩

/-- The identity is a twist. -/
theorem isTwist : IsTwist (Iso.refl (𝟭 ConjugateLines)) := fun _ _ =>
  Pointed.hom_ext (by
    change (1 : ℂ) = ((1 : ℂˣ) : ℂ) * (((1 : ℂˣ) : ℂ) * (1 * 1))
    norm_num)

/-- The tensor product is not linear over the complex numbers. -/
theorem not_monoidalLinear : ¬ MonoidalLinear ℂ ConjugateLines := fun h => by
  let X : ConjugateLines := (⟨⟨1⟩⟩ : ComplexLines)
  have h₁ := congrArg scalar (h.whiskerLeft_smul X (Y := X) (Z := X) Complex.I (𝟙 X))
  change scalars ⟨1⟩ Complex.I * 1 = scalars (⟨1⟩ + ⟨1⟩) Complex.I * 1 at h₁
  rw [scalars, scalars, if_neg (by decide), if_pos (by decide)] at h₁
  have h₂ := congrArg Complex.im h₁
  norm_num at h₂

end ConjugateLines

end FurtherTheory.RTDefect

end
