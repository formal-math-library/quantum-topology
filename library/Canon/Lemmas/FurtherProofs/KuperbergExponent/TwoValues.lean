/-
Kuperberg's rule with the printed exponent gives one framed 3-manifold two values.
-/
import Canon.Kuperberg.FramedObject
import Canon.Lemmas.Kuperberg.ObjectDiagramValue
import Canon.Lemmas.Kuperberg.ObjectFramedValue
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergExponent.Crossing
import Canon.Lemmas.FurtherProofs.KuperbergExponent.NicholsValue
import Canon.Lemmas.FurtherProofs.KuperbergExponent.ShiftedRule

/-!
# The values of a diagram before and after a two-point move

The product of the 2-sphere and the circle, with the frame field `Kuperberg.SphereCircle.frame`, has
a diagram of genus one whose two circles do not meet, and a second one in which a finger of the
upper circle is pushed over the lower circle.  Here are the scalars of both for the
eight-dimensional Hopf algebra `E(2)` over the rational numbers, by the rule of
`Kuperberg.Integrals.IsDiagramValue`, which has the exponent of the source's proof, and by the rule
as printed.

## Main results

* `FurtherProofs.KuperbergExponent.isDiagramValue_zero`: by the rule of the source's proof both
  diagrams have the scalar `0`.
* `FurtherProofs.KuperbergExponent.isShiftedValue_zero_and_eight`: by the rule as printed the
  framed manifold has the values `0` and `8`.
-/

open CategoryTheory MonoidalCategory Hopf Kuperberg
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergExponent

/-- With exponents greater by one the diagram with the finger has the scalar `0`. -/
theorem contraction_finger_succ :
    Integrals.IsDiagramValue.contraction (nicholsTwoIntegrals ℚ) [(0, [(0 : Fin 2), 1])]
      [(0, [0, 1])] ![-2, -1] 0 = 0 := by
  have h (n : ℤ) : (nicholsTwoIntegrals ℚ).crossing n 0 =
      fgEnd (antipodeEquiv ℚ (NicholsTwo ℚ) ^ n).toLinearMap := by
    have h0 : endZPow (nicholsTwoIntegrals ℚ).tilt 0 = 1 := pow_zero _
    rw [Integrals.crossing, h0, mul_one, endZPow_fgObject_antipode]
  have h4 : antipodeEquiv ℚ (NicholsTwo ℚ) ^ 4 = 1 := LinearEquiv.ext NicholsTwo.antipode_pow_four
  have h2 : antipodeEquiv ℚ (NicholsTwo ℚ) ^ (-2 : ℤ) = antipodeEquiv ℚ (NicholsTwo ℚ) ^ 2 := by
    rw [zpow_neg, inv_eq_iff_mul_eq_one]
    exact h4
  have h1 : antipodeEquiv ℚ (NicholsTwo ℚ) ^ (-1 : ℤ) = antipodeEquiv ℚ (NicholsTwo ℚ) ^ 3 := by
    rw [zpow_neg, inv_eq_iff_mul_eq_one]
    exact h4
  rw [Integrals.contraction_crossings, Integrals.twistedCointegral_zero_eq,
    Integrals.twistedIntegral_zero_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, h]
  rw [nicholsTwo_scalar, h2, h1]
  have hS (a : NicholsTwo ℚ) : antipodeEquiv ℚ (NicholsTwo ℚ) a = HopfAlgebra.antipode ℚ a := rfl
  refine (congrArg (· • 𝟙 (𝟙_ (FGModuleCat ℚ))) ?_).trans (zero_smul ℚ _)
  simp [hS, pow_succ]

/-- By the rule of the source's proof both diagrams have the scalar `0`. -/
theorem isDiagramValue_zero :
    Integrals.IsDiagramValue (nicholsTwoIntegrals ℚ).typed ℚ SphereCircle.orientation
        SphereCircle.frame SphereCircle.lowerBody SphereCircle.upperBody SphereCircle.lowerCircle
        SphereCircle.upperCircle 0 ∧
      Integrals.IsDiagramValue (nicholsTwoIntegrals ℚ).typed ℚ SphereCircle.orientation
        SphereCircle.frame SphereCircle.lowerBody SphereCircle.upperBody SphereCircle.lowerCircle
        fingerCircle 0 := by
  rw [Integrals.isDiagramValue_iff, Integrals.isDiagramValue_iff]
  refine ⟨⟨inferInstance, SphereCircle.boundarylessManifold, 0, _, _, isEmptyElim, isEmptyElim,
    SphereCircle.isFramedHeegaardCode _ _, (nicholsTwoIntegrals ℚ).isCodeValue_typed_iff.2
      ⟨.refl _, fun _ => 0, fun _ => 0, fun _ => by norm_num, fun _ => by norm_num, ?_⟩⟩,
    ⟨inferInstance, SphereCircle.boundarylessManifold, 2, _, _, _, _, isFramedHeegaardCode_finger,
      (nicholsTwoIntegrals ℚ).isCodeValue_typed_iff.2 ⟨.refl _, fun _ => 0, fun _ => 0,
        fun _ => by norm_num, fun _ => by norm_num, ?_⟩⟩⟩
  · rw [zero_smul]
    exact (contraction_circles _ _).symm
  · have h : (fun x : Fin 2 => (![-3, -2] : Fin 2 → ℤ) x + 1) = ![-2, -1] := by
      ext i
      fin_cases i <;> rfl
    rw [zero_smul, h]
    exact contraction_finger_succ.symm

/-- By the rule as printed, with the crossings in the order of travel, one frame field on the
product of the 2-sphere and the circle has the two values `0` and `8`. -/
theorem isShiftedValue_zero_and_eight :
    IsShiftedValue (nicholsTwoIntegrals ℚ) ℚ 0 false false SphereCircle.orientation
        SphereCircle.frame 0 ∧
      IsShiftedValue (nicholsTwoIntegrals ℚ) ℚ 0 false false SphereCircle.orientation
        SphereCircle.frame 8 := by
  have hF := Manifold.FramingHomotopic.refl SphereCircle.isFraming_frame
  have hb := SphereCircle.boundarylessManifold
  constructor
  · obtain ⟨G, hG⟩ := isPresentedFraming_iff.2 ⟨⟨0, _, _, isEmptyElim, isEmptyElim,
      SphereCircle.isFramedHeegaardCode _ _⟩, SphereCircle.isPresented⟩
    refine ⟨_, G, 1, _, _, _, _, hF, hG, inferInstance, hb, 0, _, _, isEmptyElim, isEmptyElim,
      fun _ => 0, fun _ => 0, SphereCircle.isFramedHeegaardCode _ _, fun _ => by norm_num,
      fun _ => by norm_num, ?_⟩
    rw [zero_smul]
    exact (contraction_circles _ _).symm
  · obtain ⟨G, hG⟩ := isPresentedFraming_iff.2 ⟨⟨2, _, _, _, _, isFramedHeegaardCode_finger⟩,
      isPresented_finger⟩
    refine ⟨_, G, 1, _, _, _, _, hF, hG, inferInstance, hb, 2, _, _, _, _, fun _ => 0, fun _ => 0,
      isFramedHeegaardCode_finger, fun _ => by norm_num, fun _ => by norm_num, ?_⟩
    have h : (0 : Fin 2 → ℤ) = ![0, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [h, funext fun x => add_zero ((![-3, -2] : Fin 2 → ℤ) x)]
    exact contraction_finger.symm

end FurtherProofs.KuperbergExponent
