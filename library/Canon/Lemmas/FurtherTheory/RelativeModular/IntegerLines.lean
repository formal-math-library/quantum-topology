/-
The lines indexed by the integers with the pivotal structure of a character.
-/
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace
import Canon.Lemmas.TensorCat.PointedFiber

/-!
# The lines indexed by the integers

The lines over the rationals indexed by the integers, with the pivotal structure whose isomorphism
`V ≅ V**` on the line of degree `n` is `a ^ n`. Closing the second factor of an endomorphism of `V ⊗
W` multiplies its scalar by `a ^ n` for `n` the degree of `W`, closing the first one by `a ^ (-m)`
for `m` the degree of `V`.
-/

namespace FurtherTheory.IntegerLines

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB

noncomputable section

/-- The lines indexed by the integers. -/
abbrev Line : Type := Pointed (trivialBicharacter ℤ ℚ)

/-- The line of degree `n`. -/
abbrev line (n : ℤ) : Line := ⟨n⟩

/-- The lines whose degree is not zero. -/
abbrev nonzeroDegree : ObjectProperty Line := fun V => V.deg ≠ 0

/-- The pivotal structure of the character `n ↦ a ^ n`. -/
abbrev pivotal (a : ℚˣ) : PivotalCategoryB Line :=
  Pointed.pivotalOfCharacter (fun n : ℤ => a ^ n) fun m n => zpow_add a m n

/-- The inverse of a sign is the sign. -/
theorem inv_neg_one_zpow (n : ℤ) : ((-1 : ℚ) ^ n)⁻¹ = (-1) ^ n := by
  rw [← inv_zpow, inv_neg, inv_one]

/-- A multiple of the identity of a line has the factor as its scalar. -/
theorem scalar_eq_of_eq_smul {V : Line} {f : V ⟶ V} {c : ℚ} (h : f = c • 𝟙 V) :
    Pointed.scalar f = c := by
  simp [h]

/-- The partial trace over the second of two lines. -/
theorem scalar_partialTracePlus (a : ℚˣ) {V W : Line} (f : V ⊗ W ⟶ V ⊗ W) :
    letI := pivotal a
    Pointed.scalar (partialTracePlus pivotalNatIso f) = Pointed.scalar f * (a : ℚ) ^ W.deg := by
  let _ := pivotal a
  rw [partialTracePlus_eq_ptrRight]
  simp [ptrRight, Pivotal.rightPartialTrace, leftDualPairing_evaluation, mul_comm]

/-- The partial trace over the first of two lines. -/
theorem scalar_partialTraceMinus (a : ℚˣ) {V W : Line} (f : V ⊗ W ⟶ V ⊗ W) :
    letI := pivotal a
    Pointed.scalar (partialTraceMinus pivotalNatIso f) =
      Pointed.scalar f * ((a : ℚ) ^ V.deg)⁻¹ := by
  let _ := pivotal a
  rw [partialTraceMinus_eq_ptrLeft]
  simp [ptrLeft, Pivotal.leftPartialTrace, leftDualPairing_coevaluation, mul_comm]

/-- The linear forms on the endomorphisms of the lines with the values `c V` at the identities. -/
def lineForm (c : Line → ℚ) (V : Line) : (V ⟶ V) →ₗ[ℚ] ℚ where
  toFun f := c V * Pointed.scalar f
  map_add' f g := by simp [mul_add]
  map_smul' a f := by simp [mul_left_comm]

/-- The two sides of the left law of an ambidextrous trace on the lines. -/
theorem lineForm_left (a : ℚˣ) (c : Line → ℚ) {V W : Line}
    (f : W ⊗ (Vᘁ : Line) ⟶ W ⊗ (Vᘁ : Line)) :
    letI := pivotal a
    lineForm c V ((pivotalIso V).hom ≫ (partialTraceMinus pivotalNatIso f)ᘁ ≫
        (pivotalIso V).inv) = c V * (Pointed.scalar f * ((a : ℚ) ^ W.deg)⁻¹) ∧
      lineForm c W (partialTracePlus pivotalNatIso f) =
        c W * (Pointed.scalar f * ((a : ℚ) ^ V.deg)⁻¹) := by
  let _ := pivotal a
  refine ⟨congrArg (c V * ·) (Eq.trans ?_ (scalar_partialTraceMinus a f)),
    congrArg (c W * ·) ((scalar_partialTracePlus a f).trans (by simp))⟩
  have ha : (a : ℚ) ^ V.deg ≠ 0 := zpow_ne_zero _ a.ne_zero
  simp
  field_simp

/-- The two sides of the right law of an ambidextrous trace on the lines. -/
theorem lineForm_right (a : ℚˣ) (c : Line → ℚ) {V W : Line}
    (f : (Vᘁ : Line) ⊗ W ⟶ (Vᘁ : Line) ⊗ W) :
    letI := pivotal a
    lineForm c V ((pivotalIso V).hom ≫ (partialTracePlus pivotalNatIso f)ᘁ ≫
        (pivotalIso V).inv) = c V * (Pointed.scalar f * (a : ℚ) ^ W.deg) ∧
      lineForm c W (partialTraceMinus pivotalNatIso f) =
        c W * (Pointed.scalar f * (a : ℚ) ^ V.deg) := by
  let _ := pivotal a
  refine ⟨congrArg (c V * ·) (Eq.trans ?_ (scalar_partialTracePlus a f)),
    congrArg (c W * ·) ((scalar_partialTraceMinus a f).trans (by simp))⟩
  have ha : (a : ℚ) ^ V.deg ≠ 0 := zpow_ne_zero _ a.ne_zero
  simp
  field_simp

end

end FurtherTheory.IntegerLines
