import Canon.Lemmas.TensorCat.SignedLine
import Canon.TensorCat.CStarPositive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The two signed lines as a monoidal category

The positive and the negative line of `TensorCat.SignedLine` are tensored by multiplying their
signs, and morphisms, which are complex numbers, by multiplying the numbers. The unit is the
positive line. The sign-twisted conjugation respects this tensor product, the coherence
isomorphisms are `1` and so unitary, and `f† ∘ f = 0` only for `f = 0`. The negative line is a dual
of the unit, with coevaluation and evaluation `1`, and for both `r† ∘ r = -1`.

## Main definitions

* `FurtherNotions.SignedLines.monoidal`: the tensor product of the signed lines.
* `FurtherNotions.SignedLines.pairing`: the duality of the positive and the negative line.

## Main results

* `FurtherNotions.SignedLines.coevaluation_comp_dagger` and
  `FurtherNotions.SignedLines.dagger_comp_evaluation`: the squared norms of this duality are `-1`.
* `FurtherNotions.SignedLines.not_isCStarPositive`: the conjugation is not that of a C*-category.
-/

noncomputable section

namespace FurtherNotions.SignedLines

open CategoryTheory MonoidalCategory TensorCat TensorCat.SignedLine DaggerCategory

/-- The positive line. -/
abbrev pos : SignedLine := ⟨false⟩

/-- The negative line. -/
abbrev neg : SignedLine := ⟨true⟩

/-- The number `1` as an isomorphism between any two of the lines. -/
def oneIso (a b : SignedLine) : a ≅ b where
  hom := ofComplex a b 1
  inv := ofComplex b a 1
  hom_inv_id := mul_one (1 : ℂ)
  inv_hom_id := mul_one (1 : ℂ)

/-- The tensor product of the signed lines multiplies the signs of the lines and the morphisms,
which are complex numbers. The unit is the positive line and the coherence isomorphisms are `1`. -/
@[instance_reducible]
def monoidal : MonoidalCategory SignedLine where
  tensorObj a b := ⟨xor a.neg b.neg⟩
  tensorHom f g := ofComplex _ _ (toComplex f * toComplex g)
  whiskerLeft _ _ _ f := ofComplex _ _ (toComplex f)
  whiskerRight f _ := ofComplex _ _ (toComplex f)
  tensorUnit := pos
  associator _ _ _ := oneIso _ _
  leftUnitor _ := oneIso _ _
  rightUnitor _ := oneIso _ _
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := mul_one (1 : ℂ)
  tensorHom_comp_tensorHom f g h k :=
    mul_mul_mul_comm (toComplex f) (toComplex g) (toComplex h) (toComplex k)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := by
    change toComplex f * toComplex g * toComplex h * 1 =
      1 * (toComplex f * (toComplex g * toComplex h))
    ring
  leftUnitor_naturality f := mul_comm (toComplex f) 1
  rightUnitor_naturality f := mul_comm (toComplex f) 1
  pentagon _ _ _ _ := by
    change (1 : ℂ) * (1 * 1) = 1 * 1
    norm_num
  triangle _ _ := mul_one (1 : ℂ)

attribute [local instance] monoidal

/-- The signed dagger respects the tensor product. -/
theorem dagger_tensorHom {a b c d : SignedLine} (f : a ⟶ b) (g : c ⟶ d) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
  have h : ∀ x y : SignedLine, sign (x ⊗ y) = sign x * sign y := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> simp [sign, tensorObj]
  change sign (a ⊗ c) * sign (b ⊗ d) * starRingEnd ℂ (toComplex f * toComplex g) =
    sign a * sign b * starRingEnd ℂ (toComplex f) * (sign c * sign d * starRingEnd ℂ (toComplex g))
  rw [h, h, map_mul]
  ring

/-- The positive and the negative line are dual to each other, with coevaluation and evaluation
`1`. -/
@[instance_reducible]
def pairing : ExactPairing pos neg where
  coevaluation' := ofComplex _ _ 1
  evaluation' := ofComplex _ _ 1
  coevaluation_evaluation' := by
    change (1 : ℂ) * (1 * 1) = 1 * 1
    norm_num
  evaluation_coevaluation' := by
    change (1 : ℂ) * (1 * 1) = 1 * 1
    norm_num

/-- The squared norm of the coevaluation is `-1`. -/
theorem coevaluation_comp_dagger :
    pairing.coevaluation' ≫ dagger pairing.coevaluation' = ((-1 : ℝ) : ℂ) • 𝟙 (𝟙_ SignedLine) := by
  change toComplex (pairing.coevaluation' ≫ dagger pairing.coevaluation') = ((-1 : ℝ) : ℂ) * 1
  rw [comp_dagger_self]
  change sign pos * sign neg * (Complex.normSq 1 : ℂ) = _
  simp [sign]

/-- The squared norm of the adjoint of the evaluation is `-1`. -/
theorem dagger_comp_evaluation :
    dagger pairing.evaluation' ≫ pairing.evaluation' = ((-1 : ℝ) : ℂ) • 𝟙 (𝟙_ SignedLine) := by
  change sign (neg ⊗ pos) * sign (𝟙_ SignedLine) * starRingEnd ℂ 1 * 1 = ((-1 : ℝ) : ℂ) * 1
  change sign neg * sign pos * starRingEnd ℂ 1 * 1 = _
  simp [sign]

/-- `f† ∘ f = 0` only for `f = 0`. -/
theorem eq_zero_of_dagger_comp_self {a b : SignedLine} (f : a ⟶ b) (h : dagger f ≫ f = 0) :
    f = 0 := by
  have h' : sign a * sign b * starRingEnd ℂ (toComplex f) * toComplex f = 0 := h
  have h0 : ∀ x : SignedLine, sign x ≠ 0 := fun x hx => by
    simpa [hx] using sign_mul_self x
  rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self] at h'
  exact Complex.normSq_eq_zero.1 (Complex.ofReal_eq_zero.1
    ((mul_eq_zero.1 h').resolve_left (mul_ne_zero (h0 a) (h0 b))))

/-- The signed dagger is not C*-positive: `f† ∘ f = -1` for `f = 1` from the positive to the
negative line. -/
theorem not_isCStarPositive : ¬ IsCStarPositive SignedLine := by
  intro h
  obtain ⟨g, hg⟩ := h (ofComplex pos neg 1)
  have e := congrArg toComplex hg
  rw [comp_dagger_self, comp_dagger_self] at e
  have e' : (-1 : ℝ) = Complex.normSq (toComplex g) := by
    have h1 : toComplex (ofComplex pos neg 1) = 1 := rfl
    have e1 := congrArg Complex.re e
    simpa [sign, h1] using e1
  linarith [Complex.normSq_nonneg (toComplex g)]

/-- Every endomorphism of a line is a number, so both lines are simple. -/
theorem bijective_algebraMap_end (a : SignedLine) :
    Function.Bijective (algebraMap ℂ (End a)) := by
  have h : ∀ c : ℂ, toComplex (algebraMap ℂ (End a) c) = c := fun c => mul_one c
  exact ⟨fun c c' e => by rw [← h c, e, h c'], fun f => ⟨toComplex f, h (toComplex f)⟩⟩

end FurtherNotions.SignedLines
