/-
The one-object bicategory of graded lines over a field.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.GradedLines.Basic

/-!
# The one-object bicategory of graded lines over a field

For an abelian group `A` and a field `k`, the `A`-graded lines over `k` form a `k`-linear monoidal
category `GradedLines.Lines χ`: the full subcategory of the `A`-graded vector spaces on the lines
of the various degrees, in skeletal form.  Its one-object bicategory has the elements of `A` as
1-morphisms, composed by addition, and a scalar as 2-morphism between equal 1-morphisms.

## Main definitions and results

* `GradedLines.Lines.simple`, `GradedLines.Lines.eq_of_iso`: every graded line is simple, and
  isomorphic graded lines are equal.
* `GradedLines.Deloop.scalar`: the scalar of a 2-morphism.
* `GradedLines.Deloop.scalar_unit_mul_scalar_counit`: the scalars of the unit and of the counit
  of an adjunction are inverse to each other.
* `GradedLines.Deloop.adjNeg`: the line of the opposite degree is a right adjoint.
* `GradedLines.Deloop.isSimple`: the object is simple.
-/

namespace GradedLines

open CategoryTheory Bicategory

universe u w

variable {A : Type u} [AddCommGroup A] {k : Type w} [Field k] {χ : A →+ A →+ Additive kˣ}

/-- A graded line is determined by its degree. -/
def Lines.degEquiv (χ : A →+ A →+ Additive kˣ) : Lines χ ≃ A where
  toFun := Lines.deg
  invFun := Lines.of χ
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every graded line over a field is a simple object. -/
theorem Lines.simple (X : Lines χ) : Simple X where
  mono_isIso_iff_nonzero {Y} u _ := by
    constructor
    · intro hiso h0
      obtain ⟨v, hv, -⟩ := hiso.out
      have h1 : Lines.scalar u * Lines.scalar v = 1 := congrArg Lines.scalar hv
      rw [h0, Lines.scalar_zero, zero_mul] at h1
      exact zero_ne_one h1
    · intro hu
      have hu' : Lines.scalar u ≠ 0 := fun h => hu (Lines.hom_ext h)
      have hdeg : Y.deg = X.deg := by
        by_contra hne
        exact hu' (Lines.scalar_eq_zero u hne)
      exact ⟨⟨Lines.ofScalar hdeg.symm (Lines.scalar u)⁻¹,
        Lines.hom_ext (mul_inv_cancel₀ hu'), Lines.hom_ext (inv_mul_cancel₀ hu')⟩⟩

/-- Isomorphic graded lines over a field are equal. -/
theorem Lines.eq_of_iso {X Y : Lines χ} (i : X ≅ Y) : X = Y := by
  by_contra hne
  have hdeg : X.deg ≠ Y.deg := fun h => hne (Lines.ext h)
  have h1 : Lines.scalar i.hom * Lines.scalar i.inv = 1 := congrArg Lines.scalar i.hom_inv_id
  rw [Lines.scalar_eq_zero i.hom hdeg, zero_mul] at h1
  exact zero_ne_one h1

namespace Deloop

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

section Scalars

variable {a b c d : MonoidalSingleObj (Lines χ)} {f g h : a ⟶ b}

/-- The scalar of a 2-morphism of the bicategory of graded lines. -/
def scalar (x : f ⟶ g) : k := Lines.scalar x

/-- A 2-morphism of the bicategory of graded lines is determined by its scalar. -/
theorem hom_ext {x y : f ⟶ g} (hxy : scalar x = scalar y) : x = y := Lines.hom_ext hxy

/-- Vertical composition multiplies scalars. -/
theorem scalar_comp (x : f ⟶ g) (y : g ⟶ h) : scalar (x ≫ y) = scalar x * scalar y := rfl

/-- An identity 2-morphism has scalar `1`. -/
theorem scalar_id (f : a ⟶ b) : scalar (𝟙 f) = 1 := rfl

/-- Left whiskering keeps the scalar. -/
theorem scalar_whiskerLeft (f : c ⟶ a) (x : g ⟶ h) : scalar (f ◁ x) = scalar x := rfl

/-- Right whiskering keeps the scalar. -/
theorem scalar_whiskerRight (x : f ⟶ g) (h : b ⟶ c) : scalar (x ▷ h) = scalar x := rfl

/-- The associator has scalar `1`. -/
theorem scalar_associator_hom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    scalar (α_ f g h).hom = 1 := rfl

/-- The inverse associator has scalar `1`. -/
theorem scalar_associator_inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    scalar (α_ f g h).inv = 1 :=
  Lines.scalar_associator_inv (χ := χ) f g h

/-- The left unitor has scalar `1`. -/
theorem scalar_leftUnitor_hom (f : a ⟶ b) : scalar (λ_ f).hom = 1 := rfl

/-- The inverse left unitor has scalar `1`. -/
theorem scalar_leftUnitor_inv (f : a ⟶ b) : scalar (λ_ f).inv = 1 :=
  Lines.scalar_leftUnitor_inv (χ := χ) f

/-- The right unitor has scalar `1`. -/
theorem scalar_rightUnitor_hom (f : a ⟶ b) : scalar (ρ_ f).hom = 1 := rfl

/-- The inverse right unitor has scalar `1`. -/
theorem scalar_rightUnitor_inv (f : a ⟶ b) : scalar (ρ_ f).inv = 1 :=
  Lines.scalar_rightUnitor_inv (χ := χ) f

/-- The triangle identity of an adjunction of graded lines: the scalars of the unit and of the
counit are inverse to each other. -/
theorem scalar_unit_mul_scalar_counit {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    scalar adj.unit * scalar adj.counit = 1 := by
  have h := congrArg scalar adj.left_triangle
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
    Iso.refl_hom, whiskerRightIso_hom, scalar_id, scalar_associator_hom, scalar_leftUnitor_hom,
    scalar_rightUnitor_inv, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight] at h
  simpa only [one_mul, mul_one] using h

end Scalars

variable {a b : MonoidalSingleObj (Lines χ)}

/-- The line of the opposite degree, as a 1-morphism in the other direction. -/
def neg (f : a ⟶ b) : b ⟶ a := Lines.of χ (-Lines.deg f)

/-- The unit of the adjunction between a graded line and the line of the opposite degree: the
scalar `1`. -/
def unitNeg (f : a ⟶ b) : 𝟙 a ⟶ f ≫ neg f :=
  Lines.ofScalar (add_neg_cancel (Lines.deg f)).symm 1

/-- The counit of the adjunction between a graded line and the line of the opposite degree: the
scalar `1`. -/
def counitNeg (f : a ⟶ b) : neg f ≫ f ⟶ 𝟙 b :=
  Lines.ofScalar (neg_add_cancel (Lines.deg f)) 1

/-- The unit has scalar `1`. -/
theorem scalar_unitNeg (f : a ⟶ b) : scalar (unitNeg f) = 1 := rfl

/-- The counit has scalar `1`. -/
theorem scalar_counitNeg (f : a ⟶ b) : scalar (counitNeg f) = 1 := rfl

/-- The adjunction between a graded line and the line of the opposite degree, with unit and
counit the scalar `1`. -/
def adjNeg (f : a ⟶ b) : f ⊣ neg f where
  unit := unitNeg f
  counit := counitNeg f
  left_triangle := hom_ext (by
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, scalar_id, scalar_associator_hom, scalar_leftUnitor_hom,
      scalar_rightUnitor_inv, scalar_comp, scalar_whiskerLeft, scalar_whiskerRight,
      scalar_unitNeg, scalar_counitNeg, mul_one])
  right_triangle := hom_ext (by
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, scalar_id, scalar_associator_inv,
      scalar_leftUnitor_inv, scalar_rightUnitor_hom, scalar_comp, scalar_whiskerLeft,
      scalar_whiskerRight, scalar_unitNeg, scalar_counitNeg, mul_one])

/-- A graded line is isomorphic to the opposite of its opposite. -/
def negNegIso (f : a ⟶ b) : f ≅ neg (neg f) :=
  Lines.isoOfUnit (neg_neg (Lines.deg f)).symm 1

/-- A graded line is an equivalence, with inverse the line of the opposite degree. -/
def equivOfLine (f : a ⟶ b) : Bicategory.Equivalence a b :=
  Equivalence.mkOfAdjointifyCounit (f := f) (g := neg f)
    (Lines.isoOfUnit (add_neg_cancel (Lines.deg f)).symm 1)
    (Lines.isoOfUnit (neg_add_cancel (Lines.deg f)) 1)

/-- The object of the bicategory of graded lines is simple: it is not a zero object, as the
identity 2-morphism of its identity is not zero, and every 1-morphism into it is an
equivalence. -/
theorem isSimple (X : MonoidalSingleObj (Lines χ)) : IsSimple X := by
  refine ⟨fun h => ?_, fun Y f _ => Or.inr ⟨equivOfLine f, ⟨Iso.refl _⟩⟩⟩
  have h1 : scalar (𝟙 (𝟙 X)) = scalar (0 : 𝟙 X ⟶ 𝟙 X) := congrArg scalar (h.hom_ext _ _)
  exact (one_ne_zero : (1 : k) ≠ 0) h1

end Deloop

end GradedLines
