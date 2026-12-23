import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.ClassicalLanglands.TopForm.Transpose
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator

/-!
# The Lie derivative of a coordinate form

On a curve let `d` be a vector field, `x` a function and `η` a form with `d x = 1` and `η(d) = 1`.
The Lie derivative of `η` along `x d` has value one on `d`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

namespace FurtherNotions.LieDerivative

attribute [local instance] sectionsAlgebra

/-- The affine line is smooth. -/
instance smooth_line (k : Type u) [Field k] :
    Smooth (DifferentialOperatorSheafTests.specOver k (Polynomial k)).hom := by
  have : SmoothOfRelativeDimension 1
      (DifferentialOperatorSheafTests.specOver k (Polynomial k)).hom := by
    change SmoothOfRelativeDimension 1 (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial Unit k) := by
      simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k Unit
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (MvPolynomial.uniqueAlgEquiv k Unit)
  exact SmoothOfRelativeDimension.smooth 1 _

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}

/-- A vector field kills one. -/
theorem vectorFieldApply_one (θ : vectorFields X W) : vectorFieldApply θ 1 = 0 := by
  simpa using vectorFieldApply_mul θ 1 1

/-- The bracket of `f d` and `d` when `d f = 1`. -/
theorem bracket_smul_self (f : Γ(X.left, W)) (d : vectorFields X W)
    (hd : vectorFieldApply d f = 1) : vectorFieldBracket (f • d) d = -d := by
  have ha : vectorFieldBracket (f • d) d = -vectorFieldBracket d (f • d) :=
    Subtype.ext (neg_sub (d.1 * (f • d).1) ((f • d).1 * d.1)).symm
  have h0 : vectorFieldBracket d d = 0 := Subtype.ext (sub_self (d.1 * d.1))
  exact ha.trans (congrArg Neg.neg ((vectorFieldBracket_smul d d f).trans
    ((congrArg₂ (· + ·) ((congrArg (f • ·) h0).trans ((vectorFieldsModule W).smul_zero f))
      ((congrArg (· • d) hd).trans ((vectorFieldsModule W).one_smul d))).trans (zero_add d))))

/-- An alternating one-form is odd. -/
theorem map_update_zero_neg {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    (ω : V [⋀^Fin 1]→ₗ[A] A) (v w : V) (hw : w = -v) (hω : ω (fun _ => v) = 1) :
    ω (Function.update (fun _ => v) 0 w) = -1 := by
  rw [hw, AlternatingMap.map_update_neg, Function.update_eq_self, hω]

/-- The derivative along `f d` has value one on `d`, when `d f = 1` and `η d = 1`. -/
theorem eval_lieDerivative_smul (h : W ≤ W ⊓ dimensionLocus X 1)
    (d : vectorFields X W) (f : Γ(X.left, W)) (η : TopForm X W) (hd : vectorFieldApply d f = 1)
    (hη : η.eval 1 ⟨W, h⟩ (fun _ => d) = 1) :
    (TopForm.lieDerivative (f • d) η).eval 1 ⟨W, h⟩ (fun _ => d) = 1 :=
  (lieForm_apply (f • d) (η.eval 1 ⟨W, h⟩) fun _ => d).trans
    ((congrArg₂ (· - ·) ((congrArg (vectorFieldApply (f • d)) hη).trans (vectorFieldApply_one _))
      ((Fin.sum_univ_one _).trans (map_update_zero_neg (η.eval 1 ⟨W, h⟩) d _
        (bracket_smul_self f d hd) hη))).trans (by simp))

end FurtherNotions.LieDerivative
