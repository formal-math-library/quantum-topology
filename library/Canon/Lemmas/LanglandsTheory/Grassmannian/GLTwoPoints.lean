import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Points of `GL₂` as matrices, and a unipotent point that is not moved into the disc

A point of `GL₂` with values in an algebra is an invertible matrix and points multiply as matrices.
For a map `S → K` that is injective and a non-invertible `ϖ` that becomes a unit `v`, no point `b`
over `S` is `l(v)⁻¹ · g · l(v') · a` for the first fundamental cocharacter `l`, the upper
unitriangular `g` with entry one, `v'` a multiple of `ϖ` and a point `a` over `S`.

## Main results

* `LanglandsTheory.GLTwoPoints.matrixOf_mul`, `LanglandsTheory.GLTwoPoints.matrixOf_comp`.
* `LanglandsTheory.GLTwoPoints.not_mem_disc`: the conjugate is not a point over `S`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfPoint HopfAlgebra.GLTwoBorelTorus
open scoped TensorProduct MonObj LaurentPolynomial

namespace LanglandsTheory.GLTwoPoints

variable {k : Type} [Field k] {R R' : CommAlgCat.{0} k}

/-- The points of `GL₂` are the algebra maps, multiplied by convolution. -/
def pointsEquiv (R : CommAlgCat.{0} k) :
    WithConv (G k →ₐ[k] R) ≃* (testScheme R ⟶ hopfGroup k (G k)) :=
  Spec.mapMulEquiv

/-- The point of an algebra map. -/
abbrev pointOf (f : G k →ₐ[k] R) : testScheme R ⟶ hopfGroup k (G k) :=
  testHom (CommAlgCat.ofHom f : CommAlgCat.of k (G k) ⟶ R)

/-- It is the one of the equivalence. -/
theorem pointsEquiv_toConv (f : G k →ₐ[k] R) : pointsEquiv R (WithConv.toConv f) = pointOf f :=
  Over.OverMorphism.ext rfl

/-- The entries of a point of `GL₂`. -/
def matrixOf (p : testScheme R ⟶ hopfGroup k (G k)) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => ((pointsEquiv R).symm p).ofConv ((1 : k) ⊗ₜ[k] GLTwo.x i j)

/-- The entries of the point of an algebra map are its values. -/
theorem matrixOf_pointOf (f : G k →ₐ[k] R) (i j : Fin 2) :
    matrixOf (pointOf f) i j = f ((1 : k) ⊗ₜ[k] GLTwo.x i j) := by
  rw [← pointsEquiv_toConv, matrixOf, MulEquiv.symm_apply_apply]
  rfl

/-- Points multiply as matrices. -/
theorem matrixOf_mul (p q : testScheme R ⟶ hopfGroup k (G k)) :
    matrixOf (p * q) = matrixOf p * matrixOf q := by
  refine Matrix.ext fun i j => ?_
  simp only [matrixOf, map_mul, Matrix.mul_apply, Matrix.of_apply]
  rw [AlgHom.convMul_def]
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, GLTwo.comul_one_tmul_x, map_sum,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]

/-- The entries are natural in the algebra. -/
theorem matrixOf_comp (φ : R ⟶ R') (p : testScheme R ⟶ hopfGroup k (G k)) :
    matrixOf (testHom φ ≫ p) = (matrixOf p).map φ.hom := by
  obtain ⟨f, rfl⟩ := (pointsEquiv R).surjective p
  obtain ⟨f, rfl⟩ : ∃ g, f = WithConv.toConv g := ⟨f.ofConv, rfl⟩
  rw [pointsEquiv_toConv, show testHom φ ≫ pointOf f = pointOf (φ.hom.comp f) from
    (PuncturedDiscData.testHom_comp _ φ).symm]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, matrixOf_pointOf, matrixOf_pointOf]
  rfl

/-- The determinant of a point is invertible. -/
theorem isUnit_det_matrixOf (p : testScheme R ⟶ hopfGroup k (G k)) :
    IsUnit (matrixOf p).det := by
  refine IsUnit.of_mul_eq_one (((pointsEquiv R).symm p).ofConv ((1 : k) ⊗ₜ[k] GLTwo.dinv)) ?_
  have h := congrArg (fun a : GLTwo k => ((pointsEquiv R).symm p).ofConv ((1 : k) ⊗ₜ[k] a))
    (GLTwo.det_mul_dinv (k := k))
  have hmul : ∀ a b : GLTwo k, ((pointsEquiv R).symm p).ofConv ((1 : k) ⊗ₜ[k] (a * b)) =
      ((pointsEquiv R).symm p).ofConv ((1 : k) ⊗ₜ[k] a) *
        ((pointsEquiv R).symm p).ofConv ((1 : k) ⊗ₜ[k] b) := fun a b => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp only [hmul, TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one] at h
  rw [Matrix.det_fin_two]
  exact h

/-- The upper unitriangular matrix with entry one. -/
def shear (R : CommAlgCat.{0} k) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The upper unitriangular point with entry one. -/
def shearPoint (R : CommAlgCat.{0} k) : testScheme R ⟶ hopfGroup k (G k) :=
  pointOf (GLTwo.ofMatrix (shear R))

/-- Its entries. -/
theorem matrixOf_shearPoint : matrixOf (shearPoint R) = !![1, 1; 0, 1] := by
  refine Matrix.ext fun i j => ?_
  rw [shearPoint, matrixOf_pointOf, GLTwo.ofMatrix_one_tmul_x]
  fin_cases i <;> fin_cases j <;> simp [shear]

variable [IsAlgClosed k]

/-- The value at a unit of the first fundamental cocharacter. -/
def firstPoint (v : (R : Type)ˣ) : testScheme R ⟶ hopfGroup k (G k) :=
  pointOf ((AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom (R : Type)ˣ v))).comp
    ((glTwo k).cocharacterHom (AddMonoidHom.fst ℤ ℤ) : G k →ₐ[k] k[T;T⁻¹]))

/-- Its entries. -/
theorem matrixOf_firstPoint (v : (R : Type)ˣ) : matrixOf (firstPoint v) = !![(v : R), 0; 0, 1] := by
  refine Matrix.ext fun i j => ?_
  rw [firstPoint, matrixOf_pointOf]
  change AddMonoidAlgebra.lift k R ℤ _
    (AddMonoidAlgebra.mapDomain _ (diagTorus k ((1 : k) ⊗ₜ[k] GLTwo.x i j))) = _
  change AddMonoidAlgebra.lift k R ℤ _
    (AddMonoidAlgebra.mapDomain _ (diagAlgHom k ((1 : k) ⊗ₜ[k] GLTwo.x i j))) = _
  rw [diagAlgHom_x]
  fin_cases i <;> fin_cases j <;> simp [diagEntry, e, AddMonoidAlgebra.mapDomain_single]
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (by simp)

/-- **The sheared point is not moved into the disc.** -/
theorem not_mem_disc {S K : CommAlgCat.{0} k} (j : S ⟶ K) (hj : Function.Injective j.hom)
    {ϖ y : S} (hϖ : ¬ IsUnit ϖ) {v v' : (K : Type)ˣ} (hv : v.val = j.hom ϖ)
    (hv' : v'.val = j.hom (ϖ * y)) (a b : testScheme S ⟶ hopfGroup k (G k)) :
    (testHom j ≫ shearPoint S) * firstPoint v' * (testHom j ≫ a) ≠
      firstPoint v * (testHom j ≫ b) := by
  intro e
  have e' := congrArg matrixOf e
  simp only [matrixOf_mul, matrixOf_comp, matrixOf_shearPoint, matrixOf_firstPoint] at e'
  have key : ∀ l, matrixOf a 1 l ∈ Ideal.span {ϖ} := fun l => by
    have h := congrFun (congrFun e' 0) l
    simp [Matrix.mul_apply, Fin.sum_univ_two, hv, hv'] at h
    refine Ideal.mem_span_singleton.2 ⟨matrixOf b 0 l - y * matrixOf a 0 l, hj ?_⟩
    rw [map_mul, map_sub, map_mul]
    linear_combination h
  refine hϖ (Ideal.span_singleton_eq_top.1 (Ideal.eq_top_of_isUnit_mem _ ?_
    (isUnit_det_matrixOf a)))
  rw [Matrix.det_fin_two]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (key 1)) (Ideal.mul_mem_left _ _ (key 0))

end LanglandsTheory.GLTwoPoints

end
