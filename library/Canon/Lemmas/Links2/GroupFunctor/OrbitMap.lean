import Canon.Lemmas.Links2.GroupFunctor.TensorEnd
import Canon.Published2.GroupFunctor.Coaction
import Canon.Published2.GroupFunctor.Regular

/-!
# The functions on an affine group scheme that vectors of a representation give

Let `W` be a representation of `G = Spec O` and `φ` a linear map from `W` to a module `P`. A vector
`w` of `W` gives the function `x ↦ φ (x w)` on `G` with values in `P`, an element of `O ⊗ P`.

* `Published2.GroupFunctor.orbitFunction W φ`: this function, as a linear map of `w`.
* `Published2.GroupFunctor.rTensor_orbitFunction`: its values.
* `Published2.GroupFunctor.endMul_orbitFunction`: how a group moves it, if `φ` is equivariant.
-/

universe u

noncomputable section

namespace Published2.GroupFunctor

open CategoryTheory TensorProduct AffineGroup Algebra.TensorProduct

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]

section Product

variable {R P : Type u} [CommRing R] [Algebra k R] [AddCommGroup P] [Module k P]

/-- The product of a function with values in `R` and an element of `R ⊗ P`, as a function. -/
theorem assoc_symm_baseMul (x : R ⊗[k] O) (y : R ⊗[k] P) :
    (TensorProduct.assoc k R O P).symm (baseMul x y) =
      x • (includeLeft : R →ₐ[k] R ⊗[k] O).toLinearMap.rTensor P y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
  | tmul r p =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_smul, hx, hx']
    | tmul s f =>
      have e : (s ⊗ₜ[k] f) * (r ⊗ₜ[k] (1 : O)) = (s * r) ⊗ₜ[k] f := by
        rw [tmul_mul_tmul, mul_one]
      rw [baseMul_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, smul_tmul',
        smul_eq_mul]
      exact congrArg (· ⊗ₜ p) e.symm

/-- A map of algebras on the functions and an endomorphism of `R ⊗ P`, applied to a function with
values in `P`. -/
theorem assoc_symm_endMul (a : R ⊗[k] O →ₐ[R] R ⊗[k] O) (b : Module.End R (R ⊗[k] P))
    (t : O ⊗[k] P) : (TensorProduct.assoc k R O P).symm (endMul a.toLinearMap b (1 ⊗ₜ t)) =
      Module.End.baseChangeAlgHom (includeLeft : R →ₐ[k] R ⊗[k] O) b
        (((a.restrictScalars k).comp includeRight).toLinearMap.rTensor P t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | tmul f p =>
    have e : (1 : R) ⊗ₜ[k] (f ⊗ₜ[k] p) = baseMul (1 ⊗ₜ f) (1 ⊗ₜ p) := by rw [baseMul_tmul, one_mul]
    rw [e, endMul_baseMul, assoc_symm_baseMul, LinearMap.rTensor_tmul, baseChangeAlgHom_tmul]
    rfl

end Product

variable (W : Rep (points k O)) {P : Type u} [AddCommGroup P] [Module k P] (φ : W →ₗ[k] P)

/-- The function `x ↦ φ (x w)` on `Spec O` with values in `P`, as a linear map of the vector `w`. -/
def orbitFunction : W →ₗ[k] O ⊗[k] P :=
  φ.lTensor O ∘ₗ W.coaction (U := CommAlgCat.of k O) (Points.of (AlgHom.id k O))

/-- The value at a point `x` is the image of `x w`. -/
theorem rTensor_orbitFunction {S : CommAlgCat.{u} k} (x : (points k O).obj S) (w : W) :
    (Points.hom x).toLinearMap.rTensor P (orbitFunction W φ w) =
      φ.baseChange S (W.act S x (1 ⊗ₜ w)) := by
  have h : W.act S x (1 ⊗ₜ w) = (Points.hom x).toLinearMap.rTensor W
      (W.coaction (U := CommAlgCat.of k O) (Points.of (AlgHom.id k O)) w) :=
    W.act_map (CommAlgCat.ofHom (Points.hom x)) (Points.of (AlgHom.id k O)) w
  rw [h]
  exact (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ _ _) _).trans
    (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor _ _ _).symm _)

/-- The functions of the vectors over `R`, as functions with values in `R ⊗ P`. -/
theorem assoc_symm_baseChange_orbitFunction (R : CommAlgCat.{u} k) (y : R ⊗[k] W) :
    (TensorProduct.assoc k R O P).symm ((orbitFunction W φ).baseChange R y) =
      φ.baseChange (R ⊗[k] O) (W.act (CommAlgCat.of k (R ⊗[k] O)) (Points.of includeRight)
        ((includeLeft : R →ₐ[k] R ⊗[k] O).toLinearMap.rTensor W y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul r w =>
    have e : (includeLeft : R →ₐ[k] R ⊗[k] O).toLinearMap.rTensor W (r ⊗ₜ w) =
        (r ⊗ₜ[k] (1 : O)) • ((1 : R ⊗[k] O) ⊗ₜ w) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
      rfl
    have h := rTensor_orbitFunction W φ (S := CommAlgCat.of k (R ⊗[k] O))
      (Points.of includeRight) w
    rw [e, map_smul, map_smul, ← h, LinearMap.baseChange_tmul]
    generalize orbitFunction W φ w = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero, smul_zero]
    | add y y' hy hy' => simp only [tmul_add, map_add, smul_add, hy, hy']
    | tmul f p =>
      have e' : (r ⊗ₜ[k] (1 : O)) * ((1 : R) ⊗ₜ[k] f) = r ⊗ₜ[k] f := by
        rw [tmul_mul_tmul, mul_one, one_mul]
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, smul_tmul', smul_eq_mul]
      exact congrArg (· ⊗ₜ p) e'.symm

/-- Let `φ` be equivariant for a group functor `H` that acts on `W` through `α`. If the functions on
`Spec O` are translated by `α h` and `b`, and their values are moved by `h`, then the function of
`w` becomes the function of `b w`. -/
theorem endMul_orbitFunction {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ points k O)
    {W : Rep (points k O)} {P : Rep H} (φ : W →ₗ[k] P)
    (hφ : ∀ (S : CommAlgCat.{u} k) (g : H.obj S),
      P.act S g ∘ₗ φ.baseChange S = φ.baseChange S ∘ₗ W.act S (α.app S g))
    (R : CommAlgCat.{u} k) (h : H.obj R) (b : Points k O R) (w : W) :
    endMul (translate (α.app R h) b).toLinearMap (P.act R h) (1 ⊗ₜ orbitFunction W φ w) =
      (orbitFunction W φ).baseChange R (W.act R b (1 ⊗ₜ w)) := by
  refine (TensorProduct.assoc k R O P).symm.injective ?_
  let S : CommAlgCat.{u} k := CommAlgCat.of k (R ⊗[k] O)
  let ι : R ⟶ S := CommAlgCat.ofHom includeLeft
  let a : Points k O R := α.app R h
  let u : Points k O S := Points.of includeRight
  have hP : Module.End.baseChangeAlgHom (includeLeft : R →ₐ[k] R ⊗[k] O) (P.act R h) =
      P.act S (H.map ι h) :=
    (congrArg Units.val (ConcreteCategory.congr_hom (P.ρ.naturality ι) h)).symm
  have hm : ((translate a b).restrictScalars k).comp includeRight = (movedPoint a b).hom :=
    AlgHom.ext fun f => translate_one_tmul a b f
  have hα : α.app S (H.map ι h) = Points.map includeLeft a :=
    ConcreteCategory.congr_hom (α.naturality ι) h
  have hb : (includeLeft : R →ₐ[k] R ⊗[k] O).toLinearMap.rTensor W (W.act R b (1 ⊗ₜ w)) =
      W.act S (Points.map includeLeft b) (1 ⊗ₜ w) := (W.act_map ι b w).symm
  have hx := rTensor_orbitFunction W φ (S := S) (movedPoint a b) w
  have hy : Points.map includeLeft a * movedPoint a b = u * Points.map includeLeft b := by
    rw [movedPoint, mul_assoc, mul_inv_cancel_left]
  rw [assoc_symm_endMul, hm, hP, assoc_symm_baseChange_orbitFunction, hb]
  refine (congrArg _ hx).trans ((LinearMap.congr_fun (hφ S _) _).trans
    (congrArg (φ.baseChange S) ?_))
  rw [hα]
  refine (LinearMap.congr_fun (map_mul (W.act S) _ _).symm _).trans ?_
  exact (LinearMap.congr_fun (congrArg (W.act S) hy) _).trans
    (LinearMap.congr_fun (map_mul (W.act S) _ _) _)

end Published2.GroupFunctor
