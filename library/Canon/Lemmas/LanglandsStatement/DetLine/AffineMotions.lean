import Canon.ClassicalLanglands.AdjointComodule
import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PointEval
import Canon.Lemmas.ClassicalLanglands.SemidirectWeights
import Mathlib.LinearAlgebra.Determinant

/-!
# The adjoint determinant of the group of affine motions of the line

The group `𝔾ₘ ⋉ 𝔾ₐ` of the motions `x ↦ t x + a` is not unimodular: the point `t = 2` acts on
the Lie algebra with determinant `2`.

## Main results

* `HopfAlgebra.AffineMotions.det_pointOp_scaling`: the determinant.
-/

noncomputable section

open TensorProduct WithConv

namespace HopfAlgebra.AffineMotions

variable (k : Type) [Field k]

/-- The functions on the group of affine motions of the line. -/
abbrev CoordRing : Type := SemidirectWeights.CoordRing k fun _ : Fin 1 => (1 : ℤ)

open SemidirectWeights (tpow x)

instance : Algebra.FiniteType k (CoordRing k) :=
  haveI : Algebra.FinitePresentation k (CoordRing k) := Algebra.Smooth.finitePresentation
  inferInstance

variable {k}

/-- The universal conjugate of a point, at the generators. -/
theorem conjugationAlgHom_generators :
    conjugationAlgHom k (CoordRing k) (tpow 1) = tpow 1 ⊗ₜ 1 ∧
      conjugationAlgHom k (CoordRing k) (x 0) =
        1 ⊗ₜ x 0 + x 0 ⊗ₜ tpow 1 - tpow 1 ⊗ₜ x 0 := by
  let H := CoordRing k
  let R : Points k H (H ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  let L : Points k H (H ⊗[k] H) := Points.ofAlgHom k H Algebra.TensorProduct.includeLeft
  have hR : ∀ a : H, R.val.ofConv a = 1 ⊗ₜ a := fun a => by
    rw [show R.val = toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) from
      Points.val_ofAlgHom _]
    rfl
  have hL : ∀ a : H, L.val.ofConv a = a ⊗ₜ 1 := fun a => by
    rw [show L.val = toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) from
      Points.val_ofAlgHom _]
    rfl
  have h1 : ∀ a : H, (R.val * (R⁻¹).val).ofConv a =
      algebraMap k _ (Coalgebra.counit (R := k) a) := fun a =>
    (congrArg (fun f : WithConv (H →ₐ[k] H ⊗[k] H) => f.ofConv a) R.mul_inv).trans
      (HopfPoint.one_apply a)
  have it : (1 : H) ⊗ₜ tpow 1 * (R⁻¹).val.ofConv (tpow 1) = 1 := by
    have h := (SemidirectWeights.mul_apply_tpow R.val (R⁻¹).val 1).symm.trans (h1 (tpow 1))
    rw [hR, SemidirectWeights.counit_tpow, map_one] at h
    exact h
  have ix : (1 : H) ⊗ₜ x 0 + (1 : H) ⊗ₜ tpow 1 * (R⁻¹).val.ofConv (x 0) = 0 := by
    have h := (SemidirectWeights.mul_apply_x R.val (R⁻¹).val 0).symm.trans (h1 (x 0))
    rw [hR, hR, SemidirectWeights.counit_x, map_zero] at h
    exact h
  constructor
  · show (R.val * L.val * (R⁻¹).val).ofConv (tpow 1) = _
    rw [SemidirectWeights.mul_apply_tpow, SemidirectWeights.mul_apply_tpow, hR, hL]
    calc _ = (tpow 1 ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ tpow 1 * (R⁻¹).val.ofConv (tpow 1)) := by ring
      _ = _ := by rw [it, mul_one]
  · show (R.val * L.val * (R⁻¹).val).ofConv (x 0) = _
    rw [SemidirectWeights.mul_apply_x, SemidirectWeights.mul_apply_x, SemidirectWeights.mul_apply_tpow, hR, hR, hL, hL]
    have e : (1 : H) ⊗ₜ tpow 1 * (R⁻¹).val.ofConv (x 0) = -((1 : H) ⊗ₜ[k] x 0) := by
      linear_combination ix
    calc _ = (1 : H) ⊗ₜ[k] x 0 + (1 : H) ⊗ₜ tpow 1 * x 0 ⊗ₜ (1 : H) +
          tpow 1 ⊗ₜ (1 : H) * ((1 : H) ⊗ₜ tpow 1 * (R⁻¹).val.ofConv (x 0)) := by ring
      _ = _ := by
        rw [e, mul_neg, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        simp only [one_mul, mul_one]
        abel

/-- A point acting on a tangent vector, evaluated at a function. -/
theorem toForm_pointOp (g : WithConv (CoordRing k →ₐ[k] k))
    (ξ : PointDerivation k (CoordRing k)) (f : CoordRing k) :
    PointDerivation.toForm k _ (ClassicalLanglands.pointOp (adjointComodule k (CoordRing k)) g ξ) f =
      g.ofConv (conjugatedForm ξ f) := by
  rw [← evalTensor_adjointCoact]
  show PointDerivation.toForm k _ (TensorProduct.rid k (PointDerivation k (CoordRing k))
    (g.ofConv.toLinearMap.lTensor _ (adjointCoact k (CoordRing k) ξ))) f = _
  induction adjointCoact k (CoordRing k) ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul η a => simp [mul_comm]
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz]

/-- Tangent vectors in their values at the two generators. -/
def coordinates : PointDerivation k (CoordRing k) →ₗ[k] Fin 2 → k :=
  LinearMap.pi ![LinearMap.applyₗ (tpow 1) ∘ₗ PointDerivation.toForm k _,
    LinearMap.applyₗ (x 0) ∘ₗ PointDerivation.toForm k _]

/-- The cocharacter `s ↦ (x ↦ s x)`, differentiated. -/
def torusTangent : PointDerivation k (CoordRing k) :=
  PointDerivation.mk (BorelTorus.cocharacterForm (AddMonoidHom.id ℤ) ∘ₗ
      (SemidirectWeights.torusAlgHom k fun _ : Fin 1 => (1 : ℤ)).toLinearMap) fun a b => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      BorelTorus.cocharacterForm_mul]
    have hc : ∀ a, Coalgebra.counit (R := k) (SemidirectWeights.torusAlgHom k (fun _ : Fin 1 =>
        (1 : ℤ)) a) = Coalgebra.counit (R := k) a := fun a =>
      CoalgHomClass.counit_comp_apply (SemidirectWeights.torus k fun _ : Fin 1 => (1 : ℤ)) a
    simp [hc]

/-- The values at the generators are coordinates on the Lie algebra. -/
theorem coordinates_bijective : Function.Bijective (coordinates (k := k)) := by
  refine ⟨fun ξ η h => SemidirectWeights.derivation_ext (congrFun h 0) fun i => ?_, fun c => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact congrFun h 1
  · refine ⟨c 0 • torusTangent + c 1 • SemidirectWeights.unitTangent 0, funext fun i => ?_⟩
    fin_cases i <;>
      simp [coordinates, torusTangent, SemidirectWeights.torusAlgHom_tpow,
        SemidirectWeights.torusAlgHom_x, SemidirectWeights.unitTangent_x,
        SemidirectWeights.unitTangent_tpow]
    rw [show (LaurentPolynomial.T 1 : LaurentPolynomial k) = AddMonoidAlgebra.single (1 : ℤ) 1 from
      rfl, BorelTorus.cocharacterForm_single]
    simp

/-- The motion `x ↦ 2 x`. -/
def scaling [CharZero k] : WithConv (CoordRing k →ₐ[k] k) :=
  toConv (SemidirectWeights.lift (Units.mk0 2 two_ne_zero) 0)

/-- **The determinant of the adjoint action of a scaling.** -/
theorem det_pointOp_scaling [CharZero k] :
    LinearMap.det (ClassicalLanglands.pointOp (adjointComodule k (CoordRing k)) (scaling (k := k))) =
      (2 : k) := by
  let e := LinearEquiv.ofBijective (coordinates (k := k)) coordinates_bijective
  let A : PointDerivation k (CoordRing k) →ₗ[k] PointDerivation k (CoordRing k) :=
    ClassicalLanglands.pointOp (adjointComodule k (CoordRing k)) (scaling (k := k))
  have h : ∀ c, coordinates (A (e.symm c)) =
      Matrix.toLin' (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) k) c := fun c => by
    obtain ⟨ξ, rfl⟩ := e.surjective c
    rw [e.symm_apply_apply]
    funext i
    fin_cases i
    · show PointDerivation.toForm k _ (ClassicalLanglands.pointOp (adjointComodule k (CoordRing k)) scaling ξ) (tpow 1) = _
      rw [toForm_pointOp, conjugatedForm_apply, conjugationAlgHom_generators.1]
      simp [e, coordinates, Matrix.toLin'_apply, PointDerivation.toForm_one, scaling]
      rfl
    · show PointDerivation.toForm k _ (ClassicalLanglands.pointOp (adjointComodule k (CoordRing k)) scaling ξ) (x 0) = _
      rw [toForm_pointOp, conjugatedForm_apply, conjugationAlgHom_generators.2]
      simp [e, coordinates, Matrix.toLin'_apply, PointDerivation.toForm_one, scaling, mul_comm]
      rfl
  have hA : (e.toLinearMap ∘ₗ A) ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) k) := LinearMap.ext h
  show LinearMap.det A = 2
  rw [← LinearMap.det_conj A e, LinearMap.comp_assoc] at *
  rw [hA, LinearMap.det_toLin', Matrix.det_fin_two_of]
  norm_num

end HopfAlgebra.AffineMotions

end
