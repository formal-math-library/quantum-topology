/-
Vectors of functions with independent values.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Vectors of functions with independent values

Vectors of functions whose values at one point are linearly independent are so over every field of
functions: some minor is not zero.

## Main results

* `LinearIndependent.of_algHom`
-/

/-- **Vectors with independent values** at a point are independent over each field of functions. -/
theorem LinearIndependent.of_algHom {k F R Q : Type*} [Field k] [Field F] [CommRing R] [Algebra k R]
    [CommRing Q] [Algebra F Q] {f : R →+* Q} (hf : Function.Injective f) {p : R →ₐ[k] k} {m n : ℕ}
    {x : Fin m → Fin n → R} (hx : LinearIndependent k fun a i => p (x a i)) :
    LinearIndependent F fun a i => f (x a i) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination k fun a i => p (x a i))
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hx))
  let Z : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun a b => ∑ i, algebraMap k R (L (fun j => if i = j then 1 else 0) b) * x a i
  have hZ : p Z.det = 1 := by
    rw [AlgHom.map_det, ← Matrix.det_one (n := Fin m)]
    refine congrArg _ (Matrix.ext fun a b => ?_)
    have h := congrFun (LinearMap.congr_fun hL (Pi.single a 1)) b
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      L.pi_apply_eq_sum_univ, Finset.sum_apply] at h
    simpa [Z, mul_comm, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine Fintype.linearIndependent_iff.2 fun g hg a => by_contra fun ha => ?_
  have h1 : Matrix.vecMul (fun a => algebraMap F Q (g a)) (f.mapMatrix Z) = 0 := by
    have h : ∀ i, ∑ a, algebraMap F Q (g a) * f (x a i) = 0 := fun i => by
      simpa [Algebra.smul_def] using congrFun hg i
    ext b
    simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Z,
      Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, mul_left_comm (algebraMap F Q _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h]
  have h2 := congrFun (congrArg (Matrix.vecMul · (f.mapMatrix Z).adjugate) h1) a
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul, Matrix.vecMul_smul,
    Matrix.vecMul_one, ← RingHom.map_det, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
  have h3 := hf ((((isUnit_iff_ne_zero.2 ha).map (algebraMap F Q)).mul_left_eq_zero.1 h2).trans
    (map_zero f).symm)
  rw [h3, map_zero] at hZ
  exact zero_ne_one hZ
