import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Derivation

/-!
# The braided adjoint action of a generator

The braided commutator with a generator of the free algebra; its iterates on another generator
give the Serre elements.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.adL`: `u ↦ x i * u - σ i u * x i`.
* `GarsideBaxter.FiniteGeneration.Pointed.adString`: its `n`-th iterate on a generator, which for
  `n = 1 - a i j` is the Serre element.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.scaleHom_adString`: the eigenvalue of a scaling.
* `GarsideBaxter.FiniteGeneration.Pointed.rightD_adL`: the right derivation at `i` passes through.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] (q : ι → ι → k) (i : ι)

/-- The braided adjoint action of the `i`-th generator. -/
def adL : FreeAlgebra k ι →ₗ[k] FreeAlgebra k ι :=
  LinearMap.mulLeft k (FreeAlgebra.ι k i) -
    LinearMap.mulRight k (FreeAlgebra.ι k i) ∘ₗ (scaleHom (q i)).toLinearMap

/-- The `n`-th braided adjoint of the `i`-th generator on the `j`-th. -/
def adString (j : ι) : ℕ → FreeAlgebra k ι
  | 0 => FreeAlgebra.ι k j
  | n + 1 => adL q i (adString j n)

/-- The adjoint is a braided commutator with the generator. -/
theorem adL_apply (u : FreeAlgebra k ι) :
    adL q i u = FreeAlgebra.ι k i * u - scaleHom (q i) u * FreeAlgebra.ι k i := rfl

/-- The eigenvalue of a scaling on a string. -/
theorem scaleHom_adString (c : ι → k) (j : ι) (n : ℕ) :
    scaleHom c (adString q i j n) = (c i ^ n * c j) • adString q i j n := by
  induction n with
  | zero => simp [adString]
  | succ n ih =>
    rw [adString, adL_apply, map_sub, map_mul, map_mul, scaleHom_comm c (q i), ih, map_smul,
      scaleHom_ι, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c i ^ n * c j) (c i),
      ← smul_sub]
    congr 1
    ring

/-- The right derivation at `i` passes through the adjoint up to the scalar `q i i`. -/
theorem rightD_adL [DecidableEq ι] (u : FreeAlgebra k ι) :
    rightD q i (adL q i u) = FreeAlgebra.ι k i * rightD q i u -
      (q i i * q i i) • (scaleHom (q i) (rightD q i u) * FreeAlgebra.ι k i) := by
  simp only [adL_apply, map_sub, rightD_mul, rightD_ι, if_true, one_mul, mul_one, scaleHom_ι,
    rightD_scaleHom, mul_smul_comm, smul_mul_assoc, smul_smul]
  abel

end GarsideBaxter.FiniteGeneration.Pointed
