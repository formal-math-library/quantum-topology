/-
Automorphisms of modules of affine sl(N) over matrices of Laurent series.
-/
import Canon.Lemmas.ConformalBlock.Integrable.HighestVectors
import Canon.Lemmas.ConformalBlock.Integrable.SlModule
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.ConformalBlock.Propagation.Loops
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Loops of matrices acting on a module

A matrix of determinant one over the Laurent series acts on the affine Lie algebra by conjugation,
up to central terms.  An automorphism of a module lies over the matrix if it carries the action of
a loop to that of its conjugate, up to a scalar.  These automorphisms compose, and the exponential
of a loop of a root matrix lies over a transvection.

## Main definitions

* `LaszloLoops.matrixLoop`, `LaszloLoops.matrixAction`: a matrix of Laurent series as a loop, and
  its action on a module.
* `LaszloLoops.eulerMatrix`, `LaszloLoops.residueForm`: derivatives and residues of such matrices.
* `LaszloLoops.IsLoopOperator`: the automorphisms over a matrix of determinant one.

## Main results

* `LaszloLoops.matrixAction_commutator`: the commutator of two actions.
* `LaszloLoops.isLoopOperator_transvection`: exponentials of root loops.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {N : ℕ} [NeZero N]

/-- A matrix of Laurent series as a loop of traceless matrices, through its traceless part. -/
def matrixLoop :
    Matrix (Fin N) (Fin N) (LaurentSeries ℂ) →ₗ[ℂ] LaurentSeries ℂ ⊗[ℂ] sl (Fin N) ℂ :=
  ∑ i, ∑ j, ((TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin N) ℂ)).flip
    (slProjection (Matrix.single i j 1))).comp (Matrix.entryLinearMap ℂ (LaurentSeries ℂ) i j)

/-- The loop of a matrix, entry by entry. -/
theorem matrixLoop_apply (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    matrixLoop X = ∑ i, ∑ j, X i j ⊗ₜ slProjection (Matrix.single i j 1) := by
  simp [matrixLoop]

/-- The loop of a single entry. -/
theorem matrixLoop_single (i j : Fin N) (f : LaurentSeries ℂ) :
    matrixLoop (Matrix.single i j f) = f ⊗ₜ slProjection (Matrix.single i j 1) := by
  rw [matrixLoop_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · simp
  · intro l _ hl
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [hl.symm]
  · simp

/-- The loop of a multiple of a traceless matrix. -/
theorem matrixLoop_map (f : LaurentSeries ℂ) (x : sl (Fin N) ℂ) :
    matrixLoop (x.1.map fun a => a • f) = f ⊗ₜ x := by
  have hx : x = ∑ i, ∑ j, x.1 i j • slProjection (Matrix.single i j 1) := by
    conv_lhs => rw [← slProjection_apply_sl x,
      Matrix.matrix_eq_sum_single (x : Matrix (Fin N) (Fin N) ℂ)]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  conv_rhs => rw [hx]
  simp only [matrixLoop_apply, Matrix.map_apply, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

/-- The projection to traceless matrices respects brackets. -/
theorem slProjection_lie_slProjection (A B : Matrix (Fin N) (Fin N) ℂ) :
    ⁅slProjection A, slProjection B⁆ = slProjection (A * B - B * A) := by
  ext1
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  simp only [slProjection, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, mul_sub, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self,
    mul_zero, zero_smul, sub_zero, smul_sub]
  module

/-- The loop of a product of single entries. -/
theorem matrixLoop_single_mul_single (i j l m : Fin N) (f h : LaurentSeries ℂ) :
    matrixLoop (Matrix.single i j f * Matrix.single l m h) =
      (f * h) ⊗ₜ slProjection (Matrix.single i j 1 * Matrix.single l m 1) := by
  rcases eq_or_ne j l with rfl | hjl
  · rw [Matrix.single_mul_single_same, matrixLoop_single, Matrix.single_mul_single_same, one_mul]
  · rw [Matrix.single_mul_single_of_ne (h := hjl), Matrix.single_mul_single_of_ne (h := hjl),
      map_zero, map_zero, TensorProduct.tmul_zero]

/-- The loop of a commutator of single entries. -/
theorem matrixLoop_single_sub (i j l m : Fin N) (f h : LaurentSeries ℂ) :
    matrixLoop (Matrix.single i j f * Matrix.single l m h -
        Matrix.single l m h * Matrix.single i j f) =
      (f * h) ⊗ₜ ⁅slProjection (K := ℂ) (Matrix.single i j 1),
        slProjection (Matrix.single l m 1)⁆ := by
  rw [slProjection_lie_slProjection, map_sub, matrixLoop_single_mul_single,
    matrixLoop_single_mul_single, mul_comm h f, map_sub, TensorProduct.tmul_sub]

variable {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : LevelModule (slTraceForm_lieInvariant N) (slTraceForm_isSymm N) ℓ M)

/-- The action of the loop of a matrix of Laurent series. -/
def matrixAction : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) →ₗ[ℂ] Module.End ℂ M :=
  (ρ.toLieHom.toLinearMap.comp (loop _ _)).comp matrixLoop

/-- The derivative `t d/dt` of a matrix of Laurent series. -/
def eulerMatrix : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) →ₗ[ℂ]
    Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
  (LaurentSeries.eulerDerivation ℂ).toLinearMap.mapMatrix

/-- The residue `Res tr (Y dX)` of two matrices of Laurent series. -/
def residueForm (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : ℂ :=
  (eulerMatrix X * Y).trace.coeff 0

omit [NeZero N] in
/-- The trace of a single entry. -/
theorem trace_single (i j : Fin N) {R : Type*} [AddCommMonoid R] (f : R) :
    (Matrix.single i j f).trace = if i = j then f else 0 := by
  split_ifs with h
  · rw [h, Matrix.trace_single_eq_same]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h]

omit [NeZero N] in
/-- The residue of two single entries. -/
theorem residueForm_single (i j l m : Fin N) (f h : LaurentSeries ℂ) :
    residueForm (Matrix.single i j f) (Matrix.single l m h) =
      if j = l ∧ i = m then LaurentSeries.residuePairing ℂ f h else 0 := by
  rw [residueForm, show eulerMatrix (Matrix.single i j f) =
    Matrix.single i j (LaurentSeries.eulerDerivation ℂ f) from Matrix.map_single ..]
  rcases eq_or_ne j l with rfl | hjl
  · rw [Matrix.single_mul_single_same, trace_single]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨rfl, h1⟩ h2
    · exact absurd h2.2 h1
    · rfl
  · rw [Matrix.single_mul_single_of_ne (h := hjl), if_neg fun h => hjl h.1]
    simp

/-- The trace form of two projected matrix units. -/
theorem slTraceForm_slProjection_single (i j l m : Fin N) :
    slTraceForm N (slProjection (Matrix.single i j 1)) (slProjection (Matrix.single l m 1)) =
      (if j = l ∧ i = m then 1 else 0) -
        (N : ℂ)⁻¹ * ((if i = j then 1 else 0) * if l = m then 1 else 0) := by
  rw [show slTraceForm N (slProjection (Matrix.single i j 1)) (slProjection (Matrix.single l m 1)) =
    _ from traceForm_slProjection_single _ _ _]
  simp only [slProjection, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.smul_apply,
    trace_single, Matrix.single_apply, Matrix.one_apply, smul_eq_mul]
  simp only [and_comm (a := i = m), eq_comm (a := m), mul_assoc]

/-- The commutator of the actions of two matrices is the action of their commutator, up to a
scalar, the residue of the matrices less that of their traces. -/
theorem matrixAction_commutator (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    matrixAction ρ X * matrixAction ρ Y - matrixAction ρ Y * matrixAction ρ X =
      matrixAction ρ (X * Y - Y * X) + (ℓ * (residueForm X Y -
        (N : ℂ)⁻¹ * LaurentSeries.residuePairing ℂ X.trace Y.trace)) • 1 := by
  induction X using Matrix.induction_on' with
  | h_zero => simp [residueForm]
  | h_add X X' hX hX' =>
    rw [map_add, add_mul, mul_add, add_sub_add_comm, hX, hX', add_mul, mul_add, add_sub_add_comm,
      map_add, residueForm, residueForm, residueForm, map_add, add_mul, Matrix.trace_add,
      Matrix.trace_add, map_add, HahnSeries.coeff_add, LinearMap.add_apply]
    module
  | h_std_basis i j f =>
    induction Y using Matrix.induction_on' with
    | h_zero => simp [residueForm]
    | h_add Y Y' hY hY' =>
      rw [map_add, add_mul, mul_add, add_sub_add_comm, hY, hY', add_mul, mul_add,
        add_sub_add_comm, map_add, residueForm, residueForm, residueForm, mul_add, Matrix.trace_add,
        Matrix.trace_add, map_add, HahnSeries.coeff_add]
      module
    | h_std_basis l m h =>
      have key := Propagation.comm_loop ρ f h (slProjection (Matrix.single i j 1))
        (slProjection (Matrix.single l m 1))
      rw [← matrixLoop_single, ← matrixLoop_single, ← matrixLoop_single_sub] at key
      refine key.trans (congrArg₂ (· + ·) rfl (congrArg (· • 1) ?_))
      rw [slTraceForm_slProjection_single, residueForm_single, trace_single, trace_single]
      split_ifs <;> simp only [map_zero, LinearMap.zero_apply, mul_zero, mul_one] <;> ring

/-- The commutator of the actions of two matrices is the action of their commutator, up to a
scalar. -/
theorem exists_matrixAction_commutator (X Y : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    ∃ c : ℂ, matrixAction ρ X * matrixAction ρ Y - matrixAction ρ Y * matrixAction ρ X =
      matrixAction ρ (X * Y - Y * X) + c • 1 :=
  ⟨_, matrixAction_commutator ρ X Y⟩

/-- The automorphism `T` of the module lies over the matrix `B` of Laurent series: it carries the
loop of `X` to that of `B X B⁻¹`, up to a scalar. -/
def IsLoopOperator (B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) (T : M ≃ₗ[ℂ] M) :
    Prop :=
  ∀ X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), ∃ c : ℂ, ∀ u,
    T (matrixAction ρ X u) = matrixAction ρ (B.1 * X * (B⁻¹).1) (T u) + c • T u

variable {ρ}

/-- The identity lies over the unit matrix. -/
theorem isLoopOperator_one : IsLoopOperator ρ 1 (LinearEquiv.refl ℂ M) :=
  fun X => ⟨0, fun u => by simp⟩

/-- Automorphisms over matrices compose. -/
theorem IsLoopOperator.mul {B B' : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    {T T' : M ≃ₗ[ℂ] M} (hT : IsLoopOperator ρ B T) (hT' : IsLoopOperator ρ B' T') :
    IsLoopOperator ρ (B * B') (T'.trans T) := fun X => by
  obtain ⟨c', hc'⟩ := hT' X
  obtain ⟨c, hc⟩ := hT (B'.1 * X * (B'⁻¹).1)
  refine ⟨c + c', fun u => ?_⟩
  rw [LinearEquiv.trans_apply, hc', map_add, hc, map_smul, LinearEquiv.trans_apply, add_smul,
    ← add_assoc, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  simp only [mul_assoc]

/-- The inverse lies over the inverse matrix. -/
theorem IsLoopOperator.symm {B : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    {T : M ≃ₗ[ℂ] M} (hT : IsLoopOperator ρ B T) : IsLoopOperator ρ B⁻¹ T.symm := fun X => by
  obtain ⟨c, hc⟩ := hT ((B⁻¹).1 * X * B.1)
  have hX : B.1 * ((B⁻¹).1 * X * B.1) * (B⁻¹).1 = X := by
    rw [show B.1 * ((B⁻¹).1 * X * B.1) * (B⁻¹).1 = (B.1 * (B⁻¹).1) * X * (B.1 * (B⁻¹).1) by
      simp only [mul_assoc], ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    simp
  refine ⟨-c, fun u => T.injective ?_⟩
  have h := hc (T.symm u)
  rw [hX, T.apply_symm_apply] at h
  rw [T.apply_symm_apply, inv_inv, map_add, map_smul, T.apply_symm_apply, h, neg_smul,
    add_neg_cancel_right]

/-- The action of a matrix with one entry off the diagonal. -/
theorem matrixAction_single {i j : Fin N} (hij : i ≠ j) (f : LaurentSeries ℂ) :
    matrixAction ρ (Matrix.single i j f) = ρ.toLieHom (loop _ _ (f ⊗ₜ single i j hij (1 : ℂ))) := by
  rw [← slProjection_single_of_ne hij, ← matrixLoop_single]
  rfl

/-- The actions of two multiples of a root matrix commute. -/
theorem matrixAction_single_commute {i j : Fin N} (hij : i ≠ j) (f h : LaurentSeries ℂ) :
    Commute (matrixAction ρ (Matrix.single i j f)) (matrixAction ρ (Matrix.single i j h)) := by
  have key := Propagation.comm_loop ρ f h (single i j hij (1 : ℂ)) (single i j hij (1 : ℂ))
  rw [lie_self, TensorProduct.tmul_zero, map_zero, map_zero, show slTraceForm N
    (single i j hij (1 : ℂ)) (single i j hij (1 : ℂ)) = 0 from
      (LieSubalgebra.matrixTraceForm_apply _ _ _).trans (by
        rw [val_single, Matrix.single_mul_single_of_ne (h := hij.symm), Matrix.trace_zero]),
    zero_mul, zero_mul, zero_smul, add_zero, sub_eq_zero] at key
  rw [matrixAction_single hij, matrixAction_single hij]
  exact key

/-- **The exponential of a root loop lies over a transvection.** -/
theorem isLoopOperator_transvection {i j : Fin N} (hij : i ≠ j) (f : LaurentSeries ℂ)
    (hD : ∀ u, ∃ n, (ρ.toLieHom (loop _ _ (f ⊗ₜ single i j hij (1 : ℂ))) ^ n) u = 0) :
    IsLoopOperator ρ (Matrix.SpecialLinearGroup.transvection hij f)
      (Module.End.locExpEquiv (ρ.toLieHom (loop _ _ (f ⊗ₜ single i j hij (1 : ℂ)))) hD) := by
  intro X
  revert hD
  rw [← matrixAction_single hij]
  intro hD
  set Y := Matrix.single i j f
  set D := matrixAction ρ Y
  have hYY : Y * Y = 0 := Matrix.single_mul_single_of_ne (h := hij.symm) ..
  have hYXY : Y * X * Y = Matrix.single i j (f * X j i * f) := Matrix.single_mul_mul_single ..
  obtain ⟨c₁, h₁⟩ := exists_matrixAction_commutator ρ Y X
  obtain ⟨c₂, h₂⟩ := exists_matrixAction_commutator ρ Y (Y * X - X * Y)
  have hZ : Y * (Y * X - X * Y) - (Y * X - X * Y) * Y = -((2 : ℂ) • (Y * X * Y)) := by
    rw [mul_sub, sub_mul, ← mul_assoc, hYY, zero_mul, mul_assoc X, hYY, mul_zero, ← mul_assoc]
    module
  have hB : (Matrix.SpecialLinearGroup.transvection hij f).1 * X *
      ((Matrix.SpecialLinearGroup.transvection hij f)⁻¹).1 =
        X + (Y * X - X * Y) + (2 : ℂ)⁻¹ • -((2 : ℂ) • (Y * X * Y)) := by
    rw [Matrix.SpecialLinearGroup.transvection_inv, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.SpecialLinearGroup.transvection_coe, ← Matrix.single_neg, smul_neg,
      inv_smul_smul₀ two_ne_zero]
    change (1 + Y) * X * (1 + -Y) = _
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.mul_neg]
    abel
  rw [hZ] at h₂
  have h₃ : D * matrixAction ρ (-((2 : ℂ) • (Y * X * Y))) -
      matrixAction ρ (-((2 : ℂ) • (Y * X * Y))) * D = 0 := by
    rw [hYXY, map_neg, map_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      (matrixAction_single_commute hij f (f * X j i * f)).eq, sub_self]
  refine ⟨c₁ + (2 : ℂ)⁻¹ * c₂, fun u => ?_⟩
  obtain ⟨n, hn⟩ := hD u
  have key := expSum_apply_apply (LieHom.id : Module.End ℂ M →ₗ⁅ℂ⁆ Module.End ℂ M) (f := D)
    (x := matrixAction ρ X) (y := matrixAction ρ (Y * X - X * Y) + c₁ • 1)
    (z := matrixAction ρ (-((2 : ℂ) • (Y * X * Y))) + c₂ • 1) h₁ (by
      rw [LieRing.of_associative_ring_bracket, mul_add, add_mul, add_sub_add_comm, h₂]
      simp) (by
      rw [LieRing.of_associative_ring_bracket, mul_add, add_mul, add_sub_add_comm, h₃]
      simp) hn
  have hu : ∀ w, Module.End.locExpEquiv D hD w = expSum D w := fun _ => rfl
  rw [hB, map_add, map_add, map_smul, hu, hu]
  refine key.trans ?_
  simp only [LieHom.coe_id, id_eq, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, smul_add, smul_smul]
  module

end LaszloLoops
