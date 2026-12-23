/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopAction

/-!
# Conjugation of loops by root loops

The conjugate of a loop in the Lie algebra by the root point `x_i(f)` is the exponential series of
the bracket with `f ⊗ e_i`.

## Main result

* `HopfAlgebra.CellDatum.toConv_loopForm_truncExp_mul`: **conjugation by a root point.**
-/

noncomputable section

open WithConv LieAlgebra.AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The convolution of two multiples of linear forms. -/
theorem toConv_smulRight_mul_apply (φ ψ : WithConv (H →ₗ[ℂ] ℂ)) (f h : LaurentSeries R) (a : H) :
    (toConv (φ.ofConv.smulRight f) * toConv (ψ.ofConv.smulRight h)).ofConv a =
      (φ * ψ).ofConv a • (f * h) := by
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul a b => simp [smul_smul, mul_comm]

/-- The powers of a loop. -/
theorem pow_toConv_loopForm_apply (f : LaurentSeries R) (ξ : PointDerivation ℂ H) (n : ℕ) (a : H) :
    (toConv (loopForm (f ⊗ₜ ξ)) ^ n).ofConv a =
      (toConv (PointDerivation.toForm ℂ H ξ) ^ n).ofConv a • f ^ n := by
  induction n generalizing a with
  | zero => 
    rw [pow_zero, pow_zero, pow_zero, LinearMap.convOne_apply, LinearMap.convOne_apply,
      Algebra.algebraMap_eq_smul_one]
    rfl
  | succ n ih =>
    have h : toConv (loopForm (f ⊗ₜ ξ)) ^ n =
        toConv ((toConv (PointDerivation.toForm ℂ H ξ) ^ n).ofConv.smulRight (f ^ n)) :=
      WithConv.ofConv_injective (LinearMap.ext ih)
    rw [pow_succ, pow_succ, h, pow_succ, ← toConv_smulRight_mul_apply]
    rfl

/-- The bracket with a loop is the commutator of the convolution. -/
theorem toConv_loopForm_loopAd (f : LaurentSeries R) (ξ : PointDerivation ℂ H)
    (x : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H) :
    toConv (loopForm (loopAd f ξ x)) =
      toConv (loopForm (f ⊗ₜ ξ)) * toConv (loopForm x) -
        toConv (loopForm x) * toConv (loopForm (f ⊗ₜ ξ)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, toConv_add, hx, hy, map_add, toConv_add, mul_add, add_mul,
      add_sub_add_comm]
  | tmul h η =>
    refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
    have h1 := toConv_smulRight_mul_apply (toConv (PointDerivation.toForm ℂ H ξ))
      (toConv (PointDerivation.toForm ℂ H η)) f h a
    have h2 := toConv_smulRight_mul_apply (toConv (PointDerivation.toForm ℂ H η))
      (toConv (PointDerivation.toForm ℂ H ξ)) h f a
    refine Eq.trans ?_ (congrArg₂ (· - ·) h1 h2).symm
    rw [mul_comm h f, ← sub_smul]
    exact congrArg (· • (f * h)) (PointDerivation.toForm_lie ξ η a)

namespace CellDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) (i : ι)

/-- The coefficients of a root homomorphism are the powers of the root vector. -/
theorem coeff_root (a : H) (n : ℕ) : (D.root i a).coeff n =
    (n.factorial : ℂ)⁻¹ * (toConv (PointDerivation.toForm ℂ H (D.rootVector i)) ^ n).ofConv a := by
  have hu := D.isRootHom i
  have hξ : ∀ f, PointDerivation.toForm ℂ H (D.rootVector i) f = (D.root i f).coeff 1 :=
    fun f => rfl
  have hpow : ∀ m, D.root i ((invariantDerivation ℂ H (D.rootVector i))^[m] a) =
      Polynomial.derivative^[m] (D.root i a) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hu.apply_invariantDerivation hξ, ih]
  have h0 := congrArg (fun p => Polynomial.coeff p 0) (hpow n)
  simp only [hu.coeff_zero, iterate_invariantDerivation, counit_formTranslate,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self] at h0
  rw [h0, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- The loop `f ⊗ e_i` in the convolution algebra. -/
def rootForm (f : LaurentSeries R) : WithConv (H →ₗ[ℂ] LaurentSeries R) :=
  toConv (loopForm (f ⊗ₜ D.rootVector i))

/-- The exponential series of a root loop up to a given power. -/
def truncRoot (f : LaurentSeries R) (I : ℕ) : WithConv (H →ₗ[ℂ] LaurentSeries R) :=
  ∑ n ∈ Finset.range I, (n.factorial : ℂ)⁻¹ • D.rootForm i f ^ n

/-- A high power of a root loop vanishes at a function. -/
theorem pow_rootForm_apply_eq_zero (f : LaurentSeries R) {a : H} {n : ℕ}
    (h : (D.root i a).natDegree < n) : (D.rootForm i f ^ n).ofConv a = 0 := by
  have h1 := D.coeff_root i a n
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, eq_comm, mul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.2 n.factorial_ne_zero))] at h1
  rw [rootForm, pow_toConv_loopForm_apply, h1, zero_smul]

/-- The root point is the exponential series of the root loop. -/
theorem toConvForm_x_apply (f : LaurentSeries R) {a : H} {I : ℕ}
    (h : (D.root i a).natDegree < I) :
    (D.x i f).toConvForm.ofConv a = (D.truncRoot i f I).ofConv a := by
  have h1 : (D.x i f).toConvForm.ofConv a = Polynomial.aeval f (D.root i a) := rfl
  rw [h1, Polynomial.aeval_eq_sum_range' h, truncRoot, ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [D.coeff_root, mul_smul, ofConv_smul, LinearMap.smul_apply, rootForm,
    pow_toConv_loopForm_apply]

/-- Products with a root point are those with the exponential series. -/
theorem exists_forall_mul_x_apply (f : LaurentSeries R) (a : H) : ∃ M : ℕ,
    ∀ y : WithConv (H →ₗ[ℂ] LaurentSeries R),
      (∀ n ≥ M, (y * D.rootForm i f ^ n).ofConv a = 0) ∧ ∀ I ≥ M,
        (y * (D.x i f).toConvForm).ofConv a = (y * D.truncRoot i f I).ofConv a ∧
          ((D.x i f).toConvForm * y).ofConv a = (D.truncRoot i f I * y).ofConv a := by
  simp only [LinearMap.convMul_apply]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y => by simp⟩
  | add z w hz hw =>
    obtain ⟨M, hM⟩ := hz
    obtain ⟨M', hM'⟩ := hw
    refine ⟨max M M', fun y => ⟨fun n hn => ?_, fun I hI => ⟨?_, ?_⟩⟩⟩
    · rw [map_add, map_add, (hM y).1 n (le_of_max_le_left hn), (hM' y).1 n (le_of_max_le_right hn),
        add_zero]
    · rw [map_add, map_add, ((hM y).2 I (le_of_max_le_left hI)).1,
        ((hM' y).2 I (le_of_max_le_right hI)).1, map_add, map_add]
    · rw [map_add, map_add, ((hM y).2 I (le_of_max_le_left hI)).2,
        ((hM' y).2 I (le_of_max_le_right hI)).2, map_add, map_add]
  | tmul b c =>
    refine ⟨max (D.root i b).natDegree (D.root i c).natDegree + 1,
      fun y => ⟨fun n hn => ?_, fun I hI => ⟨?_, ?_⟩⟩⟩
    · rw [TensorProduct.map_tmul, D.pow_rootForm_apply_eq_zero i f (by omega),
        TensorProduct.tmul_zero, map_zero]
    · rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
        D.toConvForm_x_apply i f (I := I) (by omega)]
    · rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
        D.toConvForm_x_apply i f (I := I) (by omega)]

/-- **Conjugation by a root point** is the exponential series of the bracket with the root loop. -/
theorem toConv_loopForm_truncExp_mul (f : LaurentSeries R)
    {x : LaurentSeries R ⊗[ℂ] PointDerivation ℂ H} {N I : ℕ}
    (hx : (loopAd f (D.rootVector i) ^ N) x = 0) (hI : N ≤ I) :
    toConv (loopForm (Module.End.truncExp (loopAd f (D.rootVector i)) I x)) *
        (D.x i f).toConvForm = (D.x i f).toConvForm * toConv (loopForm x) := by
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  obtain ⟨M, hM⟩ := D.exists_forall_mul_x_apply i f a
  have hI' : Module.End.truncExp (loopAd f (D.rootVector i)) I x =
      Module.End.truncExp (loopAd f (D.rootVector i)) (I + M) x := by
    rw [Module.End.truncExp_apply, Module.End.truncExp_apply, Finset.sum_range_add,
      left_eq_add]
    exact Finset.sum_eq_zero fun n _ => by
      rw [Module.End.pow_map_zero_of_le (by omega) hx, smul_zero]
  set E := D.rootForm i f with hE
  let W := WithConv (H →ₗ[ℂ] LaurentSeries R)
  let B : (LaurentSeries R ⊗[ℂ] PointDerivation ℂ H) →ₗ[ℂ] W →ₗ[ℂ] W :=
    LinearMap.mul ℂ W ∘ₗ (WithConv.linearEquiv ℂ _).symm.toLinearMap ∘ₗ loopForm
  let S : Submodule ℂ W := LinearMap.ker ((LinearMap.applyₗ a) ∘ₗ
    (WithConv.linearEquiv ℂ (H →ₗ[ℂ] LaurentSeries R)).toLinearMap)
  have key := Module.End.truncExp_bilin_sub_mem B (DA := loopAd f (D.rootVector i))
    (DV := LinearMap.mulLeft ℂ E) (DW := LinearMap.mulLeft ℂ E) (fun x u => ?_) x 1 S (I + M)
    fun m n hmn => ?_
  · have hp : ∀ u : W, Module.End.truncExp (LinearMap.mulLeft ℂ E) (I + M) u =
        D.truncRoot i f (I + M) * u := fun u => by
      rw [Module.End.truncExp_apply, truncRoot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, smul_mul_assoc]
    rw [hp, hp, mul_one] at key
    rw [hI', ((hM _).2 (I + M) (by omega)).1, ((hM _).2 (I + M) (by omega)).2]
    refine sub_eq_zero.1 (Eq.trans ?_ (LinearMap.mem_ker.1 key))
    simp [B, W]
  · change E * (toConv (loopForm x) * u) = toConv (loopForm (loopAd f (D.rootVector i) x)) * u +
      toConv (loopForm x) * (E * u)
    rw [toConv_loopForm_loopAd, hE, rootForm, sub_mul, mul_assoc, mul_assoc, sub_add_cancel]
  · rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one]
    rcases lt_or_ge m N with hm | hm
    · exact (hM _).1 n (by omega)
    · rw [Module.End.pow_map_zero_of_le hm hx, map_zero, LinearMap.zero_apply]
      exact zero_mem S

end CellDatum

end HopfAlgebra
