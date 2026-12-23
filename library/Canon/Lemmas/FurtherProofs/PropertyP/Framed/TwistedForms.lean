/-
The symmetries of the deformation operator on the values of forms: conjugation by the quaternions
of a twist, and multiplication of the form part by quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms.Basic

/-!
# Symmetries of the deformation operator

The values of forms are four quaternions.  A linear map of the quaternions, applied to each of the
four, commutes with the symbol of the deformation operator, and conjugation by the quaternions of a
twist carries the part of order zero along.  The four quaternions are also the coefficients of a
quaternion, the form part; multiplying it from the left commutes with the symbol.

## Main definitions

* `FurtherProofs.PropertyP.mapForm T`: the linear map `T` applied to each coefficient.
* `FurtherProofs.PropertyP.twistForm q g`: conjugation by the quaternion `q g`.
* `FurtherProofs.PropertyP.imaginaryForms`: the values with imaginary coefficients.
* `FurtherProofs.PropertyP.formLeft s`: left multiplication of the form part by `s`.

## Main results

* `FurtherProofs.PropertyP.deformationSymbol_mapForm`,
  `FurtherProofs.PropertyP.deformationSymbol_formLeft`: the symbol commutes with both.
* `FurtherProofs.PropertyP.deformationPotential_smul`: the part of order zero is carried along.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The symbol commutes with linear maps of the coefficients. -/
theorem deformationSymbol_mapForm (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (k : Fin 4) (a : FormSpace) :
    deformationSymbol k (mapForm T a) = mapForm T (deformationSymbol k a) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · simp only [mapForm_apply, deformationSymbol_apply_succ, selfDual, map_add, map_sub]
    split_ifs <;> simp

/-- The forms with imaginary coefficients. -/
def imaginaryForms : Submodule ℝ FormSpace where
  carrier := {a | ∀ i, (a i).re = 0}
  add_mem' {a b} ha hb i := by
    show (a i + b i).re = 0
    rw [Quaternion.re_add, ha i, hb i, add_zero]
  zero_mem' _ := rfl
  smul_mem' c a ha i := by
    show (c • a i).re = 0
    rw [Quaternion.re_smul, ha i, smul_zero]

theorem mem_imaginaryForms {a : FormSpace} : a ∈ imaginaryForms ↔ ∀ i, (a i).re = 0 := Iff.rfl

/-- The symbol preserves the forms with imaginary coefficients. -/
theorem deformationSymbol_mem_imaginaryForms (k : Fin 4) {a : FormSpace} (ha : a ∈ imaginaryForms) :
    deformationSymbol k a ∈ imaginaryForms := fun i => by
  refine Fin.cases (ha k) (fun i => ?_) i
  rw [deformationSymbol_apply_succ]
  simp only [selfDual, Quaternion.re_add, Quaternion.re_sub]
  split_ifs <;> simp [ha _]

/-- Left multiplication of the form part by the quaternion `s`: the four coefficients are those of
the product of `s` with a quaternion with these coefficients. -/
def formLeft (s : ℍ[ℝ]) : FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2
        ![s.re • a 0 - s.imI • a 1 - s.imJ • a 2 - s.imK • a 3,
          s.re • a 1 + s.imI • a 0 + s.imJ • a 3 - s.imK • a 2,
          s.re • a 2 - s.imI • a 3 + s.imJ • a 0 + s.imK • a 1,
          s.re • a 3 + s.imI • a 2 - s.imJ • a 1 + s.imK • a 0]
      map_add' := fun a b => by
        ext i : 1
        fin_cases i <;> simp <;> module
      map_smul' := fun c a => by
        ext i : 1
        fin_cases i <;> simp <;> module }

/-- **The symbol commutes with left multiplication of the form part.** -/
theorem deformationSymbol_formLeft (s : ℍ[ℝ]) (k : Fin 4) (a : FormSpace) :
    deformationSymbol k (formLeft s a) = formLeft s (deformationSymbol k a) := by
  have h : ∀ b : FormSpace, deformationSymbol k b = WithLp.toLp 2
      ![b k, (if k = 0 then b 1 else 0) - (if k = 1 then b 0 else 0) +
          ((if k = 2 then b 3 else 0) - if k = 3 then b 2 else 0),
        (if k = 0 then b 2 else 0) - (if k = 2 then b 0 else 0) +
          ((if k = 3 then b 1 else 0) - if k = 1 then b 3 else 0),
        (if k = 0 then b 3 else 0) - (if k = 3 then b 0 else 0) +
          ((if k = 1 then b 2 else 0) - if k = 2 then b 1 else 0)] := fun b => by
    ext i : 1
    fin_cases i <;> rfl
  rw [h, h]
  ext i : 1
  fin_cases k <;> fin_cases i <;> simp [formLeft] <;> abel

/-- Left multiplications compose. -/
theorem formLeft_formLeft (s t : ℍ[ℝ]) (a : FormSpace) :
    formLeft s (formLeft t a) = formLeft (s * t) a := by
  ext i : 1
  fin_cases i <;> simp [formLeft] <;> module

/-- Left multiplication of the form part commutes with linear maps of the coefficients. -/
theorem mapForm_formLeft (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (s : ℍ[ℝ]) (a : FormSpace) :
    mapForm T (formLeft s a) = formLeft s (mapForm T a) := by
  ext i : 1
  fin_cases i <;> simp [formLeft]

/-- The bracket of two one-forms: the contraction and the self-dual part of `[a, b]`. -/
def formBracket : FormSpace →L[ℝ] FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun a b : FormSpace => (WithLp.toLp 2 (Fin.cons (∑ k, ⁅a k, b k⁆) fun i =>
        selfDual (fun j l => ⁅a j, b l⁆ - ⁅a l, b j⁆) i) : FormSpace))
      (fun a a' b => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, PiLp.add_apply, Ring.lie_def, add_mul, mul_add,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by abel
        · simp only [selfDual, Fin.cons_succ, PiLp.add_apply, Ring.lie_def, mul_add, add_mul]
          abel)
      (fun c a b => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, PiLp.smul_apply, Ring.lie_def, mul_smul_comm, smul_mul_assoc,
            Finset.smul_sum, smul_sub]
        · simp only [selfDual, Fin.cons_succ, PiLp.smul_apply, Ring.lie_def, mul_smul_comm,
            smul_mul_assoc, smul_add, smul_sub])
      (fun a b b' => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, PiLp.add_apply, Ring.lie_def, add_mul, mul_add,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by abel
        · simp only [selfDual, Fin.cons_succ, PiLp.add_apply, Ring.lie_def, mul_add, add_mul]
          abel)
      fun c a b => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, PiLp.smul_apply, Ring.lie_def, mul_smul_comm, smul_mul_assoc,
            Finset.smul_sum, smul_sub]
        · simp only [selfDual, Fin.cons_succ, PiLp.smul_apply, Ring.lie_def, mul_smul_comm,
            smul_mul_assoc, smul_add, smul_sub])

theorem formBracket_apply_zero (a b : FormSpace) : formBracket a b 0 = ∑ k, ⁅a k, b k⁆ := rfl

theorem formBracket_apply_succ (a b : FormSpace) (i : Fin 3) :
    formBracket a b i.succ = selfDual (fun j l => ⁅a j, b l⁆ - ⁅a l, b j⁆) i := rfl

/-- The bracket of forms with imaginary coefficients. -/
theorem formBracket_mem_imaginaryForms (a b : FormSpace) : formBracket a b ∈ imaginaryForms := by
  have h : ∀ v w : ℍ[ℝ], (⁅v, w⁆).re = 0 := fun v w => by
    rw [Ring.lie_def, Quaternion.re_sub, re_mul_comm, sub_self]
  refine fun i => Fin.cases ?_ (fun i => ?_) i
  · rw [formBracket_apply_zero, Fin.sum_univ_four]
    simp only [Quaternion.re_add, h, add_zero]
  · rw [formBracket_apply_succ]
    simp only [selfDual, Quaternion.re_add, Quaternion.re_sub, h, sub_self, add_zero]

/-- The action of the group of a twist on the values of forms. -/
def twistForm {G : Type*} (q : G → ℍ[ℝ]) (g : G) : FormSpace →L[ℝ] FormSpace :=
  mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹)

@[simp]
theorem twistForm_apply {G : Type*} (q : G → ℍ[ℝ]) (g : G) (a : FormSpace) (i : Fin 4) :
    twistForm q g a i = q g * a i * (q g)⁻¹ := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The action preserves the norm. -/
theorem IsTwist.norm_twistForm (h : IsTwist e q) (g : G) (a : FormSpace) :
    ‖twistForm q g a‖ = ‖a‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [h.norm_eq_one g]

variable [IsManifold I ∞ M]

omit [Group G] [MulAction G M] in
/-- The part of order zero of the deformation operator is affine in the connection. -/
theorem deformationPotential_eq (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    deformationPotential he A x =
      deformationPotential he 0 x + formBracket (WithLp.toLp 2 fun i => A i x) := by
  refine ContinuousLinearMap.ext fun a => ?_
  ext i : 1
  rw [add_apply, PiLp.add_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [deformationPotential_apply_zero, formBracket_apply_zero, Ring.lie_def,
      Pi.zero_apply, zero_mul, mul_zero, sub_self, add_zero, Finset.sum_add_distrib]
  · simp only [deformationPotential_apply_succ, formBracket_apply_succ, selfDual, Ring.lie_def,
      Pi.zero_apply, zero_mul, mul_zero, sub_self]
    abel

/-- **The group carries the part of order zero along.** -/
theorem deformationPotential_smul [CompleteSpace E] (h : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, IsTwisted q (A i)) (g : G)
    (x : M) (a : FormSpace) : deformationPotential he A (g • x) (twistForm q g a) =
      twistForm q g (deformationPotential he A x a) := by
  have hl : ∀ v w : ℍ[ℝ], ⁅q g * v * (q g)⁻¹, q g * w * (q g)⁻¹⁆ = q g * ⁅v, w⁆ * (q g)⁻¹ :=
    fun v w => by
      have h1 : ∀ X : ℍ[ℝ], (q g)⁻¹ * (q g * X) = X := fun X => by
        rw [← mul_assoc, inv_mul_cancel₀ (h.ne_zero g), one_mul]
      simp only [Ring.lie_def, mul_assoc, h1, mul_sub, sub_mul]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [twistForm_apply, deformationPotential_apply_zero, hA _ g x, hl,
      h.frameDivergence_smul, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc]
  · simp only [twistForm_apply, deformationPotential_apply_succ, selfDual, hA _ g x, hl,
      h.structureFunction_smul, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc]

end FurtherProofs.PropertyP
