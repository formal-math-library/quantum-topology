/-
The deformation operator of the equation of anti-self-duality in a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SelfDualTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Turn
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Kernel

/-!
# The deformation operator in a turned frame

Let `f i = ∑ j, R i j • e j` be a second frame of a four-manifold with frame `e`, where `R` is a
rotation at each point.  The deformation operators of the two frames differ by rotations of the
values: `R` on one-forms, and on the pairs of a function and a self-dual form the identity of the
function with the rotation of the self-dual part.

## Main definitions

* `FurtherProofs.PropertyP.formTurn R`: a matrix acting on four quaternions.
* `FurtherProofs.PropertyP.valueTurn R`: the rotation of the values of the operator.

## Main results

* `FurtherProofs.PropertyP.deformation_formIn`: the operator in the turned frame.
* `FurtherProofs.PropertyP.formTurn_deformationSymbol`: its symbol.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A matrix acting on the values of forms. -/
def formTurn (R : Matrix (Fin 4) (Fin 4) ℝ) : FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun i => ∑ j, R i j • a j
      map_add' := fun a b => by
        ext i : 1
        simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext i : 1
        simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c] }

theorem formTurn_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) (i : Fin 4) :
    formTurn R a i = ∑ j, R i j • a j := rfl

/-- The rotation of the values of the deformation operator in a turned frame. -/
def valueTurn (R : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Pi.single 0 1) fun i => Fin.cons 0 (selfDualTurn R i))

theorem formTurn_valueTurn_zero (R : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) :
    formTurn (valueTurn R) a 0 = a 0 := by
  simp [formTurn_apply, valueTurn, Pi.single_apply]

theorem formTurn_valueTurn_succ (R : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) (i : Fin 3) :
    formTurn (valueTurn R) a i.succ = ∑ j, selfDualTurn R i j • a j.succ := by
  simp [formTurn_apply, valueTurn, Fin.sum_univ_succ]

variable {R : Matrix (Fin 4) (Fin 4) ℝ}

/-- **The symbol of the deformation operator in a turned frame.** -/
theorem formTurn_deformationSymbol (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (l : Fin 4) (a : FormSpace) : formTurn (valueTurn R) (deformationSymbol l a) =
      ∑ k, R k l • deformationSymbol k (formTurn R a) := by
  have hO (k m) : ∑ i, R i k * R i m = if k = m then 1 else 0 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1) k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  ext i : 1
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [formTurn_valueTurn_zero, deformationSymbol_apply_zero]
    simp only [PiLp.smul_apply, deformationSymbol_apply_zero, formTurn_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hO]
  · have h1 (j m) : rotated R (fun j m => (if l = j then a m else 0) - if l = m then a j else 0)
        j m = R j l • formTurn R a m - R m l • formTurn R a j := by
      simp only [rotated, formTurn_apply, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm (R m l)]
    rw [formTurn_valueTurn_succ]
    simp only [deformationSymbol_apply_succ]
    rw [← selfDual_rotated_eq hR fun j m => by abel]
    simp only [selfDual, h1, PiLp.smul_apply, deformationSymbol_apply_succ, smul_add, smul_sub,
      smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

/-- Rotations of the frame preserve the norm of one-forms. -/
theorem norm_formTurn (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (a : FormSpace) :
    ‖formTurn R a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_norm_sum_smul_sq hR a

/-- Rotations of the frame preserve the norm of the values of the deformation operator. -/
theorem norm_formTurn_valueTurn (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (b : FormSpace) : ‖formTurn (valueTurn R) b‖ = ‖b‖ := by
  obtain ⟨a, rfl⟩ := isDiracSymbol_deformationSymbol.surjective 0 b
  have hR' := (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have h1 := isDiracSymbol_deformationSymbol.norm_sum_smul (WithLp.toLp 2 fun k => R k 0)
    (formTurn R a)
  have h2 : ‖(WithLp.toLp 2 fun k => R k 0 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hR') 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← h]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Real.norm_eq_abs, sq_abs, pow_two, Matrix.transpose_apply]
  rw [formTurn_deformationSymbol hR, isDiracSymbol_deformationSymbol.norm_map]
  exact h1.trans (by rw [h2, one_mul, norm_formTurn hR'])

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A a : Fin 4 → M → ℍ[ℝ]} {x : M}

/-- The exterior derivative is antisymmetric. -/
theorem extDeriv_swap (he : IsLocalFrameOn I E ∞ e univ) (a : Fin 4 → M → ℍ[ℝ]) (i j : Fin 4)
    (x : M) : extDeriv he a i j x = -extDeriv he a j i x := by
  have h (k) : structureFunction he j i k x = -structureFunction he i j k x := by
    rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  simp only [extDeriv, h, neg_smul, Finset.sum_neg_distrib]
  abel

variable [CompleteSpace E]

/-- **The deformation operator in a turned frame.** -/
theorem deformation_formIn
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) :
    WithLp.toLp 2 (fun i => deformation hf (formIn he f A) (formIn he f a) i x) =
      formTurn (valueTurn (frameMatrix he f x))
        (WithLp.toLp 2 fun i => deformation he A a i x) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [formTurn_valueTurn_zero]
    exact covDivergence_formIn (fun y => (Matrix.mem_specialOrthogonalGroup_iff.1 (hR y)).1) ha
  · rw [formTurn_valueTurn_succ]
    simp only [deformation, Fin.cons_succ, covExtDeriv_formIn ha]
    refine selfDual_rotated_eq (hR x) (fun j k => ?_) i
    rw [covExtDeriv, covExtDeriv, extDeriv_swap]
    abel

/-- **The self-dual curvature in a turned frame.** -/
theorem selfDualCurvature_formIn
    (hR : frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x) (i : Fin 3) :
    selfDualCurvature hf (formIn he f A) i x =
      ∑ j, selfDualTurn (frameMatrix he f x) i j • selfDualCurvature he A j x := by
  simp only [selfDualCurvature, curvature_formIn hA]
  refine selfDual_rotated_eq hR (fun j k => ?_) i
  rw [curvature, curvature, extDeriv_swap, Ring.lie_def, Ring.lie_def]
  abel

end Operator

end FurtherProofs.PropertyP
