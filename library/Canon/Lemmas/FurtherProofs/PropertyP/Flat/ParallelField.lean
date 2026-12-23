/-
Parallel fields split off from the deformation operator at the flat connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitField
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# Parallel fields and the deformation operator

A field of a frame is parallel if it commutes with all fields of the frame and is orthogonal to all
brackets.  The operator `a ↦ (-d^* a, d^+ a)` in dimension four is then the sum of a derivative
along the field and of a symmetric operator, up to the symbol of the field.

## Main definition

* `FurtherProofs.PropertyP.IsParallelField he p`: the field `p` is parallel.

## Main result

* `FurtherProofs.PropertyP.IsParallelField.isSplitField`: it splits off from the deformation
  operator of the form zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The field `p` of the frame commutes with all fields and is orthogonal to their brackets, so it
is parallel for the metric of the frame. -/
structure IsParallelField {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (p : ι) : Prop where
  left_eq_zero (i j : ι) (x : M) : structureFunction he p i j x = 0
  right_eq_zero (i j : ι) (x : M) : structureFunction he i j p x = 0

variable {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {p : Fin 4}

/-- The identity for the part of order zero of the deformation operator. -/
theorem IsParallelField.inner_sub_inner (h : IsParallelField he p) (x : M) (u v : FormSpace) :
    ⟪deformationSymbol p u, deformationPotential he 0 x v⟫ -
      ⟪deformationSymbol p v, deformationPotential he 0 x u⟫ =
      ∑ i, frameDivergence he i x * ⟪deformationSymbol p u, deformationSymbol i v⟫ := by
  have hs := fun i j k => structureFunction_neg he i j k x
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by
    have := hs i i k
    linarith
  have h1 := fun i j => h.left_eq_zero i j x
  have h2 := fun i j => h.right_eq_zero i j x
  have h3 : ∀ i j, structureFunction he i p j x = 0 := fun i j => by rw [hs, h1, neg_zero]
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h30 := hs 3 0
  have h21 := hs 2 1
  have h31 := hs 3 1
  have h32 := hs 3 2
  have hc : ∀ a b, ⟪v a, u b⟫ = ⟪u b, v a⟫ := fun _ _ => real_inner_comm _ _
  have hl : ∀ a : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), a⁆ = 0 := fun a => by simp [Ring.lie_def]
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, deformationSymbol_apply_zero,
    deformationSymbol_apply_succ, deformationPotential_apply_zero, deformationPotential_apply_succ,
    selfDual, frameDivergence, Pi.zero_apply, hl]
  fin_cases p <;> simp at h1 h2 h3 ⊢ <;>
  · simp [h0, h1, h2, h3, h10, h20, h30, h21, h31, h32, inner_add_right, inner_neg_right,
      real_inner_smul_right, hc]
    ring

/-- The part of order zero at the form zero, on a fixed value, as a linear function of the structure
functions.  The first component is that of `-d^*`, the negative of the adjoint of the derivative:
`∑ k, div (e k) • a k` with the divergence `∑ j, c j k j` of the `k`-th field. -/
private def potentialL (a : FormSpace) : (Fin 4 → Fin 4 → Fin 4 → ℝ) →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => WithLp.toLp 2 (Fin.cons (∑ k, (∑ j, c j k j) • a k) fun i =>
        selfDual (fun j l => -∑ k, c j l k • a k) i)
      map_add' := fun c c' => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [add_smul, Finset.sum_add_distrib]
        · simp [selfDual, add_smul, Finset.sum_add_distrib]
          abel
      map_smul' := fun t c => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [Finset.smul_sum, ← Finset.mul_sum, mul_smul]
        · simp [selfDual, Finset.smul_sum, mul_smul] }

private theorem deformationPotential_zero_apply (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (a : FormSpace) : deformationPotential he 0 x a =
      potentialL a fun i j k => structureFunction he i j k x := by
  have hl : ∀ b : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), b⁆ = 0 := fun b => by simp [Ring.lie_def]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [deformationPotential_apply_zero, Pi.zero_apply, hl, add_zero]
    rfl
  · simp only [deformationPotential_apply_succ, Pi.zero_apply, hl, sub_zero, zero_sub]
    rfl

/-- **A parallel field splits off from the deformation operator.** -/
theorem IsParallelField.isSplitField [FiniteDimensional ℝ E] (h : IsParallelField he p) :
    IsSplitField he deformationSymbol (deformationPotential he 0) p := by
  have hc : ContMDiff I 𝓘(ℝ, Fin 4 → Fin 4 → Fin 4 → ℝ) ∞ fun x i j k =>
      structureFunction he i j k x := contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
    contMDiff_pi_space.2 fun k => contMDiff_structureFunction he i j k
  have hB : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (deformationPotential he 0) :=
    contMDiff_clm_of_apply fun a => by
      simp only [deformationPotential_zero_apply]
      exact (potentialL a).contDiff.comp_contMDiff hc
  refine ⟨h.left_eq_zero, hB, fun x => ContinuousLinearMap.ext fun a => ?_, h.inner_sub_inner⟩
  have h0 : frameDeriv e p (fun y i j k => structureFunction he i j k y) x = 0 := by
    funext i j k
    refine Eq.trans (Eq.symm ?_) (frameDeriv_structureFunction_eq_zero h.left_eq_zero i j k x)
    exact frameDeriv_clm_apply e p (LinearMap.toContinuousLinearMap
      { toFun := fun c : Fin 4 → Fin 4 → Fin 4 → ℝ => c i j k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) ((hc x).mdifferentiableAt (by simp))
  have h1 := frameDeriv_clm_apply e p (ContinuousLinearMap.apply ℝ FormSpace a)
    ((hB x).mdifferentiableAt (by simp))
  refine h1.symm.trans ?_
  simp only [ContinuousLinearMap.apply_apply, deformationPotential_zero_apply]
  rw [frameDeriv_clm_apply e p (potentialL a) ((hc x).mdifferentiableAt (by simp)), h0, map_zero]
  rfl

end FurtherProofs.PropertyP
