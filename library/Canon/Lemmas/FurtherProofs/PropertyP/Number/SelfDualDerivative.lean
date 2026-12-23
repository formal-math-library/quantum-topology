/-
The formal adjoint of the deformation operator on self-dual forms, with covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.AdjointKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitConnection

/-!
# Covariant derivatives of self-dual forms

The formal adjoint of the deformation operator of a connection takes a self-dual form to the
contraction of its covariant derivative, for the connection and the Levi-Civita connection of the
metric.

## Main definition

* `FurtherProofs.PropertyP.selfDualCovDeriv he A w k x`: the covariant derivative.

## Main result

* `FurtherProofs.PropertyP.deformationAdjointAt_eq_neg_sum`: the formal adjoint.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {A : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace} {x : M}

/-- The adjoint of the bracket with a one-form. -/
theorem adjoint_formBracket {a : FormSpace} (ha : ∀ k, (a k).re = 0) (w : FormSpace) :
    ContinuousLinearMap.adjoint (formBracket a) w = -∑ k, ContinuousLinearMap.adjoint
      (deformationSymbol k) (mapForm (bracketWith (a k)) w) := by
  have h1 : ∀ k (b c : FormSpace), ⟪mapForm (bracketWith (a k)) b, c⟫ =
      -⟪b, mapForm (bracketWith (a k)) c⟫ := fun k b c => by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => inner_lie_left (ha k) _ _
  refine ext_inner_left ℝ fun b => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, formBracket_eq_sum, sum_inner, inner_neg_right,
    inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, deformationSymbol_mapForm, h1]

/-- The formal adjoints for the connections `A` and zero. -/
theorem deformationAdjointAt_eq_sub (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ k, (A k x).re = 0) :
    deformationAdjointAt he A w x = deformationAdjointAt he 0 w x -
      ∑ k, ContinuousLinearMap.adjoint (deformationSymbol k)
        (mapForm (bracketWith (A k x)) (w x)) := by
  have h1 := adjoint_formBracket (a := WithLp.toLp 2 fun i => A i x) hA (w x)
  simp only [deformationAdjointAt, deformationPotential_eq he A, map_add, add_apply, sub_apply, h1]
  abel

/-- The covariant derivative of the part of the form `w` in degree two along the field `k`, for the
connection `A` and the Levi-Civita connection of the metric in which the frame is orthonormal. -/
def selfDualCovDeriv (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace)
    (k : Fin 4) (x : M) (i : Fin 3) : ℍ[ℝ] :=
  formCovDeriv e A w k x i.succ +
    (selfDual (fun j l => frameLeviCivitaCoeff he k j l x) (i + 1) • w x (i + 2).succ -
      selfDual (fun j l => frameLeviCivitaCoeff he k j l x) (i + 2) • w x (i + 1).succ)

/-- **The formal adjoint on self-dual forms** is the contraction of the covariant derivative. -/
theorem deformationAdjointAt_eq_neg_sum (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ k, (A k x).re = 0) (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x)
    (hw0 : ∀ y, w y 0 = 0) (m : Fin 4) :
    deformationAdjointAt he A w x m =
      -∑ k, selfDualTwoForm (selfDualCovDeriv he A w k x) k m := by
  have h1 : ∀ k, mapForm (bracketWith (A k x)) (w x) 0 = 0 := fun k => by
    rw [mapForm_apply, hw0, map_zero]
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x := fun i j k =>
    structureFunction_neg he j i k x
  have hc0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  have h2 : ∀ k i, frameDeriv e k w x i = frameDeriv e k (fun y => w y i) x := fun k i =>
    (frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i) hw).symm
  have h3 : ∀ k, frameDeriv e k (fun y => w y 0) x = 0 := fun k => by
    simp only [hw0, frameDeriv_fun_const]
  rw [deformationAdjointAt_eq_sub he hA, PiLp.sub_apply, deformationAdjointAt_zero_apply he hw,
    WithLp.ofLp_sum, Finset.sum_apply]
  simp only [adjoint_deformationSymbol_apply, h1, ite_self, zero_add, h3]
  simp only [selfDualCovDeriv, formCovDeriv, PiLp.add_apply, h2, frameDivergence, selfDual,
    Fin.sum_univ_four, Fin.sum_univ_three, frameLeviCivitaCoeff, selfDualTwoForm, hc0, hc 1 0,
    hc 2 0, hc 3 0, hc 2 1, hc 3 2, hc 3 1, Fin.reduceSucc, Fin.reduceAdd]
  fin_cases m <;> simp [Matrix.cons_val] <;> module

end FurtherProofs.PropertyP
