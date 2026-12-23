/-
Solutions in a slice satisfy an elliptic inequality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby

/-!
# An elliptic inequality for solutions in a slice

Let `A + w` be a solution of the perturbed equation of anti-self-duality in the slice of `A`.  Then
an operator of Dirac type with constant coefficients maps `w` to a function which is bounded by
`1 + ‖w‖ + ‖w‖ ^ 2`, with a constant that only depends on bounds of `A`, its self-dual curvature and
the perturbation.

## Main result

* `FurtherProofs.PropertyP.norm_sum_deformationSymbol_le`: the inequality.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- The bound of the perturbation. -/
theorem Perturbation.norm_selfDualForm_le (P : Perturbation (I := I) e q) (hA : IsConnection I q A)
    (x : M) : ‖selfDualForm (P.toFun A) x‖ ≤ P.bound := by
  have h1 := (enorm_selfDualForm_le (P.toFun A) x).trans (P.formSize_le x hA)
  rw [← coe_nnnorm, NNReal.coe_le_coe]
  exact_mod_cast h1

/-- The perturbation bounds the self-dual curvature of the solutions. -/
theorem Perturbation.norm_selfDualCurvature_le (P : Perturbation (I := I) e q)
    (hA : IsConnection I q A) {x : M}
    (h : ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) :
    ‖selfDualForm (selfDualCurvature he A) x‖ ≤ P.bound := by
  have h1 : selfDualForm (selfDualCurvature he A) x = -selfDualForm (P.toFun A) x := by
    rw [eq_neg_iff_add_eq_zero, ← selfDualForm_add]
    ext i : 1
    exact Fin.cases rfl h i
  rw [h1, norm_neg]
  exact P.norm_selfDualForm_le hA x

/-- **An elliptic inequality for solutions in a slice.** -/
theorem norm_sum_deformationSymbol_le (hA : IsConnection I q A) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwA : IsConnection I q (components w)) {x : M}
    (hw0 : sliceEquation he P A w x = 0) {K L : ℝ} (hK : ‖deformationPotential he A x‖ ≤ K)
    (hL : ‖selfDualForm (selfDualCurvature he A) x‖ ≤ L) :
    ‖∑ i, deformationSymbol i (frameDeriv e i w x)‖ ≤
      (K + 2 + L + P.bound) * (1 + ‖w x‖ + ‖w x‖ ^ 2) := by
  have h1 : sliceEquation he P A 0 x + variation P A w x =
      selfDualForm (selfDualCurvature he A) x + selfDualForm (P.toFun (A + components w)) x := by
    rw [sliceEquation_zero, variation, selfDualForm_add, selfDualForm_sub]
    abel
  have h2 := sliceEquation_eq (he := he) (P := P) hA hw x
  have h3 : ∑ i, deformationSymbol i (frameDeriv e i w x) =
      -(deformationPotential he A x (w x) + (1 / 2 : ℝ) • formBracket (w x) (w x) +
        (sliceEquation he P A 0 x + variation P A w x)) := by
    rw [hw0] at h2
    rw [eq_neg_iff_add_eq_zero, h2]
    abel
  rw [h3, h1, norm_neg]
  have h4 : 0 ≤ K := (norm_nonneg (deformationPotential he A x)).trans hK
  have h5 : 0 ≤ L := (norm_nonneg _).trans hL
  refine (norm_add_le_of_le (norm_add_le_of_le
    ((deformationPotential he A x).le_of_opNorm_le hK (w x)) (norm_half_formBracket_self_le (w x)))
    (norm_add_le_of_le hL (P.norm_selfDualForm_le (hA.add hwA) x))).trans ?_
  nlinarith [norm_nonneg (w x), mul_nonneg h4 (sq_nonneg ‖w x‖), mul_nonneg h5 (norm_nonneg (w x)),
    mul_nonneg h5 (sq_nonneg ‖w x‖), mul_nonneg P.bound.coe_nonneg (norm_nonneg (w x)),
    mul_nonneg P.bound.coe_nonneg (sq_nonneg ‖w x‖)]

end FurtherProofs.PropertyP
