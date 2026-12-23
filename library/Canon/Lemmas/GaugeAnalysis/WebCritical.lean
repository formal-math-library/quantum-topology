/-
Without perturbation the critical connections of a marked bundle are the flat ones.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# Critical connections without perturbation

The Hodge star of the 2-forms of an oriented three-dimensional bifold is injective, as the Gram
matrix is positive definite.  Hence the zero perturbation has as critical set the flat connections.

## Main results

* `GaugeAnalysis.starTwo_eq_zero_iff`: the star of a skew 2-form vanishes only with the form.
* `GaugeAnalysis.mem_criticalSet_nil_iff`: the critical connections of the zero perturbation are the
  flat connections.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The star of a skew 2-form vanishes at a point of a chart only if the form does. -/
theorem starTwo_eq_zero_iff (g : BifoldMetric A) {β : FrameTwoForm A}
    (hβ : ∀ i x μ ν, β i x ν μ = -β i x μ ν) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    starTwo g β i x = 0 ↔ ∀ μ ν, β i x μ ν = 0 := by
  constructor
  · intro h
    have hg := g.posDef_gram i x hx
    have hG : IsUnit (g.gram i x).det := (ne_of_gt hg.det_pos).isUnit
    have hs : ∀ μ, ∑ d, g.gram i x μ d • β i x (d + 1) (d + 2) = 0 := fun μ => by
      have := congrFun h μ
      exact (smul_eq_zero (R := ℝ) (M := End3).1 this).resolve_left
        (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hg.det_pos)))
    have hd : ∀ d : Fin 3, β i x (d + 1) (d + 2) = 0 := fun d => by
      have e : ∑ μ, (g.gram i x)⁻¹ d μ • ∑ c, g.gram i x μ c • β i x (c + 1) (c + 2) = 0 := by
        simp [hs, smul_zero_end]
      simp only [Finset.smul_sum, smul_smul] at e
      rw [Finset.sum_comm] at e
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hG,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true] at e
      exact e
    intro μ ν
    rcases eq_or_ne μ ν with rfl | hne
    · have := hβ i x μ μ
      have h2 : (2 : ℝ) • β i x μ μ = 0 :=
        (two_smul ℝ (β i x μ μ)).trans (eq_neg_iff_add_eq_zero.1 this)
      exact (smul_eq_zero (R := ℝ) (M := End3).1 h2).resolve_left two_ne_zero
    · have h01 : β i x 0 1 = 0 := hd 2
      have h12 : β i x 1 2 = 0 := hd 0
      have h20 : β i x 2 0 = 0 := hd 1
      fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | skip
      all_goals first | assumption | (rw [hβ]; simp [h01, h12, h20])
  · intro h
    funext μ
    simp [starTwo, h, smul_zero_end]

/-- The curvature is skew. -/
theorem curvature_swap (B : FrameOneForm A) (i : A.Index) (x : Coord 3) (μ ν : Fin 3) :
    curvature B i x ν μ = -curvature B i x μ ν := by
  simp only [curvature]
  abel

/-- The critical connections of the zero perturbation are the flat connections. -/
theorem mem_criticalSet_nil_iff (g : BifoldMetric A) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {B : FrameOneForm A} :
    B ∈ criticalForms g ([] : Perturbation A U w) L ↔
      P.IsConnection B ∧ ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0 := by
  simp only [criticalForms, Set.mem_ofPred_eq, vectorField, gradient_nil_eq, add_zero]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun x =>
    forall_congr' fun hx => starTwo_eq_zero_iff g (curvature_swap B) hx

end GaugeAnalysis

end
