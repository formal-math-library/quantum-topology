/-
The dots of the total space for all slopes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDot

/-!
# The dots for all slopes

The dots of the total space depend on slopes.  For finitely many dots, the points with a dot and the
slopes together are a closed set.

## Main definitions

* `SymplecticKhovanov.dotSet`: the points with a dot, with the slopes.

## Main results

* `SymplecticKhovanov.isClosed_dotSet`: it is closed.
-/

open FloerAnalysis HeegaardFloer SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M κ : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {v : κ → M → Matrix (Fin 2) (Fin 2) ℂ}
  (hv : ∀ q a b, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v q x a b)

/-- The slopes `c q` and the points of the manifold, the planes and the bigon with one of the dots
for these slopes. -/
def dotSet (N : ℕ) : Set ((κ → ℂ) × ((M × (Fin N → ℂ)) × PlanePair)) :=
  {p | ∃ q, p.2 ∈ (turningLine (fun x : M × (Fin N → ℂ) => v q x.1) (contMDiff_comp_fst (hv q))
    (p.1 q) contMDiff_dotAngle).fibre 0}

/-- **The points with a dot** and the slopes are a closed set. -/
theorem isClosed_dotSet [Finite κ] (hS : ∀ q x, v q x ∈ singularMatrices) :
    IsClosed (dotSet hv N) := by
  simp only [dotSet, ofPred_exists]
  refine isClosed_iUnion_of_finite fun q => ?_
  have hc (a b) : Continuous fun p : (κ → ℂ) × ((M × (Fin N → ℂ)) × PlanePair) => v q p.2.1.1 a b :=
    (hv q a b).continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have hk : Continuous fun p : (κ → ℂ) × ((M × (Fin N → ℂ)) × PlanePair) => dotAngle p.2.2 :=
    contMDiff_dotAngle.continuous.comp (continuous_snd.comp continuous_snd)
  simp only [mem_fibre_turningLine_iff (v := fun x : M × (Fin N → ℂ) => v q x.1)
    (contMDiff_comp_fst (hv q)) (hS q _), ofPred_forall]
  refine isClosed_iInter fun b => isClosed_eq ?_ continuous_const
  have h1 := Complex.continuous_ofReal.comp (Real.continuous_sin.comp hk)
  have h2 := Complex.continuous_ofReal.comp (Real.continuous_cos.comp hk)
  exact (h1.mul (hc 0 b)).add (h2.mul ((hc 1 b).sub
    (((continuous_apply q).comp continuous_fst).mul (hc 0 b))))

/-- The dots of the total space for the slopes `c q`. -/
theorem mem_fibre_totalDot_iff_dotSet [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X}
    (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {c : κ → ℂ} {p : (X × (Fin N → ℂ)) × PlanePair} :
    (∃ q, p ∈ (totalDot (hv q) hj N (c q)).fibre 0) ↔
      ∃ m, (c, m) ∈ dotSet hv N ∧ Prod.map (Prod.map j id) id m = p := by
  simp only [totalDot, PointCondition.fibre_extend]
  constructor
  · rintro ⟨q, m, hm, rfl⟩
    exact ⟨m, ⟨q, hm⟩, rfl⟩
  · rintro ⟨m, ⟨q, hm⟩, rfl⟩
    exact ⟨q, m, hm, rfl⟩

end SymplecticKhovanov
