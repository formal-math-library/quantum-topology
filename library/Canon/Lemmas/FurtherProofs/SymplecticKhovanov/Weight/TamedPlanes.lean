/-
Structures over a pair of planes that are tamed on the fibres.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedPath

/-!
# Structures over a pair of planes

Let two subsets of a manifold not move over a pair of planes.  A structure on the product that
covers multiplication by `i` on the planes is tamed if its parts on the fibres are.

## Main results

* `SeidelSmith.IsSheared.isTamedPath_planes`: the structure on the product is tamed.
-/

open HeegaardFloer Set FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {L V : Set M}

/-- A tangent vector of the second subset is one of the subset of the fibre and tangent to the
circles. -/
theorem exists_of_mem_tangentVectors_movingSet_id {p : M × PlanePair} {W : Fin (d + (1 + 1)) → ℂ}
    (hW : W ∈ tangentVectors (movingSet (fun _ => id) V) p) :
    ∃ v ∈ tangentVectors V p.1, ∃ x : Fin (1 + 1) → ℝ, W = joinEquiv d (1 + 1)
      (v, fun j => x j * (Complex.I * joinEquiv 1 1 (p.2.1.1, p.2.2.1) j)) := by
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (Function.uncurry fun (_ : ℝ) (m : M) => id m) := contMDiff_snd
  obtain ⟨m, ζ⟩ := p
  obtain ⟨v, hv, x, t, ht, rfl⟩ := exists_of_mem_tangentVectors_movingSet (F := fun _ => id) hF hF
    (fun _ _ => rfl) (m := m) hW
  obtain rfl : t = _ := funext ht
  refine ⟨v, hv, x, congrArg (fun w => joinEquiv d (1 + 1) (w, _)) ?_⟩
  exact congrArg (fun L : ℝ × (Fin d → ℂ) →L[ℝ] Fin d → ℂ => L (_, v))
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (bend ζ, m)).mfderiv

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O : Set (M × PlanePair)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- **Structures over a pair of planes are tamed** if those of the fibres are. -/
theorem IsSheared.isTamedPath_planes (hA : IsSheared J O A) (hJ : ∀ ζ, IsTamedPath L V (J ζ)) :
    IsTamedPath (restingSet L) (movingSet (fun _ => id) V) A := by
  refine ⟨hA.isAlmostComplexPath, fun p => ?_⟩
  obtain ⟨β, hβ, hpos, h₀, h₁⟩ := (hJ p.2).2 p.1
  obtain ⟨C, hC, hC'⟩ := hA.exists_shearForm_pos p 0 hpos
  refine ⟨shearForm β 0 C, isTamingForm_shearForm hβ 0 hC, hC', fun hp W hW W' hW' => ?_,
    fun hp W hW W' hW' => ?_⟩
  · obtain ⟨v, hv, x, rfl⟩ := exists_of_mem_tangentVectors_restingSet hW
    obtain ⟨w, hw, y, rfl⟩ := exists_of_mem_tangentVectors_restingSet hW'
    have h1 := standardForm_eq_zero x y 1
    simp only [Pi.one_apply, mul_one] at h1
    have h2 : β v w = 0 := h₀ hp.1 v hv w hw
    rw [shearForm_apply, h1, mul_zero, add_zero]
    simpa using h2
  · obtain ⟨v, hv, x, rfl⟩ := exists_of_mem_tangentVectors_movingSet_id hW
    obtain ⟨w, hw, y, rfl⟩ := exists_of_mem_tangentVectors_movingSet_id hW'
    obtain ⟨m, hm, hmp⟩ := hp.2.2
    have h2 : β v w = 0 := h₁ (hmp ▸ hm) v hv w hw
    rw [shearForm_apply, standardForm_eq_zero, mul_zero, add_zero]
    simpa using h2

end SeidelSmith
