/-
Limits of operators of finite rank do not change the limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits

/-!
# Approximable operators keep the limits

## Main results

* `FurtherProofs.InstantonKnot.add_mem_endClass_of_approximable`: limits of operators of finite
  rank do not change the limits at the ends.
-/

open scoped ContDiff Topology NNReal BoundedContinuousFunction
open Set Function Filter
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Limits of operators of finite rank do not change the limits at the ends. -/
theorem add_mem_endClass_of_approximable {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*}
    [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
    [∀ k, NormedSpace ℝ (F₀ k)] [Fintype κ] {l : Filter ι}
    {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {K : ∀ k, E₀ k →L[ℝ] F₀ k}
    {T D C : E →L[ℝ] F} (hT : T ∈ endClass l P D K) (hC : C ∈ approximable E F)
    (hs : ∀ k, IsSplitting l (P k) (fun _ => C) (C.prodMap 0)) : T + C ∈ endClass l P D K := by
  refine ⟨hT.1.mono fun a ha => ?_, fun k => ?_⟩
  · have h2 := add_mem ha (PropertyP.mem_approximable_comp hC (core P a))
    rwa [← ContinuousLinearMap.add_comp, sub_add_eq_add_sub] at h2
  · have h2 := (hT.2 k).add (hs k)
    have h3 : T.prodMap (K k) + C.prodMap 0 = (T + C).prodMap (K k) :=
      ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _)
    rwa [h3] at h2

end FurtherProofs.InstantonKnot
