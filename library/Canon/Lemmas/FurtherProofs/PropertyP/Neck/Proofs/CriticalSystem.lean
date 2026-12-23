/-
The critical connections on the neck of genus two as those of a perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Proofs.CriticalSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LoopCrossing

/-!
# The critical system of the neck of genus two

The critical connections of the perturbation on the neck of genus two are the critical points of a
perturbed Chern-Simons function, they are regular, and there are at most eight classes of them.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isRegularSystem`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ}

/-- **The critical system** of the neck of genus two. -/
theorem IsFramedNeck.exists_isRegularSystem
    (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low) (hκ' : IsSmallProfile κ) :
    ∃ (P : PerturbationFamily e) (π : P.Element),
      (∀ A, IsConnection (𝓡 3) pairTwist A →
        P.gradient π A = (hN.term e.isFrame hκ).toFun A) ∧
      ∃ m ≤ 8, ∃ x : Fin m → Form N, (∀ i, (hN.term e.isFrame hκ).IsCritical (x i)) ∧
        IsRegularSystem P π pairTwist x := by
  refine (hN.isHolonomyGradient hκ).exists_isRegularSystem
    (fun A hA => hN.isRegular (fun _ _ => mul_comm _ _) hκ' hA) fun A hA => ?_
  obtain ⟨s, hs⟩ := hN.exists_sign hκ' (he := e.isFrame) (hκ := hκ)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => s (A i)) (by simp)
  exact ⟨i, j, hij, hs _ _ (hA i) (hA j) h⟩

end FurtherProofs.PropertyP
