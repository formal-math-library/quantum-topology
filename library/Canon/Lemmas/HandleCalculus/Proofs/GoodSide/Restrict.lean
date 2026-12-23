/-
A good side of a larger domain is a good side of a smaller one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Basic

/-!
# Restriction of good sides

If the function of a good domain is, near a smaller set, the function of that set up to a
constant, the good sides of the larger domain are good sides of the smaller set.

## Main results

* `HandleCalculus.IsGoodSide.restrict`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g g' f : M → ℝ} {N N' U : Set M} {c : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A constant does not move the critical points. -/
theorem isCriticalPoint_const_add_iff (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (x : M) :
    IsCriticalPoint (𝓡 3) (fun z => c + f z) x ↔ IsCriticalPoint (𝓡 3) f x := by
  simpa using isCriticalPoint_affine_iff (hf.mdifferentiableAt (by simp) (x := x)) c
    (one_ne_zero (α := ℝ))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A constant does not change the low critical points. -/
theorem isLowCritical_const_add_iff (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (x : M) :
    IsLowCritical (fun z => c + f z) x ↔ IsLowCritical f x := by
  refine and_congr (isCriticalPoint_const_add_iff hf c x) ?_
  have e : chartHessian (𝓡 3) (fun z => c + f z) x = chartHessian (𝓡 3) f x := by
    have e' : fderiv ℝ ((fun z => c + f z) ∘ (extChartAt (𝓡 3) x).symm) =
        fderiv ℝ (f ∘ (extChartAt (𝓡 3) x).symm) :=
      funext fun y => fderiv_const_add (f := f ∘ (extChartAt (𝓡 3) x).symm) c
    rw [chartHessian, chartHessian, e']
  rw [e]

/-- A good side of a domain whose function is, near a smaller set, the function of that set plus
a constant is a good side of the smaller set. -/
theorem IsGoodSide.restrict (h : IsGoodSide g N U) (hN : N' ⊆ N)
    (hg : ∀ x ∈ N', g =ᶠ[𝓝 x] fun z => g' z + c) : IsGoodSide g' N' U := by
  obtain ⟨f, hfm, hf, ⟨X, k, hs, rfl⟩, hNU⟩ := h
  have hcrit := isCriticalPoint_const_add_iff hfm.1 (-c)
  refine ⟨fun z => -c + f z, ⟨contMDiff_const.add hfm.1, fun x hx => ?_⟩, fun x hx => ?_,
    ⟨X, k, ⟨⟨hs.pseudoGradient.contMDiff_field, fun p hp => hs.pseudoGradient.eq_zero p
      ((hcrit p).1 hp), fun p hp => ?_⟩, hs.cut, fun p hp => ?_⟩, rfl⟩, hN.trans hNU⟩
  · simpa using isNondegenerateCriticalPoint_affine (hfm.2 x ((hcrit x).1 hx)) (-c) one_ne_zero
  · filter_upwards [hf x (hN hx), hg x hx] with z h₁ h₂
    rw [h₁, h₂]
    ring
  · have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -c + f z) p =
        differential (𝓡 3) 𝓘(ℝ, ℝ) f p := by
      have h₁ : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => -c + f z) p
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p) :=
        ((hasMFDerivAt_const (-c) p).add (hfm.1.mdifferentiableAt (by simp)).hasMFDerivAt
          ).congr_mfderiv (zero_add _)
      exact h₁.mfderiv
    rw [hd]
    exact hs.pseudoGradient.pos p fun hc => hp ((hcrit p).2 hc)
  · rw [hs.neg_iff p ((hcrit p).1 hp), isLowCritical_const_add_iff hfm.1]

end HandleCalculus

end
