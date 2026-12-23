/-
Flat connections in a solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ParallelExtension

/-!
# Flat connections in a solid torus

Let two connections over a three-manifold be flat in a solid torus and agree off a smaller one.  The
loops of the solid torus can be moved to where the connections agree, so they have the same
holonomies, and the connections are gauge equivalent.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gaugeTransform_eq_of_curvature_eq_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {τ : Circle × ℂ → Y}
  {b b' : ℝ}

/-- **Connections which are flat in a solid torus** and agree off a smaller one are gauge
equivalent, by a section which is one off the smaller one. -/
theorem QuaternionBundle.exists_gaugeTransform_eq_of_curvature_eq_zero [T2Space Y] (hτ : IsTube τ)
    (hb : 0 < b) (hb' : b < b') {A B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (h : ∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → A y = B y)
    (hA' : ∀ p, ‖p.2‖ < b' → ∀ i j, F.curvature A i j (τ p) = 0)
    (hB' : ∀ p, ‖p.2‖ < b' → ∀ i j, F.curvature B i j (τ p) = 0) :
    ∃ u ∈ F.gaugeGroup, (∀ y, (∀ p, ‖p.2‖ ≤ b → τ p ≠ y) → u y = 1) ∧
      F.gaugeTransform u A = B := by
  set G := F.between hA hB
  obtain ⟨v, hv1, hv⟩ := G.exists_isParallelAt_extension hτ hb hb'
    (fun p hp i j => ContinuousLinearMap.ext fun q => by
      rw [curvatureMap_between, hA' p hp, hB' p hp, zero_mul, mul_zero, sub_zero]
      rfl)
    (ξ := 1) fun y hy => ⟨isSmooth_one.isSmoothAt y, by
      rw [gradient_between]
      ext i : 1
      have h2 : F.deriv i (1 : Y → ℍ[ℝ]) y = 0 := deriv_one
      simp [defect_apply, h2, h y hy]⟩
  have hτc : Continuous τ := hτ.isLocalDiffeomorph.isLocalHomeomorph.continuous
  have hτo : IsOpenMap τ := hτ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap
  -- norms are constant in the solid torus
  have h1 (y : Y) : ‖v y‖ = 1 := by
    by_cases hy : ∀ p, ‖p.2‖ ≤ b → τ p ≠ y
    · rw [hv1 y hy, Pi.one_apply, norm_one]
    · push Not at hy
      obtain ⟨p, -, rfl⟩ := hy
      have h2 : τ (1, ((b + 1 : ℝ) : ℂ)) ∈ range τ := mem_range_self _
      rw [MetricBundle.norm_eq_of_deriv_eq_zero (F := G) hτo.isOpen_range
        (isPreconnected_range hτc) (fun y _ => (hv y).1.isDiffAt)
        (fun y _ i => congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (hv y).2)
        (mem_range_self p) h2, hv1 _ fun q hq hq' => ?_, Pi.one_apply, norm_one]
      have h3 : q.2 = _ := congrArg Prod.snd (hτ.injective hq')
      rw [h3, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hq
      linarith
  refine ⟨v, ⟨MetricBundle.isSmooth_iff.2 fun y => (hv y).1, h1⟩, hv1,
    funext fun y => PiLp.ext fun i => sub_eq_zero.1 ?_⟩
  rw [gaugeTransform_sub_apply (norm_ne_zero_iff.1 (by simp [h1 y])), ← gradient_between hA hB,
    (hv y).2, PiLp.zero_apply, mul_zero]

end FurtherProofs.InstantonKnot
