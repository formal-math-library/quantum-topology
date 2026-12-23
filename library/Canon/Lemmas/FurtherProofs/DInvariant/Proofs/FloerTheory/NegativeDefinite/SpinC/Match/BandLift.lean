import Canon.Lemmas.FloerAnalysis.SpinClass.SideTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Band

/-!
# A lift over a band

Over a loop of the exterior let the joining of glued data be a homotopy whose lift to spinors
begins, up to an exponential, where a lift of a segment ends and ends where that begins.  Then the
homotopy lifts over the band, and a field nowhere parallel to the vectors of the segment turns
alike against the two ends of the lift.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_bandLift`
-/

open Set Function FloerAnalysis FloerAnalysis.SpinClass EulerVect PoleDegree

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {D : TraceModel X M N} {P : Set (ℝ × M)}

/-- **The lift over the band.** -/
theorem exists_bandLift (F : D.JoinData P) {l : C(Circle, M)} {hl : ∀ z, l z ∉ D.core}
    {H : ℝ → Circle → ℝ × ℂ}
    (hjoin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, F.joining t (l z) = H (max 0 (min 1 (3 * t - 1))) z)
    {R T : ℝ × Circle → ℂ × ℂ} {e : Circle → ℂ} (hR : ContinuousOn R (Icc 0 1 ×ˢ univ))
    (hT : ContinuousOn T (Icc 0 1 ×ˢ univ)) (he : Continuous e)
    (hRp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, IsSpinor (H τ z) (R (τ, z)) ∧ R (τ, z) ≠ 0)
    {n₁ n₀ : Circle → ℝ × ℂ}
    (hTp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, IsSpinor (segmentAt τ (n₁ z) (n₀ z)) (T (τ, z)) ∧
      T (τ, z) ≠ 0)
    (h₁ : ∀ z, R (1, z) = T (0, z))
    (h₀ : ∀ z, R (0, z) =
      (Complex.exp (e z) * (T (1, z)).1, Complex.exp (e z) * (T (1, z)).2))
    (hn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, segmentAt τ (n₁ z) (n₀ z) ≠ 0) {v : C(Circle, ℝ × ℂ)}
    (hv : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z (r : ℝ), v z ≠ r • segmentAt τ (n₁ z) (n₀ z)) :
    ∃ (Sb : C(unitInterval × Circle, ℂ × ℂ)) (k : ℤ),
      (∀ q, IsSpinor (F.joining (D.phase (D.band l hl q)) (l q.2)) (Sb q) ∧ Sb q ≠ 0) ∧
      Winds (fun θ => normal (Sb (0, Circle.exp θ)) (v (Circle.exp θ))) k ∧
      Winds (fun θ => normal (Sb (1, Circle.exp θ)) (v (Circle.exp θ))) k := by
  set ρ : ℝ → ℝ := fun t => max 0 (min 1 (3 * t - 1)) with hρ
  have hρI : ∀ t, ρ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let f : unitInterval × Circle → ℝ × Circle := fun q => (ρ (ρ q.1), q.2)
  have hfc : Continuous f := by
    simp only [f, hρ]
    fun_prop
  let Sb : C(unitInterval × Circle, ℂ × ℂ) :=
    ⟨fun q => R (f q), hR.comp_continuous hfc fun q => ⟨hρI _, mem_univ _⟩⟩
  have h0' : ∀ z, Sb (0, z) = R (0, z) := fun z => by
    show R (ρ (ρ ((0 : unitInterval) : ℝ)), z) = _
    norm_num [hρ]
  have h1' : ∀ z, Sb (1, z) = R (1, z) := fun z => by
    show R (ρ (ρ ((1 : unitInterval) : ℝ)), z) = _
    norm_num [hρ]
  set ν : ℝ → ℝ → ℂ := fun τ θ => normal (T (τ, Circle.exp θ)) (v (Circle.exp θ)) with hν
  have hνc : ContinuousOn (uncurry ν) (Icc 0 1 ×ˢ univ) :=
    continuous_normal.comp_continuousOn
      (f := fun q : ℝ × ℝ => (T (q.1, Circle.exp q.2), v (Circle.exp q.2)))
      ((hT.comp (f := fun q : ℝ × ℝ => (q.1, Circle.exp q.2)) (by fun_prop)
        fun q hq => ⟨hq.1, mem_univ _⟩).prodMk (by fun_prop))
  have hν0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, ν τ θ ≠ 0 := fun τ hτ θ =>
    normal_ne_zero (hn τ hτ _) (hTp τ hτ _).1 (hTp τ hτ _).2 (hv τ hτ _)
  have hνp : ∀ τ, Periodic (ν τ) (2 * π) := fun τ θ => by simp [hν, Circle.exp_add]
  obtain ⟨k, hk⟩ := exists_winds (g := ν 0) (hνc.comp_continuous
    (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop) fun θ => ⟨left_mem_Icc.2 zero_le_one, trivial⟩)
    (hν0 0 (left_mem_Icc.2 zero_le_one)) (hνp 0)
  have hk1 : Winds (ν 1) k := winds_of_homotopy hνc hν0 (fun τ _ => hνp τ) hk
  refine ⟨Sb, k, fun q => ?_, ?_, ?_⟩
  · rw [(band_spec (D := D) (hl := hl) q).2.2, hjoin _ (hρI _)]
    exact hRp _ (hρI _) _
  · have hE : Winds (fun θ : ℝ => Complex.exp (2 * e (Circle.exp θ))) 0 :=
      ⟨fun θ => 2 * e (Circle.exp θ), by fun_prop, fun _ => rfl, by simp⟩
    have h := hE.mul hk1
    rw [zero_add] at h
    refine (funext fun θ => ?_ : _ = fun θ => normal (Sb (0, Circle.exp θ)) (v (Circle.exp θ))) ▸ h
    rw [h0', h₀, normal_mul, ← Complex.exp_nat_mul]
    push_cast
    rfl
  · refine (funext fun θ => ?_ : _ = fun θ => normal (Sb (1, Circle.exp θ)) (v (Circle.exp θ))) ▸ hk
    rw [h1', h₁]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel
