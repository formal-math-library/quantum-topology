/-
The circles of a presented Heegaard diagram are smooth circles with other parameters.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CommonZeroArc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RegularCircle

/-!
# The circles of a fan near their base points

A circle of a framed Heegaard diagram has a velocity off its base point. At the base point it may
stand still. If the circle bounds a disc of a fan, it is the transverse intersection of the Heegaard
surface with a smooth surface there, so that its image is a smooth circle.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSmoothEmbedding_of_isFan`: a circle of a fan has the
  image of a smoothly embedded circle, and agrees with it off the base point.
-/

open Set Filter Topology Function Kuperberg
open IsPresentedFraming (IsFan)
open scoped ContDiff Manifold Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {e Θ : EuclideanSpace ℝ (Fin 3) → M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A circle of a framed diagram has a velocity off its base point. -/
theorem mfderiv_ne_zero_of_isCircleRotation {c : Circle → M} {ϑ ψ : ℝ → ℝ} {θ ψ₀ τ : ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hτ : τ ∈ Ioo 0 (2 * π)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ ≠ 0 := fun h0 => by
  have h1 : frameVelocity F c τ = 0 := by
    rw [frameVelocity, h0]
    exact map_zero (F (c (Circle.exp τ))).symm
  have h2 := (hc.2.2.2.1 τ hτ).1.2
  rw [h1] at h2
  simp at h2

/-- A circle of a fan, with a velocity off its base point, has the image of a smoothly embedded
circle, and agrees with it off a given arc about the base point. -/
theorem exists_isSmoothEmbedding_of_isFan
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ e Θ) (hσ : σ ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (j : Fin g) (hinj : Injective (γ j))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => γ j (Circle.exp s))
    (hd : ∀ s ∈ Ioo 0 (2 * π), mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => γ j (Circle.exp s)) s ≠ 0)
    (hδ : 0 < δ) :
    ∃ a : Circle → M, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a ∧ range a = range (γ j) ∧
      ∀ z : Circle, δ ≤ |Complex.arg z| → a z = γ j z := by
  obtain ⟨d, hdj, -⟩ := hΘ.2.2.2.2.1
  obtain ⟨-, hdB, hdS, hdγ, hdn⟩ := hdj j
  let κ : Circle → Metric.closedBall (0 : ℂ) 1 := fun u =>
    ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hκ : ∀ u, d j (κ u) = γ j u := fun u => hdγ _ u rfl
  have hS : ∀ u, σ * h (γ j u) ≤ 0 := fun u => hκ u ▸ (hdS (κ u)).2 (Circle.norm_coe u)
  have h0 : ∀ p, 0 ≤ σ * h p → σ * h p ≤ 0 → h p = 0 := fun p hp hp' =>
    (mul_eq_zero.1 (le_antisymm hp' hp)).resolve_left hσ
  have hB : ∀ u, 0 ≤ σ * h (γ j u) := fun u => hκ u ▸ hdB (mem_range_self (κ u))
  have h1 : γ j (Circle.exp 0) = γ j 1 := by rw [Circle.exp_zero]
  obtain ⟨f, hf, hf', hfD, hfS⟩ := hκ 1 ▸ hdn (κ 1)
  obtain ⟨c, hc, hcS, hc0, hfc⟩ := hfS (hS 1)
  have hcont : Tendsto (fun s : ℝ => γ j (Circle.exp s)) (𝓝 0) (𝓝 (γ j 1)) :=
    h1 ▸ hγ.continuous.tendsto 0
  obtain ⟨ρ, t, r, hr, ht, hρ⟩ := exists_manifold_arc (f := f) (h := h) (c := c)
    (γ := fun s : ℝ => γ j (Circle.exp s)) (by rwa [h1]) hh.contMDiffAt
    (hreg _ (h0 _ (hB _) (hS _))) hc.contMDiffAt (hc0.trans h1.symm)
    (fun t => h0 _ (hcS t).1 (hcS t).2) hfc hγ
    ((hcont.eventually hfD).mono fun s hs => ⟨(hs (hB _)).1 ⟨_, hκ _⟩, h0 _ (hB _) (hS _)⟩)
    (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
        (neg_lt_zero.2 Real.two_pi_pos) Real.two_pi_pos)] with s hs0 hs
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · have h2 := mfderiv_add_ne_zero (A := fun s : ℝ => γ j (Circle.exp s)) (τ := -(2 * π))
          (s := s + 2 * π) (fun t => by
            rw [← sub_eq_add_neg]
            exact congrArg (γ j) (Circle.periodic_exp.sub_eq t))
          (hγ.mdifferentiableAt (by simp)) (hd _ ⟨by linarith [hs.1], by linarith⟩)
        rwa [add_neg_cancel_right] at h2
      · exact hd s ⟨hpos, hs.2⟩)
  exact exists_isSmoothEmbedding_of_arc hinj hγ hd hr hδ ht (fun s hs => ⟨(hρ s hs).1,
    (hρ s hs).2.1⟩) fun s hs => (hρ s hs).2.2

end FurtherProofs.KuperbergFramed
