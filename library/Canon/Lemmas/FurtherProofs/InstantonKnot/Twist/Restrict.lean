/-
Flat connections on solid tori of different radii.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Near

/-!
# Twisted connections on thin solid tori

If the parallel sections of a flat connection over a solid torus commute, so do those over a thinner
one, since they extend.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasTwist.anti`.
-/

open scoped Manifold ContDiff Quaternion
open Set

namespace FurtherProofs.InstantonKnot

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T} {τ : Circle × ℂ → N}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {r r' : ℝ}

/-- **Twisted on a flat solid torus, twisted on a thinner one.** -/
theorem QuaternionBundle.HasTwist.anti (hτ : IsTube τ) (hr : 0 < r) (hr' : r ≤ r')
    (hX : F.IsConnection X) (hX' : ∀ p, ‖p.2‖ < r' → ∀ i j, F.curvature X i j (τ p) = 0)
    (h : F.HasTwist (τ '' {p | ‖p.2‖ < r'}) X) : F.HasTwist (τ '' {p | ‖p.2‖ < r}) X := by
  have key (f : N → ℍ[ℝ]) (hf : ∀ x ∈ τ '' {p | ‖p.2‖ < r},
      F.IsSmoothAt f x ∧ ∀ i, F.deriv i f x + X x i * f x - f x * X x i = 0) :
      ∃ g, (∀ x ∈ τ '' {p | ‖p.2‖ < r'}, F.IsSmoothAt g x ∧
        ∀ i, F.deriv i g x + X x i * g x - g x * X x i = 0) ∧
          ∀ x ∈ τ '' {p | ‖p.2‖ < r}, g x = f x := by
    have h1 (f : N → ℍ[ℝ]) (x : N) : F.covForm X f x = 0 ↔
        ∀ i, F.deriv i f x + X x i * f x - f x * X x i = 0 := by
      simp_rw [add_sub_assoc]
      exact PiLp.ext_iff
    simp only [← h1] at hf ⊢
    -- the section over the universal cover of the thinner solid torus extends
    have := TubeCover.simplyConnectedSpace hr
    let ι (z : TubeCover r) : TubeCover r' := ⟨z.1, z.2.trans_le hr'⟩
    let x₀ : TubeCover r := ⟨(0, 0), by simpa⟩
    obtain ⟨u, hu, hu0⟩ :=
      exists_isParallelAlong_tubeCover hτ hX hX' (ι x₀) (f (tubeCover τ x₀))
    have huf : u ∘ ι = f ∘ tubeCover τ := (hu.comp (g := ι) (by fun_prop)).ext
      (isParallelAlong_tubeCover hτ hX hf) hτ.isLocalHomeomorph_tubeCover.continuous (x := x₀) hu0
    obtain ⟨s, hs, hsu⟩ := hu.exists_section_tube hτ (x₀ := ι x₀)
      ((congrFun huf (.turn 1 x₀)).trans ((congrArg f (TubeCover.tubeCover_turn 1 x₀)).trans
        hu0.symm))
    refine ⟨s, ?_, fun x hx => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hs p hp).1, gradient_between_self hX s ▸ (hs p hp).2⟩
    · rw [← range_tubeCover] at hx
      obtain ⟨z, rfl⟩ := hx
      exact (hsu (ι z)).trans (congrFun huf z)
  intro f g hf hg x hx
  obtain ⟨f', hf', hff⟩ := key f hf
  obtain ⟨g', hg', hgg⟩ := key g hg
  rw [← hff x hx, ← hgg x hx]
  exact h f' g' hf' hg' x (image_mono (fun p hp => lt_of_lt_of_le hp hr') hx)

end FurtherProofs.InstantonKnot
