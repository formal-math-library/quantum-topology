/-
Circles whose rotations differ by no half-integer cross.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Checks.Heegaard.Transverse
import Canon.Lemmas.Kuperberg.FramedCrossingSign

/-!
# Crossings read from angles

The rotation of a framing along a circle of a framed Heegaard diagram is an angle of the velocity of
the circle. If the rotations of two circles at a common point do not differ by a half-integer, then
the two circles cross transversally there.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isHeegaardCrossing_of_isAngle`: such circles cross.
-/

open Set Filter Topology Kuperberg Manifold3 HeegaardFloer
open scoped ContDiff Manifold Real

namespace FurtherProofs.KuperbergFramed

/-- The angles of two parallel vectors of the plane differ by a half-integer. -/
theorem exists_int_eq_two_mul_sub {x y x' y' a b : ℝ} (ha : IsAngle x y a) (hb : IsAngle x' y' b)
    (h : x * y' = y * x') : ∃ m : ℤ, (m : ℝ) = 2 * (a - b) := by
  obtain ⟨r, hr, rfl, rfl⟩ := ha.exists_pos_mul
  obtain ⟨r', hr', rfl, rfl⟩ := hb.exists_pos_mul
  have h1 : r * r' * Real.sin (2 * π * a - 2 * π * b) = 0 := by
    rw [Real.sin_sub]
    linear_combination -h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_left (mul_pos hr hr').ne')
  exact ⟨m, mul_right_cancel₀ Real.pi_ne_zero (by linear_combination hm)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The velocity of a curve in the chart at one of its points. -/
theorem deriv_chartAt_eq {c : Circle → M} {s : ℝ} {p : M} (hp : c (Circle.exp s) = p)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) s) :
    deriv (fun θ : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) p (c (Circle.exp s * Circle.exp θ))) 0 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) s (1 : ℝ) := by
  subst hp
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) s
  have h2 : HasFDerivAt (fun θ : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (c (Circle.exp s))
      (c (Circle.exp θ))) L s := by
    have h := hc.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h
    exact hasFDerivWithinAt_univ.1 h
  have h4 := HasDerivAt.comp_const_add s 0 (by rw [add_zero]; exact h2.hasDerivAt)
  simp only [Circle.exp_add] at h4
  exact h4.deriv

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
  {H₁ H₂ : Set M} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {ι : S → M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}

/-- Two smooth circles whose rotations at a common point do not differ by a half-integer cross
there. -/
theorem exists_isHeegaardCrossing_of_isAngle (hι : IsSurfaceComplexStructure o g H₁ H₂ ι)
    {a b : Circle → M} (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ b) (har : range a ⊆ H₁ ∩ H₂)
    (hbr : range b ⊆ H₁ ∩ H₂) {s u ϑ ϑ' : ℝ} (hab : a (Circle.exp s) = b (Circle.exp u))
    (hϑ : IsAngle
      (frameVelocity F a s 0 * Real.sqrt (∑ i, frameGradient F h (a (Circle.exp s)) i ^ 2))
      (frameVelocity F a s 1 * frameGradient F h (a (Circle.exp s)) 2 -
        frameVelocity F a s 2 * frameGradient F h (a (Circle.exp s)) 1) ϑ)
    (hϑ' : IsAngle
      (frameVelocity F b u 0 * Real.sqrt (∑ i, frameGradient F h (b (Circle.exp u)) i ^ 2))
      (frameVelocity F b u 1 * frameGradient F h (b (Circle.exp u)) 2 -
        frameVelocity F b u 2 * frameGradient F h (b (Circle.exp u)) 1) ϑ')
    (hn : ∀ n : ℤ, (n : ℝ) ≠ 2 * (ϑ - ϑ')) :
    ∃ ε : ℤˣ, IsHeegaardCrossing o H₁ H₂ a b (Circle.exp s) (Circle.exp u) ε := by
  have hc : ∀ {c : Circle → M}, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c → ∀ s : ℝ,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) s := fun {c} hc s =>
    (hc.contMDiff.comp (contMDiff_circleExp.of_le le_top)).mdifferentiableAt (by simp)
  rw [Checks.Heegaard.exists_isHeegaardCrossing_iff hι ha hb har hbr hab,
    deriv_chartAt_eq rfl (hc ha s), deriv_chartAt_eq hab.symm (hc hb u)]
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (a (Circle.exp s))).symm.toLinearMap
  have hv : ∀ {c : Circle → M} {τ : ℝ}, c (Circle.exp τ) = a (Circle.exp s) →
      ∀ w : EuclideanSpace ℝ (Fin 3),
        w = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ) →
          frameVelocity F c τ = L w := by
    intro c τ hp w hw
    simp only [L]
    generalize a (Circle.exp s) = p at hp
    subst hp hw
    rfl
  rw [← hab] at hϑ'
  refine (LinearIndependent.pair_iff' fun h0 => ?_).2 fun r hr => ?_
  · rw [(hv rfl 0 h0.symm).trans L.map_zero] at hϑ
    simpa using hϑ.2
  · have h2 := (hv hab.symm _ hr).trans (L.map_smul r _)
    rw [← hv rfl _ rfl] at h2
    rw [h2] at hϑ'
    obtain ⟨n, h3⟩ := exists_int_eq_two_mul_sub hϑ hϑ' (by
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring)
    exact hn n h3

end FurtherProofs.KuperbergFramed
