/-
Curves on the surface of a diagram that bound discs in the ball of a bend.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.BendDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.OfficialBodies

/-!
# Curves that bound discs

The circles of a Heegaard diagram bound discs in its handlebodies. When such a circle lies in the
ball of a bend, the disc can be chosen in the ball.

## Main results

* `FurtherProofs.FloerNaturality.boundsIn_lower`: the lower circles of a diagram;
* `FurtherProofs.FloerNaturality.boundsIn_upper`: the upper circles;
* `FurtherProofs.FloerNaturality.BoundsIn.inter_ball`: discs in the ball of a bend.
-/

noncomputable section

open Set Metric Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (isPointedSystem_lower isPointedSystem_upper)
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

section Discs

variable {F : BasedSurface} {M : Type*} [TopologicalSpace M] {i : C(F, M)} {A : Set M}
  {γ γ' : SimpleClosedCurve (𝓡 2) F}

/-- Closed curves with the same points bound discs in the same sets. -/
theorem BoundsIn.of_range_eq (h : BoundsIn i γ A) (hγ : γ'.range = γ.range) : BoundsIn i γ' A := by
  obtain ⟨D, hD, hDA, hDγ⟩ := h
  have he (t : ℝ) : (Circle.exp (2 * π * t) : ℂ) = Complex.exp (2 * π * Complex.I * t) := by
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  obtain ⟨D', hD', hDA', hDγ'⟩ := γ.exists_disc_of_mem_range (f := i) hD hDA
    (fun t => he t ▸ hDγ t) γ'.contMDiff_toFun.continuous γ'.periodic fun t => hγ ▸ mem_range_self t
  exact ⟨D', hD', hDA', fun t => he t ▸ hDγ' t⟩

/-- A disc whose boundary lies in the ball of a bend is replaced by one in the ball. -/
theorem BoundsIn.inter_ball [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {U V : Set M} (hψ : IsBendIn ψ U V)
    (hγ : ∀ t, i (γ t) ∈ ψ.symm '' closedBall 0 128) :
    (BoundsIn i γ (closure V) → BoundsIn i γ (closure V ∩ ψ.symm '' closedBall 0 128)) ∧
      (BoundsIn i γ Vᶜ → BoundsIn i γ (Vᶜ ∩ ψ.symm '' closedBall 0 128)) := by
  have key : ∀ {D : ℂ → M}, (∀ t : ℝ, D (Circle.exp (2 * π * t)) = i (γ t)) →
      MapsTo D (sphere 0 1) (ψ.symm '' closedBall 0 128) := fun {D} hD z hz => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨z, hz⟩
    have h := hD (s / (2 * π))
    rw [mul_div_cancel₀ _ (by positivity), hs] at h
    exact h ▸ hγ _
  have hs : ∀ t : ℝ, (Circle.exp (2 * π * t) : ℂ) ∈ sphere (0 : ℂ) 1 := fun t =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  constructor
  · rintro ⟨D, hD, hDA, hDγ⟩
    obtain ⟨D', h1, h2, h3⟩ := (exists_disc_of_isBendIn hψ hD (key hDγ)).1 hDA
    exact ⟨D', h1, h2, fun t => (h3 (hs t)).trans (hDγ t)⟩
  · rintro ⟨D, hD, hDA, hDγ⟩
    obtain ⟨D', h1, h2, h3⟩ := (exists_disc_of_isBendIn hψ hD (key hDγ)).2 hDA
    exact ⟨D', h1, h2, fun t => (h3 (hs t)).trans (hDγ t)⟩

end Discs

section Diagram

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {F : BasedSurface}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {i : C(F, X.carrier)} (hi : ∀ x, i (d x) = D.inclusion x)
  {γ : SimpleClosedCurve (𝓡 2) F} {k : Fin (D.genus + 1 - 1)}
include hi

/-- A curve on a circle of a diagram bounds a disc if the circle does. -/
private theorem boundsIn_of_circle {A : Set X.carrier} {c : Circle → D.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (h : MOV.BoundsDiscIn A (D.inclusion ∘ c))
    (hγ : γ.range = d '' range c) : BoundsIn i γ A := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := SmoothEmbedding.isManifold_real D.Surface
  have hs := Sutured.Slides.isSmoothEmbedding_diffeomorph_comp d hc
  refine (boundsIn_ofCircle hs ?_).of_range_eq ?_
  · rwa [show i ∘ d ∘ c = D.inclusion ∘ c from funext fun u => hi _]
  · rw [hγ, SimpleClosedCurve.range_ofCircle, range_comp]

/-- **The lower circles** bound discs in the lower handlebody. -/
theorem boundsIn_lower (hγ : γ.range = d '' range (D.lower k)) : BoundsIn i γ D.lowerBody :=
  let ⟨G, hG, hr, _, hGγ⟩ := D.isDiagram.isPointed.lower_bounds k
  boundsIn_of_circle hi ((isPointedSystem_lower D).isSmoothEmbedding k)
    ⟨⟨G, hG.continuous⟩, hr, hGγ⟩ hγ

/-- **The upper circles** bound discs in the upper handlebody. -/
theorem boundsIn_upper (hγ : γ.range = d '' range (D.upper k)) : BoundsIn i γ D.upperBody :=
  let ⟨G, hG, hr, _, hGγ⟩ := D.isDiagram.isPointed.upper_bounds k
  boundsIn_of_circle hi ((isPointedSystem_upper D).isSmoothEmbedding k)
    ⟨⟨G, hG.continuous⟩, hr, hGγ⟩ hγ

end Diagram

end FurtherProofs.FloerNaturality

end
