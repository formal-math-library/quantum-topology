/-
The scalar of a loosely presented framing depends on its values on the surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedPath

/-!
# Framings with the same values on the surface

The rotations and the twists along the circles of a Heegaard diagram depend only on the values of
the framing on the Heegaard surface. So does the scalar of the framed diagram.

## Main results

* `IsLooseElement.congr_surface`: the scalar depends on the values on the surface.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {g : ℕ}

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
    TangentSpace (𝓡 3) p} {h : M → ℝ} {α β : Fin g → Circle → M}
  {χ : EuclideanSpace ℝ (Fin 3) → M} {w : End (𝟙_ C)}

omit [T2Space M] in
/-- A surface chart shows the surface in the plane of the first two coordinates. -/
theorem apply_eq_zero_iff_of_isSurfaceChart (hχ : IsSurfaceChart o h χ)
    (v : EuclideanSpace ℝ (Fin 3)) : h (χ v) = 0 ↔ v 2 = 0 := by
  rw [← sign_eq_zero_iff, hχ.2.2.2, sign_eq_zero_iff]

omit [T2Space M] in
/-- A base chart depends on the values of the framing on the surface. -/
theorem isBaseChart_congr (hχ : IsBaseChart o F h χ) (hG : ∀ p, h p = 0 → G p = F p) :
    IsBaseChart o G h χ := by
  obtain ⟨h1, h2, a, h3, h4, h5⟩ := hχ
  refine ⟨h1, fun v hv hz => h2 v hv ?_, a, h3, h4, fun s => ?_⟩
  · have hp := hG _ ((apply_eq_zero_iff_of_isSurfaceChart h1 v).2 hv.1)
    simpa only [IsCombingZero, frameGradient, hp] using hz
  · rw [hG _ ((apply_eq_zero_iff_of_isSurfaceChart h1 _).2 (by simp))]
    exact h5 s

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Rotation and twist along a circle depend on the values of the framing on the circle. -/
theorem isCircleRotation_congr {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hG : ∀ z, G (c z) = F (c z)) :
    IsCircleRotation G h c σ ϑ ψ θ ψ₀ := by
  have hg : ∀ z i, frameGradient G h (c z) i = frameGradient F h (c z) i := fun z i => by
    rw [frameGradient, frameGradient, hG]
  have hv : ∀ τ, frameVelocity G c τ = frameVelocity F c τ := fun τ =>
    frameVelocity_congr EventuallyEq.rfl (hG _)
  simpa only [IsCircleRotation, hg, hv] using hc

/-- A combed diagram depends on the values of the framing on the surface. -/
theorem IsCombed.congr_surface {H₁ H₂ : Set M} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
    (hF : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) (hG : IsFraming o G)
    (hGF : ∀ p, h p = 0 → G p = F p) : IsCombed o G H₁ H₂ α β h θl ϑl ψl θu ϑu ψu := by
  have hzero : ∀ {p}, p ∈ H₁ ∩ H₂ → h p = 0 := fun {p} hp => by
    rw [hF.eq_lower, hF.eq_upper] at hp
    exact le_antisymm hp.1 hp.2
  refine ⟨hG, hF.isHeegaardDiagram, hF.contMDiff, hF.eq_lower, hF.eq_upper, fun p hp => ?_,
    fun i => ?_, fun j => ?_⟩
  · simpa only [frameGradient, hGF p hp] using hF.regular p hp
  · obtain ⟨ψ₀, hψ₀, h1, h2, κ, h3, h4⟩ := hF.lower i
    exact ⟨ψ₀, hψ₀, isCircleRotation_congr h1 fun z =>
      hGF _ (hzero (hF.isHeegaardDiagram.lower_subset i ⟨z, rfl⟩)), h2, κ, isBaseChart_congr h3 hGF,
      h4⟩
  · obtain ⟨ψ₀, hψ₀, h1, h2, κ, h3, h4⟩ := hF.upper j
    exact ⟨ψ₀, hψ₀, isCircleRotation_congr h1 fun z =>
      hGF _ (hzero (hF.isHeegaardDiagram.upper_subset j ⟨z, rfl⟩)), h2, κ, isBaseChart_congr h3 hGF,
      h4⟩

/-- **The endomorphism depends on the values of the framing on the surface**, as long as the framing
is loosely presented. -/
theorem IsLooseElement.congr_surface (hF : IsLooseElement P o F h α β χ w)
    (hG : IsLooselyPresented o G h α β χ) (hGF : ∀ p, h p = 0 → G p = F p) :
    IsLooseElement P o G h α β χ w := by
  obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hc, hw⟩ := hF
  have hG' : IsFraming o G := by
    obtain ⟨_, _, ⟨_, _, K, _, rfl, _, hp⟩, _⟩ := hG.lower
    exact (hp 0).1
  exact ⟨hG, θl, ϑl, ψl, θu, ϑu, ψu, hc.congr_surface hG' hGF, hw⟩

end FurtherProofs.KuperbergFramed
