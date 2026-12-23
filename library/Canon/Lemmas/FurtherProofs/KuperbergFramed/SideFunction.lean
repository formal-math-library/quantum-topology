/-
The function whose zero set is the surface of a framed Heegaard diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar

/-!
# Functions with the same sides

The surface of a framed Heegaard diagram is the zero set of a function, and the two handlebodies are
the sides where it is not positive and not negative. Two functions without critical points on the
surface which have the same sides have positively proportional differentials there. So a diagram has
the same rotations, twists and scalars for both.

## Main results

* `IsLooseElement.congr_sides`: the scalar depends on the sides only.
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

/-- A positive multiple of a vector has the same angles. -/
theorem isAngle_mul {x y a r : ℝ} (hr : 0 < r) (h : IsAngle x y a) : IsAngle (r * x) (r * y) a := by
  have h2 := mul_pos hr h.2
  exact ⟨by linear_combination r * h.1, by linarith⟩

section General

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h h' : M → ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {σ δ : ℝ}

/-- The rotation and the twist along a circle depend on the direction of the gradient only. -/
theorem isCircleRotation_of_exists_mul {c : Circle → M} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (H : ∀ z, ∃ r : ℝ, 0 < r ∧
      ∀ i, frameGradient F h' (c z) i = r * frameGradient F h (c z) i) :
    IsCircleRotation F h' c σ ϑ ψ θ ψ₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
  obtain ⟨r, hr, e⟩ := H 1
  refine ⟨h1, h2, h3, fun τ hτ => ?_, h5, h6, h7, h8, h9, ?_, ?_, ?_⟩
  · obtain ⟨r, hr, e⟩ := H (Circle.exp τ)
    simp only [e]
    have e1 : √(∑ i, (r * frameGradient F h (c (Circle.exp τ)) i) ^ 2) =
        r * √(∑ i, frameGradient F h (c (Circle.exp τ)) i ^ 2) := by
      simp only [mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    refine ⟨?_, isAngle_mul hr (h4 τ hτ).2⟩
    convert isAngle_mul hr (h4 τ hτ).1 using 1
    · rw [e1]
      ring
    · ring
  · rw [e, h10, mul_zero]
  · rw [e, h11, mul_zero]
  · rw [e, mul_left_comm]
    exact mul_pos hr h12

variable (I h h') in
/-- The functions `h` and `h'` have the same signs, and positively proportional differentials where
they vanish. -/
structure HasSameSides : Prop where
  sign_eq : ∀ p, SignType.sign (h' p) = SignType.sign (h p)
  exists_smul : ∀ p, h p = 0 → ∃ r : ℝ, 0 < r ∧
    mfderiv I 𝓘(ℝ, ℝ) h' p = r • mfderiv I 𝓘(ℝ, ℝ) h p

namespace HasSameSides

variable (H : HasSameSides I h h')
include H

theorem eq_zero_iff (p : M) : h' p = 0 ↔ h p = 0 := by
  rw [← sign_eq_zero_iff, H.sign_eq, sign_eq_zero_iff]

theorem le_zero_iff (p : M) : h' p ≤ 0 ↔ h p ≤ 0 := by
  rw [← not_lt, ← sign_eq_one_iff, H.sign_eq, sign_eq_one_iff, not_lt]

theorem zero_le_iff (p : M) : 0 ≤ h' p ↔ 0 ≤ h p := by
  rw [← not_lt, ← sign_eq_neg_one_iff, H.sign_eq, sign_eq_neg_one_iff, not_lt]

/-- On the surface the gradients in a frame are positively proportional. -/
theorem exists_frameGradient {p : M} (hp : h p = 0) : ∃ r : ℝ, 0 < r ∧
    ∀ (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) i,
      frameGradient F h' p i = r * frameGradient F h p i := by
  obtain ⟨r, hr, e⟩ := H.exists_smul p hp
  exact ⟨r, hr, fun F i =>
    congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L (F p (EuclideanSpace.single i 1))) e⟩

/-- The zeros of the combing on the surface are the same. -/
theorem isCombingZero_iff {p : M} (hp : h p = 0) : IsCombingZero F h' p ↔ IsCombingZero F h p := by
  obtain ⟨r, hr, e⟩ := H.exists_frameGradient hp
  simp only [IsCombingZero, e, mul_eq_zero, hr.ne', false_or]

/-- The rotation and the twist along a circle of the surface are the same. -/
theorem isCircleRotation {c : Circle → M} (hc0 : ∀ z, h (c z) = 0) {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) : IsCircleRotation F h' c σ ϑ ψ θ ψ₀ :=
  isCircleRotation_of_exists_mul hc fun z =>
    (H.exists_frameGradient (hc0 z)).imp fun _ h1 => ⟨h1.1, h1.2 F⟩

/-- The form of a framing where it is normal to the surface is the same. -/
theorem isSidePinned (hγ : ∀ j, h (γ j 1) = 0) (hF : IsSidePinned h σ γ χ δ F) :
    IsSidePinned h' σ γ χ δ F := by
  refine ⟨fun j => ?_, hF.leaves, hF.model, hF.vertical, fun p hp hz hpos => ?_⟩
  · obtain ⟨r, hr, e⟩ := H.exists_frameGradient (hγ j)
    rw [H.isCombingZero_iff (hγ j), e, mul_left_comm]
    exact ⟨(hF.zero j).1, mul_pos hr (hF.zero j).2⟩
  · have hp' := (H.eq_zero_iff p).1 hp
    obtain ⟨r, hr, e⟩ := H.exists_frameGradient hp'
    rw [e, mul_left_comm] at hpos
    exact hF.mem p hp' ((H.isCombingZero_iff hp').1 hz) ((mul_pos_iff_of_pos_left hr).1 hpos)

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The charts which straighten the surface are the same. -/
theorem isSurfaceChart (hχ : IsSurfaceChart o h χ) : IsSurfaceChart o h' χ :=
  ⟨hχ.1, hχ.2.1, hχ.2.2.1, fun v => (H.sign_eq _).trans (hχ.2.2.2 v)⟩

/-- The charts at the zeros of the combing are the same. -/
theorem isZeroChart {w : ℤ} (hχ : IsZeroChart o F h χ w) : IsZeroChart o F h' χ w :=
  ⟨H.isSurfaceChart hχ.1, fun v hv hz => hχ.2.1 v hv ((H.isCombingZero_iff (by
    rw [← sign_eq_zero_iff, hχ.1.2.2.2, hv.1, sign_zero])).1 hz), hχ.2.2⟩

/-- The fans up to homotopy are the same. -/
theorem hasLooseFan (hγ : ∀ j, h (γ j 1) = 0) (hσ : σ = 1 ∨ σ = -1)
    (hF : HasLooseFan o h σ γ χ F) : HasLooseFan o h' σ γ χ F := by
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, h0, h1, hp⟩, hΘ⟩ := hF
  refine ⟨G, Θ, ⟨δ, hδ, K, hK, h0, h1, fun t => ⟨(hp t).1, H.isSidePinned hγ (hp t).2⟩⟩, ?_⟩
  rcases hσ with rfl | rfl
  · simpa only [one_mul, H.le_zero_iff, H.zero_le_iff] using hΘ
  · simpa only [neg_mul, one_mul, neg_nonneg, neg_nonpos, H.le_zero_iff, H.zero_le_iff] using hΘ

variable [T2Space M] {H₁ H₂ : Set M}

/-- The framed diagrams are the same, with the same rotations and twists. -/
theorem isCombed (hh' : ContMDiff I 𝓘(ℝ, ℝ) ∞ h') {θl : Fin g → ℝ} {ϑl ψl : Fin g → ℝ → ℝ}
    {θu : Fin g → ℝ} {ϑu ψu : Fin g → ℝ → ℝ}
    (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) :
    IsCombed o F H₁ H₂ α β h' θl ϑl ψl θu ϑu ψu := by
  have hzero : ∀ {p}, p ∈ H₁ ∩ H₂ → h p = 0 := fun {p} hp => by
    rw [hc.eq_lower, hc.eq_upper] at hp
    exact le_antisymm hp.1 hp.2
  have hα : ∀ i z, h (α i z) = 0 := fun i z => hzero (hc.isHeegaardDiagram.lower_subset i ⟨z, rfl⟩)
  have hβ : ∀ j z, h (β j z) = 0 := fun j z => hzero (hc.isHeegaardDiagram.upper_subset j ⟨z, rfl⟩)
  refine ⟨hc.isFraming, hc.isHeegaardDiagram, hh', ?_, ?_, fun p hp => ?_, fun i => ?_, fun j => ?_⟩
  · simpa only [H.le_zero_iff] using hc.eq_lower
  · simpa only [H.zero_le_iff] using hc.eq_upper
  · obtain ⟨i, hi⟩ := hc.regular p ((H.eq_zero_iff p).1 hp)
    obtain ⟨r, hr, e⟩ := H.exists_frameGradient ((H.eq_zero_iff p).1 hp)
    exact ⟨i, e F i ▸ mul_ne_zero hr.ne' hi⟩
  · obtain ⟨ψ₀, h0, hl, hθ, χ, hχ, e⟩ := hc.lower i
    exact ⟨ψ₀, h0, H.isCircleRotation (hα i) hl, hθ, χ, H.isZeroChart hχ, e⟩
  · obtain ⟨ψ₀, h0, hu, hθ, χ, hχ, e⟩ := hc.upper j
    exact ⟨ψ₀, h0, H.isCircleRotation (hβ j) hu, hθ, χ, H.isZeroChart hχ, e⟩

end HasSameSides

end General

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C}
  [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}

/-- **The scalar depends on the two sides only.** A diagram which presents a framing has the same
scalar for every function without critical points on the surface which has the same signs. -/
theorem IsLooseElement.congr_sides (hF : IsLooseElement P o F h α β χ z)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h')
    (hreg : ∀ p, h' p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' p ≠ 0)
    (hs : ∀ p, SignType.sign (h' p) = SignType.sign (h p)) : IsLooseElement P o F h' α β χ z := by
  obtain ⟨⟨h1, h2, h3, h4⟩, θl, ϑl, ψl, θu, ϑu, ψu, hc, hr⟩ := hF
  have H : HasSameSides (𝓡 3) h h' := by
    refine ⟨hs, fun p hp => ?_⟩
    have hle : ∀ q, h q ≤ 0 ↔ h' q ≤ 0 := fun q => by
      rw [← not_lt, ← sign_eq_one_iff, ← hs, sign_eq_one_iff, not_lt]
    have hge : ∀ q, 0 ≤ h q ↔ 0 ≤ h' q := fun q => by
      rw [← not_lt, ← sign_eq_neg_one_iff, ← hs, sign_eq_neg_one_iff, not_lt]
    obtain ⟨i, hi⟩ := hc.regular p hp
    exact exists_pos_smul_of_hasMFDerivAt (hc.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
      (hh'.mdifferentiableAt (by simp)).hasMFDerivAt (Set.ext hle) (Set.ext hge) hp
      (fun h0 => hi (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) h0))
      (hreg p (le_antisymm ((hle p).1 hp.le) ((hge p).1 hp.ge)))
  have hc' := H.isCombed hh' hc
  have hα : ∀ i, h (α i 1) = 0 := fun i =>
    le_antisymm (hc.isHeegaardDiagram.lower_subset i ⟨1, rfl⟩).1
      (hc.isHeegaardDiagram.lower_subset i ⟨1, rfl⟩).2
  have hβ : ∀ j, h (β j 1) = 0 := fun j =>
    le_antisymm (hc.isHeegaardDiagram.upper_subset j ⟨1, rfl⟩).1
      (hc.isHeegaardDiagram.upper_subset j ⟨1, rfl⟩).2
  refine ⟨⟨H.isSurfaceChart h1, h2, H.hasLooseFan hα (.inr rfl) h3, H.hasLooseFan hβ (.inl rfl) h4⟩,
    θl, ϑl, ψl, θu, ϑu, ψu, ?_, ?_⟩
  · have e1 := hc'.eq_lower
    have e2 := hc'.eq_upper
    rwa [e1, e2] at hc'
  · rwa [← hc'.eq_lower, ← hc'.eq_upper]

end FurtherProofs.KuperbergFramed
