/-
Two framings with fans up to homotopy and a path of framings between fans over the same discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.CommonDiscs
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FramingNumber

/-!
# Framings with fans over the same discs

Two framings which agree off one side of the surface and have fans on this side up to homotopy are
compared. One of them is carried by a diffeomorphism which changes nothing off this side, such that
the two fans have the same discs. Then the paths to the fans are joined to one path of framings,
which is prescribed off this side only.

## Main results

* `IsSideHomotopic.transfer`: a path for a framing which is the same on the surface.
* `HasLooseFan.exists_pinned_path`: the path between the fans.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}
  {F F' G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of a framing on one side depends on its values on the surface and in the ball of this
side. -/
theorem IsSidePinned.congr_ball (hF : IsSidePinned h σ γ χ δ F) (hγ : ∀ j z, h (γ j z) = 0)
    (hG : ∀ p, h p = 0 ∨ p ∈ χ '' startBall σ → G p = F p) : IsSidePinned h σ γ χ δ G := by
  have hgrad : ∀ p, h p = 0 → frameGradient G h p = frameGradient F h p := fun p hp => by
    funext i
    rw [frameGradient, frameGradient, hG p (.inl hp)]
  have hball : ∀ v ∈ startBall σ, G (χ v) = F (χ v) := fun v hv =>
    hG _ (.inr (mem_image_of_mem χ hv))
  have hv : ∀ j τ, frameVelocity G (γ j) τ = frameVelocity F (γ j) τ := fun j τ =>
    frameVelocity_congr EventuallyEq.rfl (hG _ (.inl (hγ j _)))
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hball v hv ▸ hF.model v hv,
    fun v hv => hball v hv ▸ hF.vertical v hv, fun p hp hz hpos => ?_⟩
  · rw [IsCombingZero, hgrad _ (hγ j 1)]
    exact hF.zero j
  · rw [hv, hv]
    exact hF.leaves j τ hτ
  · rw [IsCombingZero, hgrad p hp] at hz
    rw [hgrad p hp] at hpos
    exact hF.mem p hp hz hpos

/-- **The path for a framing which is the same on the surface** and in the ball in which the fan of
the side starts. Where the framings agree, the paths do. -/
theorem IsSideHomotopic.transfer (hF : IsSideHomotopic o h σ γ χ F F') (hG : IsFraming o G)
    (hγ : ∀ j z, h (γ j z) = 0) (hGF : ∀ p, h p = 0 ∨ p ∈ χ '' startBall σ → G p = F p) :
    ∃ G', IsSideHomotopic o h σ γ χ G G' ∧ ∀ p, G p = F p → G' p = F' p := by
  obtain ⟨δ, hδ, K, hK, rfl, rfl, hp⟩ := hF
  have hK0 : IsFraming o (K 0) := (hp 0).1
  have hdet : ∀ t x, 0 < (frameRatio (K 0) (K t) x).det := fun t x =>
    det_frameRatio_pos (hK0.2 x) ((hp t).1.2 x)
  have hL : ∀ t p, G p = K 0 p → frameMul G (frameRatio (K 0) (K t)) p = K t p := fun t p h1 => by
    refine LinearEquiv.ext fun v => ?_
    rw [frameMul_apply G _ (bijective_frameRatio p), frameRatio_apply, h1,
      LinearEquiv.apply_symm_apply]
  refine ⟨_, ⟨δ, hδ, fun t => frameMul G (frameRatio (K 0) (K t)), continuous_frameMul_family hG
    (continuous_frameRatio hK hK0) hdet, ?_, rfl, fun t => ⟨isFraming_frameMul hG
      ((continuous_frameRatio hK hK0).comp (Continuous.prodMk_right t)) (hdet t),
      (hp t).2.congr_ball hγ fun p h1 => hL t p (hGF p h1)⟩⟩, hL 1⟩
  refine funext fun p => LinearEquiv.ext fun v => ?_
  rw [frameMul_apply G _ (bijective_frameRatio p), frameRatio_apply, LinearEquiv.symm_apply_apply]

/-- **Two framings with fans up to homotopy which agree off one side** have the same numbers as two
framings with fans over the same discs; these are joined, off this side, by a path of framings which
keep their form. -/
theorem HasLooseFan.exists_pinned_path [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (hF : HasLooseFan o h σ γ χ F) (hG : HasLooseFan o h σ γ χ G) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hFG : ∀ p, σ * h p ≤ 0 → G p = F p) (hball : ∀ v ∈ startBall σ, G (χ v) = F (χ v)) :
    ∃ (G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (Θ Θ' : EuclideanSpace ℝ (Fin 3) → M) (δ : ℝ)
      (L : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      (∀ p, HasFramingNumber o F p → HasFramingNumber o (L 0) p) ∧
      (∀ p, HasFramingNumber o G p → HasFramingNumber o G' p) ∧ 0 < δ ∧
      (Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
        (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ t, IsFraming o (L t) ∧ IsSidePinned h σ γ χ δ (L t)) ∧ IsFraming o G' ∧
      (∀ p, σ * h p ≤ 0 ∨ p ∈ χ '' startBall σ → L 1 p = G' p) ∧
      IsFan (L 0) {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ ∧
      IsFan G' {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ' ∧
      Θ '' {v | 0 < σ * v 2} = Θ' '' {v | 0 < σ * v 2} := by
  obtain ⟨G', Θ', hGG', hΘ'⟩ := hG
  obtain ⟨T, G₁, Θ, hT, hfix, hTG, hΘ, himage⟩ := hF.exists_same_discs hσ hh hreg hχ hoff hΘ'
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hTF : ∀ p, σ * h p ≤ 0 ∨ p ∈ χ '' startBall σ → mapFraming T (by simp) F p = G p :=
    fun p hp => by
      rw [mapFraming_of_eventuallyEq T (eventually_nhdsSet_iff_forall.1 hfix p hp)]
      rcases hp with hp | ⟨v, hv, rfl⟩
      exacts [(hFG p hp).symm, (hball v hv).symm]
  have hF₁ : IsFraming o (mapFraming T (by simp) F) := by
    obtain ⟨_, _, K, _, h0, _, hp⟩ := hTG
    exact h0 ▸ (hp 0).1
  obtain ⟨G₂, hG₂, heq⟩ := hGG'.transfer hF₁ (fun j z => eq_zero_of_isFan hσ0 hΘ' j z)
    fun p hp => hTF p (hp.imp_left fun h0 => by rw [h0, mul_zero])
  obtain ⟨δ, hδ, L, hL, hL0, hL1, hp⟩ := hTG.symm.trans hG₂
  have hhom : ∀ {F₁ F₂ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p},
      IsSideHomotopic o h σ γ χ F₁ F₂ → FramingHomotopic o F₁ F₂ := by
    rintro F₁ F₂ ⟨_, _, K, hK, h0, h1, hp⟩
    exact ⟨K, hK, fun t => (hp t).1, h0, h1⟩
  refine ⟨G', Θ, Θ', δ, L, fun p hp => ?_, fun p hp => hp.congr (hhom hGG'), hδ, hL, hp, ?_,
    fun p hp => ?_, hL0 ▸ hΘ, hΘ', himage⟩
  · rw [hL0]
    exact (hp.map_diffeomorph T hT fun x v => mapFraming_apply ..).congr (hhom hTG)
  · obtain ⟨_, _, K, _, _, h1, hp⟩ := hGG'
    exact h1 ▸ (hp 1).1
  · rw [hL1]
    exact heq p (hTF p hp)

end FurtherProofs.KuperbergFramed
