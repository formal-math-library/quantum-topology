/-
Lemmas only: bands and frames carried along a diffeomorphism of surfaces.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.StageSlide
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Moves carried along diffeomorphisms

A diffeomorphism of surfaces carries bands to bands and tangencies of their cores to such, and an
orientation preserving one carries frames of slides to frames with the carried thin families.

## Main definitions

* `FurtherProofs.ContactClass.carriedFrame`: carried frames.

## Main results

* `FurtherProofs.ContactClass.isBandFamily_carried`: carried bands.
* `FurtherProofs.ContactClass.isTangencyAt_carried`: carried tangencies.
* `FurtherProofs.ContactClass.thinFamily_carriedFrame`: carried thin families.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open FloerTheory FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] (ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {K : Set S} {K' : Set S'}

/-- **Bands are carried along.** -/
theorem isBandFamily_carried {n : Type*} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    (hK : ∀ x, ψ x ∈ K' → x ∈ K) : IsBandFamily K' fun i => ψ ∘ G i where
  isBand i :=
    { contMDiff := ψ.contMDiff.comp (hG.isBand i).contMDiff
      periodic := fun s t => congrArg ψ ((hG.isBand i).periodic s t)
      isLocalDiffeomorphAt := fun p hp =>
        ((hG.isBand i).isLocalDiffeomorphAt p hp).comp _ _ (ψ.isLocalDiffeomorph _)
      injective := fun p q hp hq h => (hG.isBand i).injective p q hp hq (ψ.injective h) }
  eq_of_apply_eq i j p q hp hq h := hG.eq_of_apply_eq i j p q hp hq (ψ.injective h)
  notMem i p hp h := hG.notMem i p hp (hK _ h)

/-- The velocity of a carried curve. -/
private theorem curveVelocity_carried {γ : ℝ → S} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) : curveVelocity (ψ ∘ γ) t =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (γ t) : ℂ →L[ℝ] ℂ) (curveVelocity γ t) :=
  mfderiv_comp_apply t (ψ.mdifferentiable (by simp) _) hγ _

/-- **Tangencies are carried along.** -/
theorem isTangencyAt_carried {n m : Type*} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    {h : n → ℝ → ℝ} {α : m → ℝ → S} (hα : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (α j)) {i₀ : n}
    {u₀ : ℝ} {q : ℝ → ℝ} {ρ : ℝ} (W : IsTangencyAt G h α i₀ u₀ q ρ) :
    IsTangencyAt (fun i => ψ ∘ G i) h (fun j => ψ ∘ α j) i₀ u₀ q ρ :=
  { W with
    ne_of_eq_zero := fun i j σ u hu he => W.ne_of_eq_zero i j σ u hu (ψ.injective he)
    transverse := fun i j σ u he hne => by
      have he' : α j σ = G i (u, 0) := ψ.injective he
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun v => G i (v, 0)) u :=
        ((hG.isBand i).contMDiff.mdifferentiable (by simp) _).comp u
          (((contDiff_id.prodMk contDiff_const).contMDiff (n := ∞)).mdifferentiable (by simp) u)
      have e₁ := curveVelocity_carried ψ ((hα j).mdifferentiable (by simp) σ)
      have e₂ := curveVelocity_carried ψ hc
      have hs : ∀ x y : ℂ, signedArea x y = ((starRingEnd ℂ) x * y).im := fun x y => by
        simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [he'] at e₁
      exact ((congrArg₂ signedArea e₁ e₂).trans ((hs _ _).trans (MOV.im_conj_mul_apply
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (G i (u, 0)) : ℂ →L[ℝ] ℂ) (curveVelocity (α j) σ)
        (curveVelocity (fun v => G i (v, 0)) u)))).trans_ne (mul_ne_zero
          (MOV.det_mfderiv_ne_zero ψ _) (hs _ _ ▸ W.transverse i j σ u he' fun h =>
            hne (congrArg ψ h)))
    square := fun u y hu hy => (exists_congr fun j => exists_congr fun σ =>
      ψ.injective.eq_iff).trans (W.square u y hu hy) }

section Frame

variable [RiemannSurface S] [RiemannSurface S'] {d : ℕ}

/-- The frame that an orientation preserving diffeomorphism carries along. -/
def carriedFrame {ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'} (hψ : IsOrientationPreservingOn ψ univ)
    (hK : ∀ x, ψ x ∈ K' → x ∈ K) (B : SlideFrame S d K) : SlideFrame S' d K' where
  kept := B.kept
  slid := B.slid
  kept_ne := B.kept_ne
  shape := B.shape
  δ := B.δ
  small := B.small
  chart := ψ ∘ B.chart
  domain := B.domain
  window := B.window
  isDisc := ⟨B.isDisc.isOpen, ψ.contMDiff.comp_contMDiffOn B.isDisc.contMDiffOn,
    ψ.injective.comp_injOn B.isDisc.injOn, fun z hz =>
      BP.det_mfderiv_comp_pos
        ((B.isDisc.contMDiffOn.contMDiffAt (B.isDisc.isOpen.mem_nhds hz)).mdifferentiableAt
          (by simp))
        (ψ.mdifferentiable (by simp) _) (B.isDisc.det_pos z hz) (hψ _ (mem_univ _))⟩
  isOpen_window := B.isOpen_window
  window_subset := B.window_subset
  enlarge_subset := B.enlarge_subset
  disjoint_avoid := by
    rw [image_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    exact disjoint_left.1 B.disjoint_avoid hx (hK x h)
  shell l := ψ ∘ B.shell l
  isBandFamily_shell := isBandFamily_carried ψ B.isBandFamily_shell hK
  shell_kept := congrArg (ψ ∘ ·) B.shell_kept
  shell_slid := congrArg (ψ ∘ ·) B.shell_slid
  shell_window l h1 h2 p hp := by
    rintro ⟨z, hz, e⟩
    exact B.shell_window l h1 h2 p hp ⟨z, hz, ψ.injective e⟩
  coreCurve l := ψ ∘ B.coreCurve l
  isSmoothEmbedding_coreCurve l :=
    haveI := SmoothEmbedding.isManifold_real S
    haveI := SmoothEmbedding.isManifold_real S'
    (B.isSmoothEmbedding_coreCurve l).diffeomorph_comp ψ
  range_coreCurve l := by
    rw [range_comp, B.range_coreCurve, ← range_comp]
    rfl

variable {ψ} {hψ : IsOrientationPreservingOn ψ univ} {hK : ∀ x, ψ x ∈ K' → x ∈ K}
  {B : SlideFrame S d K}

/-- The parameters stay small. -/
theorem IsThinParam.carriedFrame [CompactSpace S] [CompactSpace S'] {ν η : ℝ}
    (h : IsThinParam B ν η) : IsThinParam (carriedFrame hψ hK B) ν η :=
  ⟨h.ν_pos, h.ν_le, h.ν_unit, h.ν_height, h.η_pos, h.η_le, h.η_lt⟩

/-- **Thin families are carried along.** -/
theorem thinFamily_carriedFrame [CompactSpace S] [CompactSpace S'] (ν η : ℝ) (l : Fin d) :
    thinFamily (carriedFrame hψ hK B) ν η l = ψ ∘ thinFamily B ν η l := by
  by_cases hs : l = B.slid
  · subst hs
    exact (thinFamily_slid (carriedFrame hψ hK B) ν η).trans
      (congrArg (ψ ∘ ·) (thinFamily_slid B ν η).symm)
  by_cases hk : l = B.kept
  · subst hk
    exact (thinFamily_kept (carriedFrame hψ hK B) ν η).trans
      (congrArg (ψ ∘ ·) (thinFamily_kept B ν η).symm)
  · exact (thinFamily_other (carriedFrame hψ hK B) ν η hs hk).trans
      (congrArg (ψ ∘ ·) (thinFamily_other B ν η hs hk).symm)

/-- The corners are carried along. -/
theorem thinCorners_carriedFrame [CompactSpace S] [CompactSpace S'] :
    thinCorners (carriedFrame hψ hK B) = ψ '' thinCorners B := by
  simp only [thinCorners, image_iUnion, image_image]
  rfl

/-- Carried back, a frame with the pants of the carried frame has the pants of the frame. -/
theorem hasSamePants_carriedFrame {B' : SlideFrame S' d K'}
    (h : HasSamePants (carriedFrame hψ hK B) B')
    {hψ' : IsOrientationPreservingOn ψ.symm univ} {hK' : ∀ x, ψ.symm x ∈ K → x ∈ K'} :
    HasSamePants B (carriedFrame hψ' hK' B') where
  kept := h.kept
  slid := h.slid
  shape := h.shape
  chart := by
    show ψ.symm ∘ B'.chart = B.chart
    rw [h.chart]
    exact funext fun z => ψ.symm_apply_apply _
  coreCurve := by
    show (fun l => ψ.symm ∘ B'.coreCurve l) = B.coreCurve
    rw [h.coreCurve]
    exact funext fun l => funext fun z => ψ.symm_apply_apply _

end Frame

end FurtherProofs.ContactClass

end
