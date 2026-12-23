/-
Continuous frames of the tangent lines at the places of the last marks.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.VerticalDisc

/-!
# Vertical frames

Over a model family a frame of the tangent lines at the places which the last marks have once they
are forgotten is continuous when its values on the velocities of converging discs converge.  Then
isomorphisms of converging curves have converging matrices in such frames.

## Main definitions

* `GromovWitten.IsVerticalFrame`: continuous frames over a model family.
* `GromovWitten.verticalDeriv`: the derivative of an isomorphism.

## Main results

* `GromovWitten.IsVerticalFrame.tendsto_verticalDeriv`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The numbers `c a` are frames of the tangent lines at the vertical points of the curves of a
model family which are continuous over `U`: their values on the velocities of converging discs
converge. -/
structure IsVerticalFrame {C' : StableNodalCurve g (n + 1)} (F : CoverDiscs C')
    (hN : ∃ f P r, F.Normalises f P r) (U : Set (Fin F.paramDim → ℂ))
    (c : (Fin F.paramDim → ℂ) → ℂ) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  ne_zero : ∀ a, c a ≠ 0
  tendsto : ∀ a ∈ U, ∀ p h, IsModelLimit F hN a p h → ∀ ρ P Q, IsDiscLimit h ρ P Q →
    (∀ᶠ k in atTop, P k 0 = verticalPoint (F.curveFamily hN (p k))) →
    Q 0 = verticalPoint (F.curveFamily hN a) →
      Tendsto (fun k => c (p k) * curveDeriv (P k) 0 1) atTop (𝓝 (c a * curveDeriv Q 0 1))

/-- The derivative of an isomorphism at the vertical point. -/
def verticalDeriv {C' D' : StableNodalCurve g (n + 1)} (e : Biholomorph C'.carrier D'.carrier) :
    ℂ ≃ₗ[ℂ] ℂ :=
  .ofInjectiveEndo (curveDeriv e.toEquiv (verticalPoint C') : ℂ →ₗ[ℂ] ℂ) <|
    (injective_iff_map_eq_zero _).2 fun _ h => by_contra fun hv =>
      curveDeriv_biholomorph_ne_zero e _ hv h

/-- The velocity of the image of a disc at the vertical point. -/
theorem curveDeriv_comp_disc {C' D' : StableNodalCurve g (n + 1)}
    (e : Biholomorph C'.carrier D'.carrier) {ρ : ℝ} (hρ : 0 < ρ) {P : ℂ → C'.carrier}
    (hP : IsDisc ρ P) (h0 : P 0 = verticalPoint C') :
    curveDeriv (e.toEquiv ∘ P) 0 1 = verticalDeriv e 1 * curveDeriv P 0 1 := by
  refine (curveDeriv_comp_at (f' := ⇑e.toEquiv) (e.mdifferentiable_toFun _)
    (hP.mdifferentiableAt 0 (by simpa)) 1).trans ?_
  rw [h0, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rfl

/-- **Vertical frames agree**: isomorphisms of converging curves have converging matrices. -/
theorem IsVerticalFrame.tendsto_verticalDeriv (hg : 2 < 2 * g + n)
    {C C' : StableNodalCurve g (n + 1)} {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
    {F' : CoverDiscs C'} {hN' : ∃ f P r, F'.Normalises f P r} {U c U' c'}
    (hc : IsVerticalFrame F hN U c) (hc' : IsVerticalFrame F' hN' U' c') {a a'} (ha : a ∈ U)
    (ha' : a' ∈ U') {p p' h h'} (H : IsModelLimit F hN a p h) (H' : IsModelLimit F' hN' a' p' h')
    {e : ∀ k, Biholomorph (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : Biholomorph (F.curveFamily hN a).carrier
      (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) :
    Tendsto (fun k => c' (p' k) * verticalDeriv (e k) 1 / c (p k)) atTop
      (𝓝 (c' a' * verticalDeriv γ 1 / c a)) := by
  refine tendsto_of_strictMono fun φ hφ => ?_
  obtain ⟨ψ, hψ, ρ, P, Q, hQ, hP0, hQ0⟩ := exists_isDiscLimit hg (H.comp hφ).isNearLimit
  refine ⟨ψ, hψ, ?_⟩
  have h1 := hc.tendsto a ha _ _ ((H.comp hφ).comp hψ) ρ P Q hQ hP0 hQ0
  have h2 := hc'.tendsto a' ha' _ _ ((H'.comp hφ).comp hψ) ρ _ _
    (hQ.comp_iso hγ ((hl.comp_strictMono hφ).comp_strictMono hψ))
    (hP0.mono fun k hk => (congrArg _ hk).trans (apply_verticalPoint (he _)))
    ((congrArg _ hQ0).trans (apply_verticalPoint hγ))
  have hne := hQ.isDisc_limit.curveDeriv_ne_zero hQ.pos
  have h3 := h2.div h1 (mul_ne_zero (hc.ne_zero a) hne)
  rw [curveDeriv_comp_disc γ hQ.pos hQ.isDisc_limit hQ0, ← mul_assoc,
    mul_div_mul_right _ _ hne] at h3
  refine h3.congr' ((hQ.isDisc.and hP0).mono fun k hk => ?_)
  rw [Pi.div_apply, curveDeriv_comp_disc _ hQ.pos hk.1 hk.2, ← mul_assoc,
    mul_div_mul_right _ _ (hk.1.curveDeriv_ne_zero hQ.pos)]

end GromovWitten
