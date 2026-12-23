/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SLnSkein.Reversal
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.SLnWebs.Reparametrisation

/-!
# Curves with upward framing in a thickened manifold

The oriented framed points of a curve with upward vertical framing depend on the curve only, not on
its times, and maps of thickened manifolds which send vertical lines to vertical lines, upwards,
carry them to those of the image.

## Main definitions

* `FurtherTheorems.SLnInjective.upCurve`: the curve with upward framing.

## Main results

* `FurtherTheorems.SLnInjective.framedPoints_eq_of_reparam`: the oriented framed points of a curve do
  not depend on its times.
* `FurtherTheorems.SLnInjective.image_framedPoints_upCurve`: their images.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : ℝ → TangentBundle J M} {s u : Set ℝ} {φ : ℝ → ℝ}

/-- A curve run through at other times, with its framing multiplied by positive numbers, has the
same oriented framed points. -/
theorem framedPoints_eq_of_reparam (hs : UniqueDiffOn ℝ s)
    (hG : ∀ t ∈ u, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (G t).proj) u t)
    (hφ : DifferentiableOn ℝ φ s) (hφ' : ∀ t ∈ s, 0 < derivWithin φ s t) (him : φ '' s = u)
    (hp : ∀ t ∈ s, (G (φ t)).proj = (F t).proj)
    (hf : ∀ t ∈ s, ∃ b : ℝ, 0 < b ∧ @Eq E (F t).2 (b • (show E from (G (φ t)).2))) :
    framedPoints F s = framedPoints G u := by
  have hmaps : MapsTo φ s u := fun t ht => him ▸ mem_image_of_mem φ ht
  have hv : ∀ t ∈ s, @Eq E (curveVelocity F s t)
      (derivWithin φ s t • (show E from curveVelocity G u (φ t))) := fun t ht =>
    curveVelocity_eq_smul (hs t ht) ht (hG _ (hmaps ht)) (hφ t ht) hmaps hp
  have key : ∀ (α β γ d b : ℝ) (v w : E), β • b • w + γ • d • v = (β * b) • w + (γ * d) • v :=
    fun α β γ d b v w => by rw [smul_smul, smul_smul]
  ext x
  constructor
  · rintro ⟨t, ht, α, β, γ, hα, hβ, rfl⟩
    obtain ⟨b, hb, hfb⟩ := hf t ht
    refine ⟨φ t, hmaps ht, α * derivWithin φ s t, β * b, γ * derivWithin φ s t,
      mul_pos hα (hφ' t ht), mul_pos hβ hb, tangentPair_ext (hp t ht).symm ?_ ?_⟩
    · exact (congrArg (α • · : E → E) (hv t ht)).trans (smul_smul _ _ _)
    · exact (congrArg₂ (fun w v : E => β • w + γ • v) hfb (hv t ht)).trans (key α β γ _ _ _ _)
  · rintro ⟨r, hr, α, β, γ, hα, hβ, rfl⟩
    obtain ⟨t, ht, rfl⟩ := him.symm ▸ hr
    obtain ⟨b, hb, hfb⟩ := hf t ht
    have hd := hφ' t ht
    refine ⟨t, ht, α / derivWithin φ s t, β / b, γ / derivWithin φ s t, div_pos hα hd,
      div_pos hβ hb, tangentPair_ext (hp t ht) ?_ ?_⟩
    · refine Eq.symm ((congrArg ((α / derivWithin φ s t) • · : E → E) (hv t ht)).trans ?_)
      exact (smul_smul _ _ _).trans (congrArg
        (fun a : ℝ => a • (show E from curveVelocity G u (φ t))) (div_mul_cancel₀ _ hd.ne'))
    · refine Eq.symm ((congrArg₂ (fun w v : E => (β / b) • w + (γ / derivWithin φ s t) • v) hfb
        (hv t ht)).trans ?_)
      exact (key α _ _ _ _ _ _).trans (congrArg₂ (fun a c : ℝ => a • (show E from (G (φ t)).2) +
        c • (show E from curveVelocity G u (φ t))) (div_mul_cancel₀ _ hb.ne')
          (div_mul_cancel₀ _ hd.ne'))

/-- The oriented framed points of a curve over a set are those of a part of the curve. -/
theorem framedPoints_inter_pairsOver {D : Set M} (hu : UniqueDiffOn ℝ u)
    (hF : ∀ t ∈ u, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t)
    (h : ∀ t, t ∈ u ↔ t ∈ s ∧ (F t).proj ∈ D) :
    framedPoints F s ∩ pairsOver D = framedPoints F u := by
  have hv : ∀ t ∈ u, @Eq E (curveVelocity F u t) (curveVelocity F s t) := fun t ht =>
    congrArg (fun L : ℝ →L[ℝ] E => L 1) (mfderivWithin_subset (fun t ht => ((h t).1 ht).1)
      (hu t ht).uniqueMDiffWithinAt (hF t ht))
  ext x
  constructor
  · rintro ⟨⟨t, ht, a, b, c, ha, hb, rfl⟩, hD⟩
    have htu := (h t).2 ⟨ht, hD⟩
    exact ⟨t, htu, a, b, c, ha, hb, tangentPair_ext rfl (congrArg (a • · : E → E) (hv t htu).symm)
      (congrArg (b • (show E from (F t).2) + c • · : E → E) (hv t htu).symm)⟩
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨⟨t, ((h t).1 ht).1, a, b, c, ha, hb, tangentPair_ext rfl
      (congrArg (a • · : E → E) (hv t ht))
      (congrArg (b • (show E from (F t).2) + c • · : E → E) (hv t ht))⟩, ((h t).1 ht).2⟩

end Curves

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map which sends the vertical line through a point to a vertical line sends vertical vectors
to vertical vectors. -/
theorem mfderiv_vertical {Φ : M × ℝ → N × ℝ} {x : M} {y : N} {a : ℝ → ℝ} {h a' : ℝ}
    (hΦ : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (J'.prod 𝓘(ℝ, ℝ)) Φ (x, h))
    (he : ∀ t, Φ (x, t) = (y, a t)) (ha : HasDerivAt a a' h) :
    mfderiv (J.prod 𝓘(ℝ, ℝ)) (J'.prod 𝓘(ℝ, ℝ)) Φ (x, h) ((0 : E), (1 : ℝ)) = ((0 : E'), a') := by
  have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (x, t)) h :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) h hΦ hj
  have h2 : Φ ∘ (fun t : ℝ => (x, t)) = (fun t : ℝ => (y, t)) ∘ a := funext he
  have h3 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := J'.prod 𝓘(ℝ, ℝ)) h
    (g := fun t : ℝ => (y, t)) (f := a)
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) ha.differentiableAt.mdifferentiableAt
  rw [h2, h3, mfderiv_prod_right, mfderiv_prod_right, mfderiv_eq_fderiv] at h1
  have h4 := congr($h1 (1 : ℝ))
  refine h4.symm.trans (Prod.ext rfl ?_)
  show fderiv ℝ a h (1 : ℝ) = a'
  rw [fderiv_apply_one_eq_deriv, ha.deriv]

variable (J) in
/-- The curve `γ` in a thickened manifold with upward framing. -/
def upCurve (γ : ℝ → M × ℝ) (t : ℝ) : TangentBundle (J.prod 𝓘(ℝ, ℝ)) (M × ℝ) :=
  ⟨γ t, ((0 : E), (1 : ℝ))⟩

/-- **Images of curves with upward framing** under a map which sends the vertical lines through the
curve to vertical lines, upwards. -/
theorem image_framedPoints_upCurve {Φ : M × ℝ → N × ℝ} {γ : ℝ → M × ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hγ : ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) γ s t)
    (hΦ : ∀ t ∈ s, MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (J'.prod 𝓘(ℝ, ℝ)) Φ (γ t))
    (hup : ∀ t ∈ s, ∃ (y : N) (a : ℝ → ℝ) (a' : ℝ), 0 < a' ∧ HasDerivAt a a' (γ t).2 ∧
      ∀ h, Φ ((γ t).1, h) = (y, a h)) :
    tangentPairMap Φ '' framedPoints (upCurve J γ) s = framedPoints (upCurve J' (Φ ∘ γ)) s := by
  rw [← framedPoints_mapCurve hΦ hγ hs.uniqueMDiffOn]
  refine framedPoints_eq_of_reparam (φ := id) hs (fun t ht => (hΦ t ht).comp_mdifferentiableWithinAt
    t (hγ t ht)) differentiableOn_id (fun t ht => ?_) (image_id s) (fun _ _ => rfl) fun t ht => ?_
  · rw [derivWithin_id _ _ (hs t ht)]
    exact one_pos
  · obtain ⟨y, a, a', ha', ha, he⟩ := hup t ht
    refine ⟨a', ha', (mfderiv_vertical (hΦ t ht) he ha).trans (Prod.ext (smul_zero a').symm ?_)⟩
    exact (mul_one a').symm

end Vertical

end FurtherTheorems.SLnInjective
