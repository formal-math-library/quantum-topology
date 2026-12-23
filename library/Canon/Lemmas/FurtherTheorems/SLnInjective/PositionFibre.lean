/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays

/-!
# Fibred isotopies of space

The isotopies that bring a web to standard position act by an increasing function on the first
coordinate and by affine maps on the other two.  They extend to diffeomorphisms with compact
support, and they keep the upward direction.

## Main definitions and results

* `FurtherTheorems.SLnInjective.fibreMap`: the maps.
* `FurtherTheorems.SLnInjective.exists_family_fibreMap`: the extension of an isotopy of such maps.
* `FurtherTheorems.SLnInjective.fibreMap_image_upRay`: the images of rays.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The map which acts by `μ` on the first coordinate and on the other two by affine maps which
depend on the first one. -/
def fibreMap (μ α β γ δ : ℝ → ℝ) (p : Space) : Space :=
  !₂[μ (p 0), α (p 0) + β (p 0) * p 1, γ (p 0) + δ (p 0) * p 2]

/-- Families of fibred maps are smooth. -/
theorem contDiff_fibreMap {μ α β γ δ : ℝ → ℝ → ℝ} (hμ : ContDiff ℝ ∞ (uncurry μ))
    (hα : ContDiff ℝ ∞ (uncurry α)) (hβ : ContDiff ℝ ∞ (uncurry β))
    (hγ : ContDiff ℝ ∞ (uncurry γ)) (hδ : ContDiff ℝ ∞ (uncurry δ)) :
    ContDiff ℝ ∞ (uncurry fun s => fibreMap (μ s) (α s) (β s) (γ s) (δ s)) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  have hc : ∀ {g : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (uncurry g) →
      ContDiff ℝ ∞ fun q : ℝ × Space => g q.1 (q.2 0) := fun hg =>
    hg.comp (contDiff_fst.prodMk (hp 0))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hc hμ
  · exact (hc hα).add ((hc hβ).mul (hp 1))
  · exact (hc hγ).add ((hc hδ).mul (hp 2))

variable {μ α β γ δ : ℝ → ℝ}

/-- The differential of a fibred map. -/
theorem fderiv_fibreMap {p : Space} (hF : DifferentiableAt ℝ (fibreMap μ α β γ δ) p)
    (hμ : Differentiable ℝ μ) (hα : Differentiable ℝ α)
    (hβ : Differentiable ℝ β) (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ) (v : Space) :
    fderiv ℝ (fibreMap μ α β γ δ) p v = !₂[deriv μ (p 0) * v 0,
      deriv α (p 0) * v 0 + (deriv β (p 0) * v 0 * p 1 + β (p 0) * v 1),
      deriv γ (p 0) * v 0 + (deriv δ (p 0) * v 0 * p 2 + δ (p 0) * v 2)] := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hi : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i =>
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl)
  have hcomp : ∀ {g : ℝ → ℝ}, Differentiable ℝ g →
      HasDerivAt (fun t : ℝ => g ((p + t • v) 0)) (deriv g (p 0) * v 0) 0 := fun {g} hg => by
    have h : HasDerivAt (fun t : ℝ => g ((p + t • v) 0)) _ 0 :=
      (hg ((p + (0 : ℝ) • v) 0)).hasDerivAt.comp (0 : ℝ) (hi 0)
    rwa [zero_smul, add_zero] at h
  have h := EuclideanSurface.hasDerivAt_vec3 (hcomp hμ) ((hcomp hα).add ((hcomp hβ).mul (hi 1)))
    ((hcomp hγ).add ((hcomp hδ).mul (hi 2)))
  have h0 : p + (0 : ℝ) • v = p := by simp
  have h' := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0.symm ▸ hF.hasFDerivAt) hl
  simp only [h0] at h h'
  exact h'.unique h

/-- Fibred maps with increasing first coordinate and positive factors are injective. -/
theorem injective_fibreMap (hμ : StrictMono μ) (hβ : ∀ x, 0 < β x) (hδ : ∀ x, 0 < δ x) :
    Injective (fibreMap μ α β γ δ) := by
  intro p q h
  have h0 : μ (p 0) = μ (q 0) := congrArg (fun r : Space => r 0) h
  have h1 : α (p 0) + β (p 0) * p 1 = α (q 0) + β (q 0) * q 1 := congrArg (fun r : Space => r 1) h
  have h2 : γ (p 0) + δ (p 0) * p 2 = γ (q 0) + δ (q 0) * q 2 := congrArg (fun r : Space => r 2) h
  have e0 := hμ.injective h0
  rw [e0] at h1 h2
  ext i
  fin_cases i
  · exact e0
  · exact mul_left_cancel₀ (hβ _).ne' (add_left_cancel h1)
  · exact mul_left_cancel₀ (hδ _).ne' (add_left_cancel h2)

/-- **Fibred isotopies extend** to diffeomorphisms with compact support. -/
theorem exists_family_fibreMap {μ α β γ δ : ℝ → ℝ → ℝ} (hμ : ContDiff ℝ ∞ (uncurry μ))
    (hα : ContDiff ℝ ∞ (uncurry α)) (hβ : ContDiff ℝ ∞ (uncurry β))
    (hγ : ContDiff ℝ ∞ (uncurry γ)) (hδ : ContDiff ℝ ∞ (uncurry δ))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (μ s) x ∧ 0 < β s x ∧ 0 < δ s x)
    {K W O V : Set Space} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (h0 : ∀ y ∈ W, fibreMap (μ 0) (α 0) (β 0) (γ 0) (δ 0) y = y) (hO : IsOpen O) (hV : IsOpen V)
    (hfix : ∀ s, ∀ y ∈ V ∩ W, fibreMap (μ s) (α s) (β s) (γ s) (δ s) y = y)
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      fibreMap (μ s) (α s) (β s) (γ s) (δ s) y ∈ O ∨ y ∈ V) :
    ∃ Θ, IsSupportedFamily O Θ ∧
      ∀ᶠ y in 𝓝ˢ K, Θ 1 y = fibreMap (μ 1) (α 1) (β 1) (γ 1) (δ 1) y := by
  have hs : ∀ {g : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (uncurry g) → ∀ s, Differentiable ℝ (g s) :=
    fun {g} hg s => (hg.comp (contDiff_prodMk_right s)).differentiable (by simp)
  have hf := contDiff_fibreMap hμ hα hβ hγ hδ
  have hfs : ∀ s, Differentiable ℝ (fibreMap (μ s) (α s) (β s) (γ s) (δ s)) := fun s =>
    (hf.comp (contDiff_prodMk_right s)).differentiable (by simp)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Bijective (fderiv ℝ (fibreMap (μ s) (α s) (β s) (γ s) (δ s)) y) := fun s hs' y _ => by
    have hinj : Injective (fderiv ℝ (fibreMap (μ s) (α s) (β s) (γ s) (δ s)) y) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [fderiv_fibreMap (hfs s y) (hs hμ s) (hs hα s) (hs hβ s) (hs hγ s) (hs hδ s)] at hv
      obtain ⟨p0, p1, p2⟩ := hpos s hs' (y 0)
      have e0 : v 0 = 0 := by
        have := congrArg (fun r : Space => r 0) hv
        simpa [p0.ne'] using this
      ext i
      fin_cases i
      · exact e0
      · have := congrArg (fun r : Space => r 1) hv
        simpa [e0, p1.ne'] using this
      · have := congrArg (fun r : Space => r 2) hv
        simpa [e0, p2.ne'] using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hτ⟩ := exists_supportedFamily_extending hK hW hKW
    hf.contDiffOn h0 hO hV hfix (fun s hs' => (injective_fibreMap
      (strictMono_of_deriv_pos fun x => (hpos s hs' x).1) (fun x => (hpos s hs' x).2.1)
      fun x => (hpos s hs' x).2.2).injOn) hder hmaps
  exact ⟨Θ, hΘ, hτ.mono fun y hy => by rw [hy 1, hτ1]⟩

/-- The image of a ray of a curve under a fibred map. -/
theorem fibreMap_image_upRay {p d d' : Space} (hF : DifferentiableAt ℝ (fibreMap μ α β γ δ) p)
    (hμ : Differentiable ℝ μ) (hα : Differentiable ℝ α)
    (hβ : Differentiable ℝ β) (hγ : Differentiable ℝ γ) (hδ : Differentiable ℝ δ)
    (hδ0 : 0 < δ (p 0)) {c : ℝ → Space} {t : ℝ} (hc : HasDerivAt c d t) (hp : c t = p)
    (hc' : HasDerivAt (fun t => fibreMap μ α β γ δ (c t)) d' t) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fibreMap μ α β γ δ) '' upRay p d =
      upRay (fibreMap μ α β γ δ p) d' := by
  subst hp
  rw [tangentPairMap_image_upRay (b := δ (c t 0)) (c := 0) hδ0,
    (hF.hasFDerivAt.comp_hasDerivAt t hc).unique hc']
  rw [fderiv_fibreMap hF hμ hα hβ hγ hδ]
  ext i
  fin_cases i <;> simp

end FurtherTheorems.SLnInjective
