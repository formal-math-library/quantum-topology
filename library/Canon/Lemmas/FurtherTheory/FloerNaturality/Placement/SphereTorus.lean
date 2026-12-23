/-
The connected sum of a sphere with a torus is the torus.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.ModelSum
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.FurtherProofs.LightFloer.Surface.PuncturedPlaneSphere
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.GenusZero

/-!
# The connected sum of a sphere with a torus

A surface of genus zero is the Riemann sphere, so it has a holomorphic coordinate onto the plane off
any given point.  At the centre of this coordinate the connected sum with the torus of two angles is
the torus again.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_sphereChart`: the coordinate.
* `FurtherTheory.FloerNaturality.Placement.exists_diffeomorph_torus`: the connected sum.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
  Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A surface of genus zero is the Riemann sphere, with any given point at zero. -/
theorem exists_sphere (hS : Surface.IsOfType S 0 0 0) (b : S) :
    ∃ u : S ≃ₜ OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u.symm ∧
      u b = ((0 : ℂ) : OnePoint ℂ) := by
  have := hS.compactSpace
  have := hS.connectedSpace
  obtain ⟨f, hf⟩ := StableMappingClass.Moduli.exists_isAffineCoordinate
    (Diag.finrank_holomorphicOneForms_of_isOfType hS) b
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isAffineCoordinate
    (Diag.finrank_holomorphicOneForms_of_isOfType Surface.isOfType_onePoint_complex')
    ((0 : ℂ) : OnePoint ℂ)
  obtain ⟨e, he, -⟩ := StableMappingClass.Moduli.exists_biholomorph_of_isAffineCoordinate hf hg
    one_ne_zero 0
  exact ⟨⟨e.toEquiv, e.mdifferentiable_toFun.continuous, e.mdifferentiable_invFun.continuous⟩,
    e.mdifferentiable_toFun, e.mdifferentiable_invFun, he⟩

/-- **The coordinate of a surface of genus zero** off a point. At its centre the torus is the
connected sum of the surface with the torus. -/
theorem exists_sphereChart (hS : Surface.IsOfType S 0 0 0) (b : S) :
    ∃ z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, z.source = {b}ᶜ ∧ z.target = univ ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (e₁ : OpenPartialHomeomorph S AngleTorus)
        (e₂ : OpenPartialHomeomorph AngleTorus AngleTorus),
        IsPlumbing z torusCoordinate ε e₁ e₂ ∧ ∀ y, e₂ y = y := by
  obtain ⟨u, hu, hu', hb⟩ := exists_sphere hS b
  have hsrc : (u.toOpenPartialHomeomorph ≫ₕ chartInfty).source = u ⁻¹' chartInfty.source := by
    simp
  have h0 : ∀ x : OnePoint ℂ, x ∈ chartInfty.source ↔ x ≠ ((0 : ℂ) : OnePoint ℂ) := fun x => by
    rw [chartInfty_source, mem_preimage]
    refine OnePoint.ne_infty_iff_exists.symm.trans (not_congr ⟨fun h => ?_, fun h => ?_⟩)
    · rw [← sphereInv_sphereInv x, h, sphereInv_infty]
    · rw [h, sphereInv_zero]
  have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u.toOpenPartialHomeomorph ≫ₕ chartInfty)
      (u.toOpenPartialHomeomorph ≫ₕ chartInfty).source := by
    rw [hsrc]
    have hc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartInfty chartInfty.source :=
      (contMDiffOn_of_mem_maximalAtlas (n := ω) (IsManifold.subset_maximalAtlas
        (Or.inr rfl))).mdifferentiableOn (by simp)
    exact hc.comp hu.mdifferentiableOn fun x hx => hx
  obtain ⟨h1, h2⟩ := FloerTheory.StageEdges.contMDiffOn_omega_and_symm hmd
  refine ⟨_, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ h1 h2, ?_, ?_, fun ε hε => ?_⟩
  · rw [hsrc]
    ext x
    rw [mem_preimage, h0, mem_compl_singleton_iff, ← hb]
    exact u.injective.ne_iff
  · simp [chartInfty_target]
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := isGlued_oldMap_newMap hε.1 hε.2
    refine ⟨u.toOpenPartialHomeomorph ≫ₕ oldMap hε.1, newMap ε hε.2.le,
      ⟨?_, g2, ?_, g4, ?_, fun x hx y hy => ?_⟩, fun y => rfl⟩
    · have h3 : (u.toOpenPartialHomeomorph ≫ₕ chartInfty).symm '' closedBall 0 ε =
          u.symm '' (chartInfty.symm '' closedBall 0 ε) := image_comp u.symm chartInfty.symm _
      rw [h3, u.image_symm, ← preimage_compl, ← g1]
      simp
    · refine g3.comp hu.mdifferentiableOn fun x hx => hx.2
    · simpa using g5
    · rw [hsrc]
      exact g6 (u x) hx.2 y hy

end

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {z : OpenPartialHomeomorph S ℂ}
  {ε : ℝ} {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph AngleTorus S'}

/-- **The connected sum with a torus is the torus** when one with the same coordinates is. -/
theorem exists_diffeomorph_torus (h : IsPlumbing z torusCoordinate ε e₁ e₂)
    (h' : ∃ (e₁ : OpenPartialHomeomorph S AngleTorus)
      (e₂ : OpenPartialHomeomorph AngleTorus AngleTorus),
      IsPlumbing z torusCoordinate ε e₁ e₂ ∧ ∀ y, e₂ y = y) :
    ∃ σ : S' ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus, ∀ y ∈ e₂.source, σ (e₂ y) = y := by
  obtain ⟨d₁, d₂, h', hd⟩ := h'
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  have h1 : e₁.source = d₁.source := a1.trans b1.symm
  have h2 : e₂.source = d₂.source := a2.trans b2.symm
  obtain ⟨G, hG, hG', -, hG₂⟩ := exists_homeomorph_of_parts a3 a4 b3 b4 a5 h1.le h2.le
    (by rw [h1, h2, d₁.image_source_eq_target, d₂.image_source_eq_target, b5])
    fun x hx y hy => (a6 x hx y hy).trans (b6 x (h1 ▸ hx) y (h2 ▸ hy)).symm
  exact ⟨⟨G.toEquiv, (Transport.contMDiff_omega hG).of_le le_top,
    (Transport.contMDiff_omega hG').of_le le_top⟩, fun y hy => (hG₂ y hy).trans (hd y)⟩

end FurtherTheory.FloerNaturality.Placement

end
