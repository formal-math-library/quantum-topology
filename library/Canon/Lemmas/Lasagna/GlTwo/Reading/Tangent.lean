/-
Regular heights of readings from tangents that are not horizontal.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic

/-!
# Heights crossed by tangents

A height of the coned surface of a reading is regular if at every point of it some vector that is
not horizontal is tangent to the surface: transversality then needs horizontal vectors alone.

## Main results

* `Reading.fderiv_equation_eq_zero`: velocities of curves in the surface are tangent.
* `Reading.isRegular_of_tangent`: the criterion.
-/

open scoped ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

namespace Reading

/-- The velocity of a curve that stays in the surface, if only to one side, is tangent. -/
theorem fderiv_equation_eq_zero {p : P} {z w : R3 × ℝ} (hd : (p, z) ∈ Ψ.dom) {U : Set E4}
    {g : E4 → ℝ × ℝ} (hg : IsSurfaceEquation D.surface (diagramRegion D) U g)
    (hU : Ψ.toFun (p, z) ∈ U) {γ : ℝ → R3 × ℝ} (hγ : HasDerivWithinAt γ w (Ici 0) 0)
    (h0 : γ 0 = z) (hS : ∀ᶠ σ in 𝓝[≥] (0 : ℝ), Ψ.toFun (p, γ σ) ∈ D.surface.carrier) :
    fderiv ℝ g (Ψ.toFun (p, z)) (fderiv ℝ Ψ.toFun (p, z) (0, w)) = 0 := by
  subst h0
  have h1 : HasFDerivAt g (fderiv ℝ g (Ψ.toFun (p, γ 0))) (Ψ.toFun (p, γ 0)) :=
    ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt Ψ.toFun (fderiv ℝ Ψ.toFun (p, γ 0)) (p, γ 0) :=
    ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hd)).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h1.comp (p, γ 0) h2).comp_hasDerivWithinAt (0 : ℝ)
    ((hasDerivWithinAt_const 0 _ p).prodMk hγ)
  refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h3 ?_
  have hc : ContinuousWithinAt (fun σ => (p, γ σ)) (Ici 0) 0 :=
    continuousWithinAt_const.prodMk hγ.continuousWithinAt
  have hz : ∀ σ, (p, γ σ) ∈ Ψ.dom → Ψ.toFun (p, γ σ) ∈ U →
      Ψ.toFun (p, γ σ) ∈ D.surface.carrier → g (Ψ.toFun (p, γ σ)) = 0 := fun σ h h' h'' =>
    (hg.mem_iff _ ⟨h', Ψ.mem_region' _ h⟩).1 h''
  refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
    (hz 0 hd hU (hS.self_of_nhdsWithin self_mem_Ici))
  filter_upwards [hS, hc.eventually (Ψ.isOpen_dom'.mem_nhds hd),
    (h2.continuousAt.comp_continuousWithinAt (f := fun σ => (p, γ σ)) hc).eventually
      (hg.isOpen.mem_nhds hU)] with σ hσ hσd hσU
  exact hz σ hσd hσU hσ

variable [DecidableEq ι]

/-- **A height is regular if at its points some tangent vector is not horizontal.** -/
theorem isRegular_of_tangent {J : Finset ι} {p : P} {t : ℝ}
    (hd : (p, t) ∈ (Ψ.toConed.toCapped.family J).dom)
    (h : ∀ z : R3 × ℝ, z.2 = t → (p, z) ∈ Ψ.dom → Ψ.toFun (p, z) ∈ D.surface.carrier →
      ∀ U g, IsSurfaceEquation D.surface (diagramRegion D) U g → Ψ.toFun (p, z) ∈ U →
        ∃ w : R3 × ℝ, w.2 ≠ 0 ∧
          fderiv ℝ g (Ψ.toFun (p, z)) (fderiv ℝ Ψ.toFun (p, z) (0, w)) = 0) :
    (Ψ.toConed.toCapped.family J).IsRegular (p, t) := by
  refine ⟨hd, ?_⟩
  rintro _ _ ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩ x ⟨⟨⟨hU, -⟩, -⟩, hS, -⟩ y
  obtain ⟨hdom, hmem⟩ := hU
  obtain ⟨w, hw, hw0⟩ := h (x, t) rfl hdom hS.2 U g hg hmem
  obtain ⟨v, hv⟩ := Ψ.transversal' _ hdom hS.2 U g hg hmem y.swap
  refine ⟨(v - (v.2 / w.2) • w).1, ?_⟩
  show fderiv ℝ (Ψ.pulled g) ((p, t), x) (0, (v - (v.2 / w.2) • w).1) = y
  rw [Ψ.fderiv_pulled hg hdom hmem]
  have e : spacePoint ((0 : P × ℝ), (v - (v.2 / w.2) • w).1) =
      (0, v) - (v.2 / w.2) • ((0 : P), w) := by
    rw [spacePoint_apply]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp [div_mul_cancel₀ _ hw]
  rw [e, map_sub, map_sub, map_smul, map_smul]
  simp only at hv
  rw [spacePoint_apply] at hv ⊢
  simp only at hw0 ⊢
  rw [hw0, smul_zero, sub_zero, hv, Prod.swap_swap]

end Reading

end Lasagna.GlTwo

end
