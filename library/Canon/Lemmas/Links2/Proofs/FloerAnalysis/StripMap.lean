import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep
import Canon.Lemmas.Links2.Proofs.DelBar.DiscEquation

/-!
# The equation of a strip in a chart

The proof of transversality writes the equation of a holomorphic strip near a reference map as a map
of a parameter `c` of the almost complex structures and of a section of class `W^{1,p}` with real
values on the two edges.  In a family of charts along the reference map a section stands for a map
`u` of the strip.  Where the section is continuously differentiable, the equation at it is the
official vector field `∂̄_J u`, read in the charts, for the path `J` at the parameter `c`.

## Main result

* `Published2.Links.StripMap.fibreDeriv_stripMap`.
-/

open scoped ENNReal Manifold
open Filter HeegaardFloer MeasureTheory Set

namespace Published2.Links.StripMap

open FloerAnalysis FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Almost all points of the strip lie in its interior. -/
theorem ae_mem_interior : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict strip, q ∈ interior strip := by
  rw [← restrict_interior_strip]
  exact ae_restrict_mem isOpen_interior.measurableSet

/-- **The equation of a strip.**  The derivative of the charts sends the value of the map of the
proofs at a section `ξ`, continuously differentiable inside the strip, to the official vector field
`∂̄_J u` along the map `u(q) = Φ (q, ξ(q))`. -/
theorem fibreDeriv_stripMap (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : IsStripCoeff U ρ R' (chartLead Φ J) (chartZero Φ J)) {c : P} {ξ : StripSections d p}
    (hc : (c, ξ) ∈ stripDomain U ρ) (hξ : ContDiffOn ℝ 1 (CR.rep ξ) (interior strip)) :
    ∀ᵐ q ∂volume.restrict strip, GLUB.fibreDeriv Φ (q, CR.rep ξ q)
      (stripMap (chartLead Φ J) (chartZero Φ J) (c, ξ) q) =
        DelBar.delbar 𝓘(ℝ, Fin d → ℂ) (fun s _ => J c s) strip (fun q => Φ (q, CR.rep ξ q)) q := by
  have ⟨_, r, hr, hle⟩ := hc
  filter_upwards [stripMap_ae hp hp' hJ hc, jet_ae_eq_of_interior ξ hξ (eqOn_refl _ _),
    ae_mem_interior] with q h1 h2 hq
  have hn := mem_interior_iff_mem_nhds.1 hq
  have hqV : (q, CR.rep ξ q) ∈ V :=
    Transverse.mk_mem_source h (interior_subset hq) ((hle q).trans_lt hr)
  have hd := (hξ.contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt one_ne_zero
  rw [DiscEquation.delbar_eq (Transverse.mdifferentiableAt_chart h hqV) (h.isInvertible _ hqV)
    hd.differentiableWithinAt (interior_subset hq), h1, h2, FarFloer.Signs.discEquation,
    fderivWithin_of_mem_nhds hn]
  rfl

end Published2.Links.StripMap
