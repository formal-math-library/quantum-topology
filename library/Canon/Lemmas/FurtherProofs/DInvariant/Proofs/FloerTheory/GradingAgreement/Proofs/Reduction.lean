import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.SphereEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingDefect.Proofs.Difference

/-!
# The reduction to one genus

A rational homology sphere and the three-sphere have diagrams of one large genus, a defect is zero
on that of the sphere, and its vanishing passes between the diagrams of one manifold.  So defects
vanish on every rational homology sphere as soon as vanishing spreads among the diagrams of each
genus, and then any two absolute gradings agree.

## Main definitions

* `FloerTheory.GradingAgreement.SpreadsInGenus f`: vanishing of `f` spreads in each genus.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.eq_zero_of_spreadsInGenus`: such a defect
  vanishes.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.agree_of_forall_spreadsInGenus`: absolute
  gradings agree. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FurtherProofs.DInvariant.FloerTheory.GradingDefect

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

/-- Of two diagrams of one genus at least two of rational homology spheres, `f` vanishes on the
second in every structure once it does on the first. -/
def SpreadsInGenus (f : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'},
    Manifold3.IsRationalHomologySphere (𝓡 3) Y → Manifold3.IsRationalHomologySphere (𝓡 3) Y' →
    ∀ (D : AnalyticDiagram o) (D' : AnalyticDiagram o'), 2 ≤ D.genus → D'.genus = D.genus →
      (∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0) →
      ∀ t, ∀ x ∈ D'.spinGenerators t, f D' x = 0

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **A defect vanishes on every rational homology sphere**, granted that vanishing spreads in
each genus. -/
theorem eq_zero_of_spreadsInGenus {f : DegreeFamily} (hf : IsDefect f) (h : SpreadsInGenus f)
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∀ x ∈ D.spinGenerators t, f D x = 0 := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  obtain ⟨g₁, h₁⟩ := exists_forall_genus_diagram o
  obtain ⟨g₀, h₀⟩ := exists_forall_genus_diagram (Manifold.sphereOrientation 3)
  obtain ⟨D₀, hgen₀⟩ := h₀ (g₀ + g₁ + 2) (by omega)
  obtain ⟨D₁, hgen₁⟩ := h₁ (g₀ + g₁ + 2) (by omega)
  have hD₁ := h hS hY D₀ D₁ (by omega) (by omega) fun t => hf.sphere D₀ t (by omega)
  exact hf.transport (Diffeomorph.refl (𝓡 3) Y ∞) t t D₁ D hY hY o.preserves_diffeomorph_refl
    (CorrectionTerm.isCarriedBy_refl t) (by omega) hg (hD₁ t)

/-- **Two absolute gradings agree** on rational homology spheres, granted that vanishing of every
defect spreads in each genus. -/
theorem agree_of_forall_spreadsInGenus (h : ∀ f, IsDefect f → SpreadsInGenus f)
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (deg deg' : DegreeFamily)
    (hdeg : IsAbsoluteGrading deg) (hdeg' : IsAbsoluteGrading deg') (D : AnalyticDiagram o)
    (hg : 0 < D.genus) : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x := fun x hx => by
  have hf := isDefect_sub MinusParity.systemInputs hdeg hdeg'
  exact (sub_eq_zero.1 (eq_zero_of_spreadsInGenus hf (h _ hf) o hY D hg t x hx)).symm

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
