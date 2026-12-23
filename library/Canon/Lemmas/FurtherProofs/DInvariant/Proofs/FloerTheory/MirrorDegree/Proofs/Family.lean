import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingDefect.Defect
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Defect

/-!
# The mirror defect as a family

The sum of the degree of a generator and that of its mirror is a defect of absolute gradings, once
classes of triangles of two-handles keep it and the infinity complexes of rational homology
spheres have one tower.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.isDefect_mirrorDefect`: it is a defect.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.Reversal FurtherProofs.DInvariant.HeegaardFloer.Reversal
  FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorDegree

open FurtherProofs.DInvariant

/-- The sum of the degree of a generator and that of its mirror. -/
def mirrorDefect (deg : DegreeFamily) : DegreeFamily :=
  fun ⦃Y⦄ [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    ⦃o : Manifold.Orientation (𝓡 3) Y⦄ (D : AnalyticDiagram o) x =>
      deg (mirroredDiagram D) (mirroredGenerator D x) + deg D x

/-- The infinity complexes of all rational homology spheres have one tower at generic paths. -/
def HaveInfinityTowers : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y), Manifold3.IsRationalHomologySphere (𝓡 3) Y →
      0 < D.genus → D.HoldsForGenericPath (HasInfinityTower D t)

/-- Classes of triangles of two-handles over a biholomorphism of the surfaces keep the family `f`
on rational homology spheres. -/
def IsKeptByTwoHandles (f : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (t' : Manifold.VectorFieldClass (𝓡 3) Y')
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (h : D.genus + 1 - 1 = D'.genus + 1 - 1) (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
    (n : ℕ) (x : D.Generator) (y : D'.Generator) (θ : D.SymProduct)
    (p : Fin (D.genus + 1 - 1) → D.Surface)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ (SymmetricProductSpace.mk p)) (r : ℚ) (F : ℤ),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y → Manifold3.IsRationalHomologySphere (𝓡 3) Y' →
      x ∈ D.spinGenerators t → y ∈ D'.spinGenerators t' → 0 < D.genus →
      HasSameLowerHalf D D' e → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e →
      (∀ i u, c i u = e.symm (D'.upper (Fin.cast h i) u)) →
      SymmetricProductSpace.mk (fun i => e (p (Fin.cast h.symm i))) = y.1 →
      IsTwoHandleTriple D.lower D.upper c D.basepoint n →
      IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ →
      HasShiftedIndex D.basepoint ψ F → HasTriangleShift D.basepoint n ψ r →
      f D' y = f D x

variable {deg : DegreeFamily}

/-- **The mirror defect is a defect.** -/
theorem isDefect_mirrorDefect (hdeg : IsAbsoluteGrading deg) (hinf : HaveInfinityTowers)
    (hstep : IsKeptByTwoHandles (mirrorDefect deg)) :
    GradingDefect.IsDefect (mirrorDefect deg) where
  eq_of_mem {Y} _ _ _ _ _ {o} D t hY hg x hx y hy := by
    have := Manifold.metrizableSpace (𝓡 3) Y
    obtain ⟨δ, hδ⟩ := exists_hasDefect (t := t) hdeg hY D hg
    exact (hδ x hx).trans (hδ y hy).symm
  transport {Y} _ _ _ _ _ {Y'} _ _ _ _ _ {o o'} Φ t t' D D' hY hY' hΦ ht hg hg' h := by
    have := Manifold.metrizableSpace (𝓡 3) Y
    have := Manifold.metrizableSpace (𝓡 3) Y'
    exact HasDefect.zero_of_diffeomorph hdeg hY hY' Φ hΦ ht hg hg' (hinf D t hY hg)
      (hinf D' t' hY' hg') h
  sphere {o} D t hg := by
    have hS := isRationalHomologySphere_of_homeomorph_sphere
      (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    obtain ⟨δ, hδ⟩ := exists_hasDefect (t := t) hdeg hS D hg
    exact (hδ.eq_zero_of_diffeomorph_sphere hdeg
      (Diffeomorph.refl (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) hg
      (hinf D t hS hg)) ▸ hδ
  twoHandles := hstep

end FurtherProofs.DInvariant.FloerTheory.MirrorDegree

end
