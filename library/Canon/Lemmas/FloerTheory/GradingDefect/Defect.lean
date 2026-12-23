/-
Defects of absolute gradings.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Manifold3.RationalHomologySphere

/-!
# Defects of absolute gradings

The difference of two absolute gradings and the sum of the degrees of a diagram and of its mirror
are functions of the generators that are constant on a `Spin^c` structure of a rational homology
sphere, vanish together on diffeomorphic manifolds, vanish on the three-sphere, and are kept by
classes of triangles of two-handles.  An argument from these four properties applies to both, so
one argument proves that gradings are unique and that mirror diagrams have the opposite degrees.

## Main definitions

* `FloerTheory.GradingDefect.IsDefect f`: the four properties of a family `f`.

## Main results

* `FloerTheory.GradingDefect.IsDefect.eq_zero_of_eq_zero`: one zero gives a zero class.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GradingDefect

/-- A family of rational numbers on generators is a *defect* when on rational homology spheres,
in positive genus, it is constant on each structure, its vanishing on a structure passes to the
carried structure of any diagram of a diffeomorphic manifold, it vanishes on the three-sphere and
its vanishing passes along classes of triangles of two-handles over a biholomorphism of the
surfaces. -/
structure IsDefect (f : DegreeFamily) : Prop where
  /-- It is constant on a structure. -/
  eq_of_mem : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y → 0 < D.genus →
      ∀ x ∈ D.spinGenerators t, ∀ y ∈ D.spinGenerators t, f D x = f D y
  /-- Its vanishing passes along diffeomorphisms. -/
  transport : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (t' : Manifold.VectorFieldClass (𝓡 3) Y') (D : AnalyticDiagram o) (D' : AnalyticDiagram o'),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y → Manifold3.IsRationalHomologySphere (𝓡 3) Y' →
      o.Preserves o' Φ → IsCarriedBy Φ t t' → 0 < D.genus → 0 < D'.genus →
      (∀ x ∈ D.spinGenerators t, f D x = 0) → ∀ y ∈ D'.spinGenerators t', f D' y = 0
  /-- It vanishes on the three-sphere. -/
  sphere : ∀ {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (D : AnalyticDiagram o) (t), 0 < D.genus → ∀ x ∈ D.spinGenerators t, f D x = 0
  /-- Its vanishing passes along classes of triangles of two-handles. -/
  twoHandles : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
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
      f D x = 0 → f D' y = 0

variable {f : DegreeFamily} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- A defect that vanishes at one generator of a structure vanishes at all of them. -/
theorem IsDefect.eq_zero_of_eq_zero (hf : IsDefect f)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {x : D.Generator} (hx : x ∈ D.spinGenerators t) (h : f D x = 0) :
    ∀ y ∈ D.spinGenerators t, f D y = 0 :=
  fun y hy => (hf.eq_of_mem D t hY hg y hy x hx).trans h

end FloerTheory.GradingDefect

end
