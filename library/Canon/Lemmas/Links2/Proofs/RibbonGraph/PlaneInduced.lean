import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyMotion

/-!
# The functor of an embedded plane is the induced functor

The proofs use the functor from the skein category of the plane to the skein category of the range
of an embedded plane (`RibbonGraphB.SkeinCat.planeInduced`). It is the official functor induced by
an embedding of surfaces (`RibbonGraphB.SkeinCat.induced`), for the inputs where the first surface
is the whole plane and the second one is the range of the embedding. So it is the one functor with
the values that the embedding prescribes.

## Main results

* `Published2.Links.RibbonGraph.planeInduced_eq_induced`: the functors are equal.
* `Published2.Links.RibbonGraph.isInduced_iff_eq_planeInduced`: it is the only functor with the
  prescribed values.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.SkeinCat TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Published2.Links.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N]

/-- The functor of an embedded plane is the functor induced by the embedding of the plane onto its
range. -/
theorem planeInduced_eq_induced (φ : PlaneEmbedding N) :
    planeInduced k θ (C := C) φ = induced k θ φ.toFun (U := ⊤) (V := φ.range)
      (fun p _ => φ.mem_range p) φ.injective.injOn fun p _ => φ.det_pos p :=
  rfl

/-- The functor of an embedded plane is the only functor from the skein category of the plane to
that of the range with the values that the embedding prescribes. -/
theorem isInduced_iff_eq_planeInduced [T2Space N] (φ : PlaneEmbedding N)
    (F : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ SkeinCat k θ φ.range) :
    IsInduced k θ φ.toFun (fun p _ => φ.mem_range p) φ.injective.injOn (fun p _ => φ.det_pos p) F ↔
      F = planeInduced k θ φ := by
  have h := isInduced_induced k θ φ.toFun φ.contMDiff φ.injective φ.det_pos (U := ⊤) (V := φ.range)
    (C := C) fun p _ => φ.mem_range p
  refine ⟨fun hF => ?_, fun hF => hF ▸ h⟩
  exact (existsUnique_isInduced k θ φ.toFun φ.contMDiff φ.injective φ.det_pos
    fun p _ => φ.mem_range p).unique hF h

end Published2.Links.RibbonGraph
