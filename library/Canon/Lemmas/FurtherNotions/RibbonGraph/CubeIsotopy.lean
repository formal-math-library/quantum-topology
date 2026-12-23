/-
Isotopies of ribbon graphs inside an embedded cube, after Cooke, Excision of skein categories and
factorisation homology, Definitions 1.4 and 1.9.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.RibbonGraph.Skein

/-!
# Isotopies inside a cube do not change a morphism of the skein category

Let two ribbon diagrams over a surface agree away from an embedded cube, and let their parts in
the cube be ribbon diagrams of the cube of which the one deforms into the other, with fixed ends,
through ribbon diagrams. In such a deformation the ribbons may slide along the bases of the
coupons and the coupons may change their parametrisation. The two diagrams then give one morphism
of the skein category.

## Main results

* `FurtherNotions.RibbonCube.isCubeRelation_of_isDeformableTo`: the difference of the two diagrams
  vanishes in the cube.
* `FurtherNotions.RibbonCube.homMk_eq_of_isDeformableTo`: they give one morphism.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace FurtherNotions.RibbonCube

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {U : Opens M}
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {ε : ℝ × ℝ × ℝ → M × ℝ}
  {A B : FreeMonoidalCategory (C × Bool)}
  {E E' : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B)}
  {S S' : SurfaceDiagram U X Y}

/-- Two diagrams over a surface that agree away from an embedded cube, and whose parts in the cube
deform into each other with fixed ends, differ by a combination that vanishes in the cube. -/
theorem isCubeRelation_of_isDeformableTo (hθ : TensorCat.IsRibbon θ) (hε : IsSurfaceCube U ε)
    (hdef : E.IsDeformableTo E') (hS : S.figure.inside (ε '' Icc 0 1) = E.figure.push ε)
    (hS' : S'.figure.inside (ε '' Icc 0 1) = E'.figure.push ε)
    (hout : S.figure.outside (ε '' Icc 0 1) = S'.figure.outside (ε '' Icc 0 1)) :
    SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![S, S'] := by
  obtain ⟨D, F, hF, hE'⟩ := E'.exists_isDeformableTo_drawn
  refine ⟨hθ, ε, A, B, fun _ => D, hε, fun i => ?_, fun i j => ?_, ?_⟩
  · fin_cases i
    · exact ⟨E, F, hdef.trans hE', hF, hS⟩
    · exact ⟨E', F, hE', hF, hS'⟩
  · fin_cases i <;> fin_cases j
    exacts [rfl, hout, hout.symm, rfl]
  · rw [Fin.sum_univ_two]
    change (1 : k) • RibbonDiagramB.eval θ D + (-1 : k) • RibbonDiagramB.eval θ D = 0
    rw [one_smul, neg_smul, one_smul, add_neg_cancel]

/-- Two diagrams whose difference vanishes in a cube give the same morphism of the skein
category. -/
theorem homMk_eq_of_isCubeRelation (h : SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![S, S']) :
    SkeinCat.homMk k θ S = SkeinCat.homMk k θ S' := by
  have h := SkeinCat.sum_smul_homMk_eq_zero k θ ![1, -1] _ h
  rw [Fin.sum_univ_two] at h
  have h' : (1 : k) • SkeinCat.homMk k θ S + (-1 : k) • SkeinCat.homMk k θ S' = 0 := h
  rwa [one_smul, neg_smul, one_smul, add_neg_eq_zero] at h'

/-- **Isotopies inside a cube do not change a morphism of the skein category**: two diagrams over
a surface that agree away from an embedded cube, and whose parts in the cube deform into each
other with fixed ends through ribbon diagrams, give the same morphism. -/
theorem homMk_eq_of_isDeformableTo (hθ : TensorCat.IsRibbon θ) (hε : IsSurfaceCube U ε)
    (hdef : E.IsDeformableTo E') (hS : S.figure.inside (ε '' Icc 0 1) = E.figure.push ε)
    (hS' : S'.figure.inside (ε '' Icc 0 1) = E'.figure.push ε)
    (hout : S.figure.outside (ε '' Icc 0 1) = S'.figure.outside (ε '' Icc 0 1)) :
    SkeinCat.homMk k θ S = SkeinCat.homMk k θ S' :=
  homMk_eq_of_isCubeRelation k (isCubeRelation_of_isDeformableTo k hθ hε hdef hS hS' hout)

end FurtherNotions.RibbonCube

end
