/-
A ribbon graph with a closed diagram drawn beside it in a cube of the manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.RoundGraph

/-!
# A graph beside a diagram in a cube

A closed diagram in an oriented coordinate cube that does not meet a ribbon graph is a graph of
the open cube, which can be united with the first one. Deformable diagrams give unions that are
isotopic inside every set that contains the graph and the cube.

## Main results

* `LatticeConjectures.Skein.exists_graph_beside`: a graph with a closed diagram added in a cube.
* `LatticeConjectures.Skein.isLooseIsotopic_beside`: deformable diagrams in the cube give isotopic
  graphs.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {β : ℝ × ℝ × ℝ → M}

/-- The open unit cube is the domain of a chart in every coordinate cube. -/
theorem isSpaceChart_openCube (hβ : IsOrientedCube o β) : IsSpaceChart o β openCube :=
  ⟨isOpen_openCube, hβ.1.contMDiffOn,
    hβ.2.2.mono (openCube_subset_interior_cube.trans interior_subset), fun p _ => hβ.2.1 p⟩

/-- A closed diagram drawn in a cube is a graph of the cube. -/
theorem exists_graph_openCube (hβ : IsOrientedCube o β)
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ L : InManifold C o, L.figure = Figure.image I β D.figure ∧
      L.support ⊆ β '' Icc 0 1 := by
  have hD := RibbonGraphB.support_subset_openCube_of_pts_eq_empty D Boundary.empty_pts
    Boundary.empty_pts
  obtain ⟨L, hL⟩ := exists_looseGraph (isSpaceChart_openCube hβ) D.isLoose_shape
    (by rwa [shapePoints_shape])
  refine ⟨L, by rw [hL, shapeFigure_shape], ?_⟩
  rw [support_of_figure_eq hL, shapePoints_shape]
  exact image_mono (hD.trans (openCube_subset_interior_cube.trans interior_subset))

variable [T2Space M]

/-- **A closed diagram can be added to a graph in a cube off it.** -/
theorem exists_graph_beside (hβ : IsOrientedCube o β) (T : InManifold C o)
    (hdisj : Disjoint T.support (β '' Icc 0 1))
    (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ T' : InManifold C o, T'.figure = T.figure ⊔ Figure.image I β D.figure := by
  obtain ⟨L, hL, hLs⟩ := exists_graph_openCube hβ D
  exact ⟨unionGraph T L, by rw [figure_unionGraph (hdisj.mono_right hLs), hL]⟩

/-- **Deformable diagrams in a cube give graphs that are isotopic** inside every set that
contains the cube and the graph beside it. -/
theorem isLooseIsotopic_beside (hβ : IsOrientedCube o β) {U : Set M} (hU : β '' Icc 0 1 ⊆ U)
    {T : InManifold C o} (hT : T.support ⊆ U) (hdisj : Disjoint T.support (β '' Icc 0 1))
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : D.IsDeformableTo D')
    {T₁ T₂ : InManifold C o} (h₁ : T₁.figure = T.figure ⊔ Figure.image I β D.figure)
    (h₂ : T₂.figure = T.figure ⊔ Figure.image I β D'.figure) : IsLooseIsotopic U T₁ T₂ := by
  induction h generalizing T₁ T₂ with
  | rel a b hab =>
    rcases hab with hab | hab
    · rw [InManifold.ext_figure (h₁.trans (hab ▸ h₂.symm))]
      exact .refl _
    · obtain ⟨La, hLa, hLas⟩ := exists_graph_openCube hβ a
      obtain ⟨Lb, hLb, hLbs⟩ := exists_graph_openCube hβ b
      obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := hab
      have hwithin : a.IsDeformationWithin openCube b :=
        ⟨γ, ν, κ, hγ, hν, hκ, fun t ht =>
          let ⟨S, hSt⟩ := hS t ht
          ⟨S, RibbonGraphB.support_subset_openCube_of_pts_eq_empty S Boundary.empty_pts
            Boundary.empty_pts, hSt⟩, h0, h1⟩
      have hmove : IsLooseMove (β '' Icc 0 1) La Lb :=
        isLooseMove_of_isDeformationWithin (isSpaceChart_openCube hβ) hwithin Subset.rfl
          (image_mono (openCube_subset_interior_cube.trans interior_subset)) hLa hLb
      have e₁ : T₁ = unionGraph La T := InManifold.ext_figure (by
        rw [h₁, figure_unionGraph (hdisj.symm.mono_left hLas), hLa, sup_comm])
      have e₂ : T₂ = unionGraph Lb T := InManifold.ext_figure (by
        rw [h₂, figure_unionGraph (hdisj.symm.mono_left hLbs), hLb, sup_comm])
      rw [e₁, e₂]
      exact .rel _ _ ((hmove.unionGraph hdisj.symm).mono (union_subset hU hT))
  | refl a =>
    rw [InManifold.ext_figure (h₁.trans h₂.symm)]
    exact .refl _
  | symm a b _ ih => exact .symm _ _ (ih h₂ h₁)
  | trans a b c _ _ ih ih' =>
    obtain ⟨T₃, h₃⟩ := exists_graph_beside hβ T hdisj b
    exact .trans _ _ _ (ih h₁ h₃) (ih' h₃ h₂)

end LatticeConjectures.Skein
