/-
Embedded ribbon graphs over the square are isotopic to diagrams with vertical ends.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Square
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Upright
import Canon.RibbonGraph.Isotopy

/-!
# Embedded ribbon graphs over the square

The ribbon diagrams `RibbonGraphB.Diagram` over the square are vertical near the unattached bases of
the ribbons.  Up to isotopy this is no restriction.

## Main statement

* `FurtherNotions.SurfaceEmbedding.IsEmbedding.exists_isotopic_square`.
-/

open FurtherNotions FurtherNotions.SurfaceDeformation
open CategoryTheory MonoidalCategory RibbonGraphB

universe v u

namespace FurtherNotions.SurfaceEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {Γ : RibbonGraphB} {x : Γ.Colouring C}
  {γ : Fin Γ.ribbons → ℝ → (ℝ × ℝ) × ℝ} {ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ → (ℝ × ℝ) × ℝ}

/-- **Over the square embedded ribbon graphs can be made vertical near the unattached bases.** Every
coloured ribbon graph embedded over the open square is isotopic to a ribbon diagram
`RibbonGraphB.Diagram`, which is vertical there, and all ribbon diagrams to which it is isotopic are
isomorphic. -/
theorem IsEmbedding.exists_isotopic_square
    (h : IsEmbedding openSquareOpens A.toSurface B.toSurface x γ ν κ) :
    ∃ D : Diagram A B,
      Isotopic openSquareOpens A.toSurface B.toSurface ⟨Γ, x, γ, ν, κ⟩ D.toSurface.data ∧
        ∀ D' : Diagram A B, Isotopic openSquareOpens A.toSurface B.toSurface ⟨Γ, x, γ, ν, κ⟩
          D'.toSurface.data → D.Isomorphic D' := by
  obtain ⟨S, hS, -⟩ := h.exists_isotopic
  obtain ⟨D, rfl⟩ := Diagram.surfaceEquiv.surjective S
  refine ⟨D, hS, fun D' hD' => ?_⟩
  have key {S S' : SurfaceDiagram openSquareOpens A.toSurface B.toSurface}
      (h : Relation.EqvGen RibbonGraphB.SurfaceDiagram.IsDeformationStep S S') :
      (Diagram.surfaceEquiv.symm S).Isomorphic (Diagram.surfaceEquiv.symm S') := by
    induction h with
    | rel S S' h =>
      obtain ⟨D, rfl⟩ := Diagram.surfaceEquiv.surjective S
      obtain ⟨D', rfl⟩ := Diagram.surfaceEquiv.surjective S'
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact .rel _ _ (Or.inr ⟨D, D', rfl, isDeformationStep_toSurface_iff.1 h, rfl⟩)
    | refl S => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have h1 := key (eqvGen_of_isotopic (hS.symm.trans hD'))
  rwa [Equiv.symm_apply_apply] at h1

end FurtherNotions.SurfaceEmbedding
