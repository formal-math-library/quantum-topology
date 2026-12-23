import Canon.Lemmas.RibbonGraph.Cylinder.SquareLink
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.RibbonGraph.StructureUnique
import Canon.FurtherNotions.RibbonSquare.Ribbon

/-!
# The ribbon structure of the ribbon diagrams over the square

The tensor product, the braiding, the duals and the twist of the category of coloured ribbon
diagrams over the square are the only ones that juxtaposition and the diagrams of crossings, of arcs
and of full turns give.

## Main statements

* `FurtherNotions.RibbonSquare.isJuxtaposition_iff`: the tensor product.
* `FurtherNotions.RibbonSquare.exists_diagram_of_isCylinderJuxtaposition`: it is given by the same
  diagrams as the tensor product over a cylinder.
* `FurtherNotions.RibbonSquare.isCrossingTwist_iff`: the whole structure.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe w v u

namespace FurtherNotions.RibbonSquare

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- **The tensor product is juxtaposition.** A monoidal structure on the category of ribbon diagrams
over the square puts two objects, and two diagrams, side by side in the two halves of the square and
slides the factors of an associator or a unitor straight to their places exactly when it is the
structure of the library. -/
theorem isJuxtaposition_iff (M : MonoidalCategory (RibbonCat k C)) :
    RibbonCat.IsCrossingTwist.IsJuxtaposition M ↔ M = monoidalCategory :=
  ⟨fun h => RibbonCat.isJuxtaposition_eq h (RibbonCat.isJuxtaposition_monoidalCategory k C),
    fun h => h ▸ RibbonCat.isJuxtaposition_monoidalCategory k C⟩

/-- **The square as a cylinder over an interval.** A monoidal structure on the ribbon diagrams over
`J × [0, 1]`, for the open unit interval `J`, that comes from retracting two copies of this surface
into one has the same tensor product as the square: on objects it is the same, and two diagrams have
one and the same diagram as their tensor product. -/
theorem exists_diagram_of_isCylinderJuxtaposition
    [N : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens unitIntervalOpens) C)]
    (h : SurfaceRibbonCat.IsCylinderJuxtaposition unitIntervalOpens N) :
    (∀ A B : RibbonCat k C, RibbonCat.toCylinder A ⊗ RibbonCat.toCylinder B =
      RibbonCat.toCylinder (A ⊗ B)) ∧
    ∀ {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B'),
      ∃ H : Diagram (A.tensor A') (B.tensor B'),
        Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k) ∧
          Arrow.mk (F.cylinderHom k ⊗ₘ G.cylinderHom k) = Arrow.mk (H.cylinderHom k) :=
  have H := RibbonCat.exists_diagram_of_isJuxtaposition
    (RibbonCat.isJuxtaposition_monoidalCategory k C) h
  ⟨H.1, H.2.2.1⟩

/-- **The ribbon structure is the one that is drawn.** A tensor product, a braiding, duals and a
twist on the category of ribbon diagrams over the square are juxtaposition, crossings with the first
factor in front, arcs and full turns exactly when they are the structures of the library, `twist`
among them. -/
theorem isCrossingTwist_iff (M : MonoidalCategory (RibbonCat k C))
    (Br : @BraidedCategory (RibbonCat k C) _ M) (Rg : @RightRigidCategory (RibbonCat k C) _ M)
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) :
    RibbonCat.IsCrossingTwist M Br Rg ϑ ↔
      M = monoidalCategory ∧ HEq Br (@braidedCategory k _ C _ _ _) ∧
        HEq Rg (@rightRigidCategory k _ C _ _ _) ∧ ϑ = twist k C := by
  have h0 : RibbonCat.IsCrossingTwist (k := k) (C := C) monoidalCategory braidedCategory
      rightRigidCategory (twist k C) := RibbonCat.isCrossingTwist k C
  refine ⟨fun h => RibbonCat.isCrossingTwist_eq h h0, ?_⟩
  rintro ⟨rfl, hBr, hRg, rfl⟩
  obtain rfl := eq_of_heq hBr
  obtain rfl := eq_of_heq hRg
  exact h0

end FurtherNotions.RibbonSquare
