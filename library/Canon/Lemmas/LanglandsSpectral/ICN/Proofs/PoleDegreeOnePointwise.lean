import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LiftedVertexDeformations
import Canon.Lemmas.LanglandsSpectral.LS.LiftingFibreProduct
import Canon.Lemmas.LanglandsSpectral.LS.RelativeFibreEquivalence

/-!
# Deformations of connections with poles in degree one, at one point

The diagram of connections with poles is covered by the vertices other than the second copy of the
second chart and those under it.  So at a point at which restriction from the first part to the
common part lifts deformations, deformations of connections with poles in degree one are connected.

## Main results

* `LanglandsSpectral.PoleChart.subsingleton_pieceFibre_poleStack`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

/-- An arrow out of a vertex outside the lifted part ends under the second copy of the second
chart. -/
theorem isSecondPrimedVertex_of_arrow {v w : PoleVertex.{u}} (f : v ⟶ w) (h : ¬ IsLiftedVertex v) :
    IsSecondPrimedVertex w := by
  change PoleArrow v w at f
  cases f <;> simp [IsLiftedVertex, IsSecondPrimedVertex] at h ⊢

/-- An arrow out of a vertex outside the part under the second copy of the second chart ends in
the lifted part. -/
theorem isLiftedVertex_of_arrow {v w : PoleVertex.{u}} (f : v ⟶ w)
    (h : ¬ IsSecondPrimedVertex v) : IsLiftedVertex w := by
  change PoleArrow v w at f
  cases f <;> simp [IsLiftedVertex, IsSecondPrimedVertex] at h ⊢

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) {Z : DerivedGeometry.Prestack k}

/-- **Connected deformations in degree one at a point where the restriction lifts.** -/
theorem subsingleton_pieceFibre_poleStack (hZ : IsPostnikovLocal Z.obj)
    (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n) (T : Type u) [CommRing T] [Algebra k T]
    (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
    [IsScalarTower k T N]
    (x : Δ[0] ⟶ algebraFibre (P.poleStack Z).obj (CommDGAlgCat.ofAlgebra k T))
    (hr : Function.Surjective (SSet.mapπ₀ (relFibre.map
      (p := (objectSubcomplex.{u + 1} splitShape.A).ι ≫
        resolvedDiagram (splitSquareOver k T N ((0 : ℕ) : ℤ)))
      (v := objectVertex splitShape.star_mem_A)
      (resolvedDiagram_splitSquareOver_star T N ((0 : ℕ) : ℤ))
      (x ≫ overFibreMap (diagramRestrict (F := P.poleDiagram) Z IsLiftedVertex.ι rfl) _)
      (diagramRestrict (F := IsLiftedVertex.ι ⋙ P.poleDiagram) Z secondToLifted
        (rfl : _ = (IsLiftedVertex ⊓ IsSecondPrimedVertex : ObjectProperty PoleVertex.{u}).ι ⋙
          P.poleDiagram))))) :
    Subsingleton (SSet.π₀ (splitShape.pieceFibre
      (resolvedDiagram_splitSquareOver_star T N ((0 : ℕ) : ℤ)) splitShape.star_mem_E
      (P.poleStack Z).obj x)) := by
  have := animatedAlgebras.quasicategory k
  let L : ObjectProperty PoleVertex.{u} := IsLiftedVertex
  let S : ObjectProperty PoleVertex.{u} := IsSecondPrimedVertex
  let lift := diagramParts P.poleDiagram L S Z
  let w := x ≫ overFibreMap lift _
  obtain ⟨h₁, h₂, -⟩ := pathFibreProduct.lift_projections
    (diagramRestrict (F := P.poleDiagram) Z L.ι rfl)
    (diagramRestrict (F := P.poleDiagram) Z S.ι rfl) (diagramRestrict_parts P.poleDiagram L S Z)
  have hfst : w ≫ overFibreMap (pathFibreProduct.fst
      (diagramRestrict (F := L.ι ⋙ P.poleDiagram) Z (ObjectProperty.ιOfLE inf_le_left) rfl)
      (diagramRestrict (F := S.ι ⋙ P.poleDiagram) Z (ObjectProperty.ιOfLE inf_le_right) rfl)) _ =
      x ≫ overFibreMap (diagramRestrict (F := P.poleDiagram) Z L.ι rfl) _ := by
    rw [Category.assoc, ← pathFibreProduct.overFibreMap_comp_eq,
      show lift ≫ pathFibreProduct.fst _ _ = _ from Over.OverMorphism.ext h₁]
  have hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap lift s) := fun s =>
    (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (diagramStack _ Z).property
      (diagramStack _ Z).property (diagramStack _ Z).property _ _ _ s).2
      (isHomotopyPullback_fibre_diagramRestrict P.poleDiagram L S Z
        (fun _ _ => isSecondPrimedVertex_of_arrow) (fun _ _ => isLiftedVertex_of_arrow) s)
  have hL := P.injectiveOnShift_liftedStack hi hZ 0
  have hS := P.injectiveOnShift_secondPrimedStack hi 1
  have key := subsingleton_pieceFibre_end_pathFibreProduct T N
    (diagramRestrict (F := L.ι ⋙ P.poleDiagram) Z (ObjectProperty.ιOfLE inf_le_left)
      (rfl : _ = (L ⊓ S).ι ⋙ P.poleDiagram))
    (diagramRestrict (F := S.ι ⋙ P.poleDiagram) Z (ObjectProperty.ιOfLE inf_le_right)
      (rfl : _ = (L ⊓ S).ι ⋙ P.poleDiagram))
    (diagramStack _ Z).property (diagramStack _ Z).property (diagramStack _ Z).property 0
    (isPostnikovLocal_diagramStack _ hZ) (isPostnikovLocal_diagramStack _ hZ) w
    (hL.connected_pieceFibre_end T N (diagramStack _ Z).property _).1
    (hS.connected_pieceFibre_end T N (n := 0) (diagramStack _ Z).property _).1
    (by rw [hfst]; exact hr)
  exact (isWeakEquivalence_relFibre_mapTo
    (p := (objectSubcomplex.{u + 1} splitShape.E).ι ≫
      resolvedDiagram (splitSquareOver k T N ((0 : ℕ) : ℤ)))
    (v := objectVertex splitShape.star_mem_E)
    (resolvedDiagram_splitSquareOver_star T N ((0 : ℕ) : ℤ)) (P.poleStack Z).property
    (pathFibreProduct.leftFibrations_hom _ _ (diagramStack _ Z).property
      (diagramStack _ Z).property (diagramStack _ Z).property) lift hlift
    (rfl : x ≫ overFibreMap lift _ = w)).bijective_mapπ₀.1.subsingleton

end LanglandsSpectral.PoleChart

end
