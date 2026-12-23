import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point

/-!
# A map of prestacks that is no left fibration

The constant prestack with two points that are joined by a path over every algebra.  The inclusion
of one of the two points is no left fibration of points, because the path leaves its image.

## Main results

* `FurtherTheory.joinedPoints.not_leftFibrations_sect`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
open DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory

variable (k : Type u) [CommRing k]

/-- The constant prestack with two points joined by a path. -/
noncomputable def joinedPoints : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) (nerve (Codiscrete (ULift.{u + 1} Bool)))), by
    have := HigherCat.kanComplex_nerve_codiscrete (ULift.{u + 1} Bool)
    exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
        SSet.stdSimplex.isTerminalObj₀).flip
      (InfinityFoundations.leftFibrations_toPoint _)⟩

namespace joinedPoints

/-- One of the two points. -/
noncomputable def sect (b : Bool) : point k ⟶ joinedPoints k :=
  ObjectProperty.homMk (Over.homMk
    (lift (𝟙 (animatedAlgebras k)) (SSet.const (nerveEquiv.symm (Codiscrete.mk (ULift.up b)))))
    (lift_fst _ _))

/-- The inclusion of one of the two points is no left fibration. -/
theorem not_leftFibrations_sect (b : Bool) : ¬ SSet.leftFibrations (Hom.points (sect k b)) := by
  intro h
  let a : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
  let v (c : Bool) : Codiscrete (ULift.{u + 1} Bool) := Codiscrete.mk (ULift.up c)
  let t : (joinedPoints k).points _⦋1⦌ :=
    ((animatedAlgebras k).σ 0 a, ComposableArrows.mk₁ (X₀ := v b) (X₁ := v !b) ⟨⟩)
  have ht : (joinedPoints k).points.δ 1 t = (Hom.points (sect k b)).app _ a :=
    Prod.ext (δ_comp_σ_succ_apply 0 a) (ComposableArrows.ext₀ rfl)
  obtain ⟨y, e, hy, -⟩ := h.exists_edge_lift a (Edge.mk t ht rfl)
  have hb : v b = v !b := congrArg (fun z => nerveEquiv z.2) hy
  simp [v] at hb

end joinedPoints

end FurtherTheory
