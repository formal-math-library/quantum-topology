import Canon.DerivedGeometry.ComponentsInvariant
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Classes of maps from two points

The boundary of an interval has two points, so a homotopy class of maps from it to a Kan complex is
a pair of components.

## Main results

* `FurtherTheory.HomotopyAlgebra.bijective_evaluateClass_ends`: the statement.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet DerivedGeometry

noncomputable section

namespace FurtherTheory.HomotopyAlgebra

/-- The two points of the boundary of an interval. -/
def endPoint (i : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.const 1 i (op ⦋0⦌), fun h => by
    obtain ⟨l, hl⟩ := h (1 - i)
    exact absurd (show i = 1 - i from hl) (by omega)⟩

/-- The map from the boundary of an interval with two given values. -/
def twoPoints {X : SSet.{u}} (x y : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X :=
  lift (𝟙 _) (𝟙 _) ≫ HomSpaceKan.ends (SSet.const x) (SSet.const y)

theorem twoPoints_zero {X : SSet.{u}} (x y : X _⦋0⦌) :
    (twoPoints x y).app _ (endPoint 0) = x :=
  SSet.const_app_vertex (Z := ∂Δ[1]) x (endPoint 0)

theorem twoPoints_one {X : SSet.{u}} (x y : X _⦋0⦌) :
    (twoPoints x y).app _ (endPoint 1) = y :=
  SSet.const_app_vertex (Z := ∂Δ[1]) y (endPoint 1)

/-- Maps from the boundary of an interval are determined by their two values. -/
theorem boundary_one_hom_ext {X : SSet.{u}} {f g : (∂Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ i, f.app _ (endPoint i) = g.app _ (endPoint i)) : f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  obtain ⟨i, hi⟩ := HomSpaceKan.exists_boundary_eq s
  have hs : s = (∂Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (endPoint i) :=
    Subtype.ext (SSet.stdSimplex.ext _ _ hi)
  rw [hs, NatTrans.naturality_apply, h, NatTrans.naturality_apply]

/-- Classes of maps from the boundary of an interval to a Kan complex are the pairs of
components. -/
theorem bijective_evaluateClass_ends (X : SSet.{u}) [KanComplex X] :
    Function.Bijective fun c : π₀ (sHom (∂Δ[1] : SSet.{u}) X) =>
      (evaluateClass (endPoint 0) c, evaluateClass (endPoint 1) c) := by
  refine ⟨fun c c' h => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨f, rfl⟩ := classOf_surjective _ c
    obtain ⟨g, rfl⟩ := classOf_surjective _ c'
    simp only [evaluateClass_classOf, Prod.mk.injEq] at h
    obtain ⟨e₀⟩ := nonempty_edge_of_π₀_eq h.1
    obtain ⟨e₁⟩ := nonempty_edge_of_π₀_eq h.2
    have key : ∀ f : (∂Δ[1] : SSet.{u}) ⟶ X,
        twoPoints (f.app _ (endPoint 0)) (f.app _ (endPoint 1)) = f := fun f =>
      boundary_one_hom_ext (Fin.forall_fin_two.2 ⟨twoPoints_zero _ _, twoPoints_one _ _⟩)
    rw [← key f, ← key g]
    exact classOf_comp_eq_of_homotopy _ _ (endsHomotopy (constHomotopy e₀) (constHomotopy e₁))
  · obtain ⟨x, rfl⟩ := π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := π₀.mk_surjective b
    refine ⟨classOf _ (twoPoints x y), ?_⟩
    simp only [evaluateClass_classOf, twoPoints_zero, twoPoints_one]

end FurtherTheory.HomotopyAlgebra

end
