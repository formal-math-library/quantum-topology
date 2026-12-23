import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdge
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransportNerve

/-!
# Colimit cones with a coCartesian edge between their apices

Let a map on `K ⋆ [1]` have a colimit cone at the first vertex and a coCartesian edge between the
vertices.  Then its cone at the second vertex is a colimit cone (Lurie, *Higher topos theory*,
Proposition 4.3.1.9).

## Main results

* `InfinityCat.NerveCone.IsColimitOver.of_isCoCartesianEdge`
-/

universe v u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable (K : Type u) [Category.{v} K]

/-- The arrow from the cone at the first vertex to that at the second one. -/
def vertexStep : inclZero K 1 ⟶ mapVertices K (succVertices 0) where
  app
    | .left a => 𝟙 (Join.left a)
    | .right j => (Join.inclRight K (Fin 2)).map (homOfLE (Fin.zero_le _))
  naturality a b f := by
    cases f with
    | left a b g => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | right a b g => rfl
    | edge c d => rfl

variable {K} {D : Type u} [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- **The second of two cones is a colimit cone** if the first one is and the edge between their
apices is coCartesian. -/
theorem IsColimitOver.of_isCoCartesianEdge [InnerFibration p] (P : nerve (Join K (Fin 2)) ⟶ X)
    (h : IsColimitOver p (nerveMap (inclZero K 1) ≫ P))
    (he : IsCoCartesianEdge p (SSet.yonedaEquiv (rightSimplex K 1 ≫ P))) :
    IsColimitOver p (nerveMap (mapVertices K (succVertices 0)) ≫ P) := by
  let H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X := leftHomotopy (vertexStep K) ≫ P
  have hcomp : ∀ j, component H (nerveEquiv.symm j) =
      P.app (op ⦋1⦌) (ComposableArrows.mk₁ ((vertexStep K).app j)) := fun j ↦ by
    rw [← component_leftHomotopy (vertexStep K) j]
    exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ P).symm).trans (SSet.yonedaEquiv_comp _ P)
  have h₀ : atEnd 0 H = nerveMap (inclZero K 1) ≫ P :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) (atEnd_zero_leftHomotopy _))
  have h₁ : atEnd 1 H = nerveMap (mapVertices K (succVertices 0)) ≫ P :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) (atEnd_one_leftHomotopy _))
  rw [← h₁]
  rw [← h₀] at h
  refine h.atEnd_one_of_nerve fun v ↦ ?_
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
  rw [hcomp]
  rcases j with a | j
  · refine Eq.mpr (congrArg (IsCoCartesianEdge p)
      ((congrArg (P.app _) (nerve.σ₀_mk₀_eq (Join.left a : Join K (Fin 2))).symm).trans
        (σ_naturality_apply P 0 _))) ?_
    exact isCoCartesianEdge_of_invStruct p ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.mp (congrArg (IsCoCartesianEdge p) ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (P.app _) ?_))) he
    exact (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₁ rfl rfl rfl)

end InfinityCat.NerveCone
