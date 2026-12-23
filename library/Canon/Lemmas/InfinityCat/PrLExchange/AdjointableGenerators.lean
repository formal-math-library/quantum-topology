/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableArrows
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Simplicial objects with right adjointable faces and degeneracies

In a simplicial diagram of edges all arrows are right adjointable if the faces and degeneracies are.

## Main results

* `InfinityCat.isRightAdjointableSquare_of_generators`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hq' : IsCoCartesianFibration (opFunctor.map q))
  {Y : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
include hq hq'

/-- Faces and degeneracies generate. -/
theorem isAdjointableArrow_of_generators
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)),
      IsAdjointableArrow q ((NDelta.edgeOf (SimplexCategory.δ i)).map Y))
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)),
      IsAdjointableArrow q ((NDelta.edgeOf (SimplexCategory.σ i)).map Y))
    {a b : SimplexCategory} (f : a ⟶ b) : IsAdjointableArrow q ((NDelta.edgeOf f).map Y) := by
  let W : MorphismProperty SimplexCategory := fun _ _ f =>
    IsAdjointableArrow q ((NDelta.edgeOf f).map Y)
  have : W.IsMultiplicative :=
    { id_mem := fun a => by
        have h : (NDelta.edgeOf.{u} (𝟙 a)).map Y = Edge.id _ := by
          refine Edge.ext ?_
          refine (congrArg (Y.app _) (congrArg Edge.edge (nerve.edgeMk_id _))).trans ?_
          exact σ_naturality_apply Y 0 _
        change IsAdjointableArrow q _
        rw [h]
        exact IsAdjointableArrow.of_isInvertibleEdge hq (isInvertibleEdge_id _)
      comp_mem := fun f g hf hg => by
        let s : Edge.CompStruct (NDelta.edgeOf.{u} g) (NDelta.edgeOf f) (NDelta.edgeOf (f ≫ g)) :=
          ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some
        exact IsAdjointableArrow.comp hq hq' hg hf (s.map Y) }
  have h := SimplexCategory.morphismProperty_eq_top W (fun i => hδ i) (fun i => hσ i)
  exact (congrArg (fun W : MorphismProperty SimplexCategory => W f) h).mpr trivial

/-- **All squares of a simplicial diagram of edges are right adjointable** if those of the faces and
degeneracies are. -/
theorem isRightAdjointableSquare_of_generators {D : NDelta.{u} 1 ⊗ Δ[1] ⟶ S}
    (hD : Y = curry ((β_ _ _).hom ≫ D))
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)),
      IsAdjointableArrow q ((NDelta.edgeOf (SimplexCategory.δ i)).map Y))
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)),
      IsAdjointableArrow q ((NDelta.edgeOf (SimplexCategory.σ i)).map Y))
    (a : (NDelta.{u} 1) _⦋1⦌) :
    IsRightAdjointableSquare q (SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ D) := by
  have hp : prismOf (Y.app _ a) = SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ D := by
    rw [prismOf, ← yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left, hD,
      MonoidalClosed.uncurry_curry, ← BraidedCategory.braiding_naturality_left_assoc,
      SymmetricCategory.symmetry_assoc]
  rw [← hp]
  obtain ⟨x, y, g, rfl⟩ : ∃ (x y : (DeltaN.{u} 1)ᵒᵖ) (g : x ⟶ y), a = (nerve.edgeMk g).edge :=
    ComposableArrows.mk₁_surjective (a : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1)
  have single (x : (DeltaN.{u} 1)ᵒᵖ) : ∃ m : SimplexCategory,
      x = op (DeltaN.of fun _ : Fin 1 => m) :=
    ⟨x.unop.shape 0, congrArg op (congrArg ULift.up (funext fun i =>
      congrArg x.unop.shape (Subsingleton.elim i 0)))⟩
  obtain ⟨m, rfl⟩ := single x
  obtain ⟨n, rfl⟩ := single y
  obtain ⟨f, rfl⟩ : ∃ f : n ⟶ m, g = Quiver.Hom.op
      (show DeltaN.of.{u} (fun _ : Fin 1 => n) ⟶ DeltaN.of fun _ => m from fun _ => f) :=
    ⟨g.unop 0, Quiver.Hom.unop_inj (funext fun i => by fin_cases i; rfl)⟩
  exact isAdjointableArrow_of_generators hq hq' hδ hσ f

end InfinityCat

end
