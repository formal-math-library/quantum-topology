import Canon.Lemmas.FurtherTheory.InfinityCat.StrictSpans
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Equivalent strict squares

A commutative square of a simplicial category is a square of the coherent nerve.  A transformation
of two such squares that the coherent nerve inverts at the corners gives an equivalence of the
squares, and at the ends of an edge an equivalence of the two edges.

## Main results

* `FurtherNotions.PerfectModules.areNaturallyEquivalent_of_corners`.
* `FurtherNotions.PerfectModules.areNaturallyEquivalent_edge`.
-/

universe v u

open CategoryTheory Opposite SimplicialCategory MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat Simplicial
open CoherentNerve (ofNerve squareVertices strictSquare)
open FoundationalLemmas.SigmaInfinity FurtherTheory.StrictSpans

attribute [local instance 2000] Preorder.smallCategory

namespace FurtherNotions.PerfectModules

/-- Naturally equivalent maps are joined by an invertible edge of their simplicial set of maps. -/
theorem exists_invertibleEdge {A B : SSet.{u}} [Quasicategory B] {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f g) :
    ∃ b : Edge (homVertexEquiv A B f) (homVertexEquiv A B g),
      ((ihom A).obj B).IsInvertibleEdge b.edge := by
  have e : ∀ p : A ⟶ B, homVertexEquiv A B p = diagramVertex p := fun p => by
    apply Functor.functorHom_ext
    intro _ _
    rfl
  rw [e, e]
  exact h.exists_invertible_edge

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {S S' : Fin 2 × Fin 2 ⥤ C}

/-- Squares joined by a transformation are naturally equivalent along every map into the square at
whose vertices the coherent nerve inverts the transformation. -/
theorem areNaturallyEquivalent_strictSquare {K : SSet.{max u v}} (j : K ⟶ Δ[1] ⊗ Δ[1]) (τ : S ⟶ S')
    (hτ : ∀ v : K _⦋0⦌, InvertsEdge (ofNerve C)
      (ComposableArrows.mk₁ (τ.app (squareVertices (j.app _ v) 0)))) :
    AreNaturallyEquivalent (j ≫ strictSquare S) (j ≫ strictSquare S') := by
  refine ⟨j ▷ Δ[1] ≫ cylinder τ, ?_, ?_, fun k => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_cylinder]
  · rw [ι₁_comp_assoc, ι₁_cylinder]
  · rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, component_cylinder]
    exact hτ k

/-- Squares joined by a transformation that the coherent nerve inverts at the four corners are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_corners (τ : S ⟶ S')
    (h₀₀ : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app (0, 0))))
    (h₁₀ : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app (1, 0))))
    (h₀₁ : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app (0, 1))))
    (h₁₁ : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app (1, 1)))) :
    AreNaturallyEquivalent (strictSquare S) (strictSquare S') := by
  have key : ∀ c : Fin 2 × Fin 2, InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app c)) := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> assumption
  simpa using areNaturallyEquivalent_strictSquare (𝟙 _) τ fun v => key _

/-- An edge of a strict square is the edge of the map between its corners. -/
theorem strictSquare_app_edge (S : Fin 2 × Fin 2 ⥤ C) (a b : Fin 2 × Fin 2) (h₁ : a.1 ≤ b.1)
    (h₂ : a.2 ≤ b.2) :
    (strictSquare S).app _ (unitSquareEdge a.1 a.2 b.1 b.2 h₁ h₂).edge =
      (ofNerve C).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (S.map (homOfLE (⟨h₁, h₂⟩ : a ≤ b)))) := by
  refine Eq.trans ?_ (yonedaEquiv_comp_strictSquare S
    (SSet.yonedaEquiv.symm (unitSquareEdge a.1 a.2 b.1 b.2 h₁ h₂).edge) ⟨h₁, h₂⟩ ?_ ?_)
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply]
    rfl
  · rw [Equiv.apply_symm_apply]
    rfl

/-- A transformation of squares that the coherent nerve inverts at the ends of an edge gives an
equivalence of the edges. -/
theorem areNaturallyEquivalent_edge (τ : S ⟶ S') (a b : Fin 2 × Fin 2) (h₁ : a.1 ≤ b.1)
    (h₂ : a.2 ≤ b.2) (ha : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app a)))
    (hb : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ (τ.app b))) :
    AreNaturallyEquivalent
      (SSet.yonedaEquiv.symm ((strictSquare S).app _ (unitSquareEdge a.1 a.2 b.1 b.2 h₁ h₂).edge))
      (SSet.yonedaEquiv.symm
        ((strictSquare S').app _ (unitSquareEdge a.1 a.2 b.1 b.2 h₁ h₂).edge)) := by
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  refine areNaturallyEquivalent_strictSquare _ τ fun v => ?_
  obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases t
  · exact ha
  · exact hb

end FurtherNotions.PerfectModules
