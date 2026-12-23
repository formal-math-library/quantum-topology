import Canon.Lemmas.CategoryTheory.TriangleSigns
import Canon.Lemmas.InfinityCat.Stable.Sign.ActsByNeg

/-!
# The connecting map of a transposed cofibre diagram

Reading the outer rectangle of a cofibre diagram with its coordinates exchanged changes the sign of
the connecting map (Lurie, *Higher algebra*, Lemma 1.1.2.13).

## Main results

* `InfinityCat.exists_transposition_eq_neg`: the sign.
* `InfinityCat.exists_not_isCofiberTriangle_of_neg`: where the sign matters, the transposed outer
  rectangle gives no cofibre triangle.
-/

universe u

open CategoryTheory CategoryTheory.Pretriangulated SSet Simplicial MonoidalCategory Opposite
open InfinityFoundations

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]
  [Preadditive (hoFunctor.obj C)]

/-- When the outer rectangle of a cofibre diagram is read with its coordinates exchanged, its
canonical isomorphism gives the opposite of the connecting map. -/
theorem exists_transposition_eq_neg (hC : IsStableCategory C)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    {D : Δ[2] ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) :
    ∃ (ht : diagramVertex (squareTransposition ≫ SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ D) ∈
        (suspensionDiagrams C).obj (op ⦋0⦌)) (h h' : _),
      cofiberShapeHom D 1 1 2 1 ≫ eqToHom h ≫
        φ.inv.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩) ≫
          (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom h') = -(hD.triangle φ).mor₃ := by
  have ht := diagramVertex_transposition_mem hD.outer_mem
  obtain ⟨p, q, e⟩ := transposeActsByNeg hC φ _ hD.outer_mem ht
  rw [eqToHom_map] at e
  exact ⟨ht, (congrArg hoObj (value_app_diagramVertex (cofiberShapeSquare D 1)
      (unitSquareVertex 1 1)).symm).trans q, p.trans (congrArg hoObj
      (value_app_diagramVertex (cofiberShapeSquare D 1) (unitSquareVertex 0 0))),
    neg_eq_iff_eq_neg.1 (neg_comp_inv (i := φ.toIso.app hD.outer) (i' := φ.toIso.app _) e _ _ _
      (eqToHom_map _ _) (eqToHom_map _ _))⟩

/-- A cofibre triangle that is no longer one when its connecting map changes sign comes from a
cofibre diagram whose transposed outer rectangle gives no cofibre triangle. -/
theorem exists_not_isCofiberTriangle_of_neg (hC : IsStableCategory C)
    {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))} {X Y Z : hoFunctor.obj C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (h₁ : IsCofiberTriangle φ (Triangle.mk f g h))
    (h₂ : ¬ IsCofiberTriangle φ (Triangle.mk f g (-h))) :
    ∃ (D : Δ[2] ⊗ Δ[1] ⟶ C) (_ : IsCofiberDiagram D)
      (ht : diagramVertex (squareTransposition ≫ SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ D) ∈
        (suspensionDiagrams C).obj (op ⦋0⦌)) (h h' : _),
      ¬ IsCofiberTriangle φ (Triangle.mk (cofiberShapeHom D 0 0 1 0) (cofiberShapeHom D 1 0 1 1)
        (cofiberShapeHom D 1 1 2 1 ≫ eqToHom h ≫
          φ.inv.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩) ≫
            (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom h'))) := by
  obtain ⟨D, hD, ⟨i⟩⟩ := h₁
  obtain ⟨ht, a, b, e⟩ := exists_transposition_eq_neg hC φ hD
  refine ⟨D, hD, ht, a, b, fun hN ↦ ?_⟩
  obtain ⟨D', hD', ⟨k⟩⟩ := (congrArg (fun c ↦ IsCofiberTriangle φ
    (Triangle.mk (hD.triangle φ).mor₁ (hD.triangle φ).mor₂ c)) e).mp hN
  exact h₂ ⟨D', hD', ⟨negConnectingIso i ≪≫ k⟩⟩

end InfinityCat

end
