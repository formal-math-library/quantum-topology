import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CompleteSquare
import Canon.Lemmas.Checks.Proofs.HigherCat.InvertibleArrows

/-!
# Tetrahedra on invertible arrows

In a Segal space a triangle one of whose short sides is an identity is degenerate, up to paths.  So
every invertible arrow is the first edge of a tetrahedron two of whose faces are degenerate.

## Main results

* `HigherCat.exists_tetrahedron_degenerate`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {Y : SimplicialObject SSet.{u}}

/-- A triangle of a Segal space whose first side is an identity, up to paths, is degenerate. -/
theorem isHomotopyPullback_σ_zero (hY : IsSegalSpace Y) :
    IsHomotopyPullback (Y.σ (0 : Fin 2)) (Y.δ (1 : Fin 2)) (Y.δ (2 : Fin 3)) (Y.σ (0 : Fin 1)) := by
  have := hY.1 0
  have := hY.1 1
  have h₀ : Y.σ (0 : Fin 2) ≫ Y.δ (0 : Fin 3) = 𝟙 _ := Y.δ_comp_σ_self (i := (0 : Fin 2))
  have h₁ : Y.σ (0 : Fin 1) ≫ Y.δ (0 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_self (i := (0 : Fin 1))
  refine (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1
    (SegalComposition.isHomotopyPullback_face hY)) (c := Y.σ (0 : Fin 2)) (h := Y.σ (0 : Fin 1))
      (Y.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide))).2 ?_
  rw [h₀, h₁]
  exact isHomotopyPullback_id_left _

/-- A triangle of a Segal space whose second side is an identity, up to paths, is degenerate. -/
theorem isHomotopyPullback_σ_one (hY : IsSegalSpace Y) :
    IsHomotopyPullback (Y.σ (1 : Fin 2)) (Y.δ (0 : Fin 2)) (Y.δ (0 : Fin 3)) (Y.σ (0 : Fin 1)) := by
  have := hY.1 0
  have := hY.1 1
  have h₀ : Y.σ (1 : Fin 2) ≫ Y.δ (2 : Fin 3) = 𝟙 _ := Y.δ_comp_σ_succ (i := (1 : Fin 2))
  have h₁ : Y.σ (0 : Fin 1) ≫ Y.δ (1 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_succ (i := (0 : Fin 1))
  refine (isHomotopyPullback_paste_iff (SegalComposition.isHomotopyPullback_face hY)
    (c := Y.σ (1 : Fin 2)) (h := Y.σ (0 : Fin 1))
      (Y.δ_comp_σ_of_le (n := 0) (i := 0) (j := 0) le_rfl)).2 ?_
  rw [h₀, h₁]
  exact isHomotopyPullback_id_left _

/-- An invertible arrow `e` of a Segal space is, up to paths, the first edge of a tetrahedron whose
face on the vertices `0, 1, 3` is the degenerate triangle on `e`, and whose face on the vertices
`0, 2, 3` is degenerate as well. -/
theorem exists_tetrahedron_degenerate (hY : IsSegalSpace Y) {e : (Y _⦋1⦌) _⦋0⦌}
    (he : IsInvertible Y e) : ∃ (t : (Y _⦋3⦌) _⦋0⦌) (e' : (Y _⦋1⦌) _⦋0⦌),
      SSet.π₀.mk ((Y.σ (0 : Fin 2)).app (op ⦋0⦌) e') =
          SSet.π₀.mk ((Y.δ (1 : Fin 4)).app (op ⦋0⦌) t) ∧
        SSet.π₀.mk ((Y.σ (1 : Fin 2)).app (op ⦋0⦌) e) =
          SSet.π₀.mk ((Y.δ (2 : Fin 4)).app (op ⦋0⦌) t) := by
  have := hY.1 0
  have := hY.1 1
  have := hY.1 2
  obtain ⟨t, h₀₁, h₀₂, h₁₃⟩ := exists_tetrahedron_of_isInvertible Y hY e he
  have face (i : Fin 4) (j : Fin 3) (f : ⦋1⦌ ⟶ ⦋3⦌)
      (h : SimplexCategory.δ j ≫ SimplexCategory.δ i = f) :
      (Y.δ j).app (op ⦋0⦌) ((Y.δ i).app (op ⦋0⦌) t) = (Y.map f.op).app (op ⦋0⦌) t := by
    subst h
    exact congrArg (fun k : Y _⦋3⦌ ⟶ Y _⦋1⦌ => k.app (op ⦋0⦌) t) (Y.map_comp _ _).symm
  obtain ⟨e', he', -⟩ := Bridge.exists_π₀_of_isHomotopyPullback (isHomotopyPullback_σ_zero hY)
    ((congrArg SSet.π₀.mk (face 1 2 _ (by ext i; fin_cases i <;> rfl))).trans h₀₂)
  obtain ⟨e'', he'', -⟩ := Bridge.exists_π₀_of_isHomotopyPullback (isHomotopyPullback_σ_one hY)
    ((congrArg SSet.π₀.mk (face 2 0 _ (by ext i; fin_cases i <;> rfl))).trans h₁₃)
  refine ⟨t, e', he', Eq.trans ?_ he''⟩
  refine congrArg (SSet.mapπ₀ (Y.σ (1 : Fin 2)))
    (show SSet.π₀.mk e = SSet.π₀.mk e'' from h₀₁.symm.trans ?_)
  have h := congrArg (SSet.mapπ₀ (Y.δ (2 : Fin 3))) he''
  have h₁ : Y.σ (1 : Fin 2) ≫ Y.δ (2 : Fin 3) = 𝟙 _ := Y.δ_comp_σ_succ (i := (1 : Fin 2))
  refine (congrArg SSet.π₀.mk (face 2 2 _ (by ext i; fin_cases i <;> rfl))).symm.trans
    (h.symm.trans (congrArg SSet.π₀.mk ?_))
  exact congrArg (fun k : Y _⦋1⦌ ⟶ Y _⦋1⦌ => k.app (op ⦋0⦌) e'') h₁

end HigherCat
