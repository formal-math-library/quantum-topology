import Canon.Lemmas.HigherCat.ZeroLineNerve

/-!
# Identities as units of composition of arrows given by edges

The left unit law is `HigherCat.HoArrow.isComposite_id_ofEdge`; this file has the right one.

## Main statements

* `HigherCat.HoArrow.isComposite_ofEdge_id`: an arrow given by an edge, followed by the identity
  of its target, has that arrow as a composite.
* `HigherCat.HoArrow.exists_isIso_square_ofEdge`: such an arrow is isomorphic to itself.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {X : SimplicialObject SSet.{u}}

/-- An arrow given by an edge `e`, followed by the identity arrow of its target, has itself as a
composite, through the degenerate triangle on `e`. -/
theorem HoArrow.isComposite_ofEdge_id (e : (X _⦋1⦌) _⦋0⦌) :
    HoArrow.IsComposite (HoArrow.ofEdge e) (HoArrow.id (edgeTarget X e)) (HoArrow.ofEdge e) := by
  have h := HoArrow.isComposite_of_triangle ((X.σ 1).app (op ⦋0⦌) e)
  have h0 : (X.δ 0).app (op ⦋0⦌) ((X.σ 1).app (op ⦋0⦌) e) =
      (X.σ 0).app (op ⦋0⦌) (edgeTarget X e) := by
    have hh : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext i
      fin_cases i <;> rfl
    simp only [SimplicialObject.δ, SimplicialObject.σ, edgeTarget, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, hh]
  have h2 : (X.δ 2).app (op ⦋0⦌) ((X.σ 1).app (op ⦋0⦌) e) = e := by
    have hh : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, hh]
    simp
  have h1 : (X.δ 1).app (op ⦋0⦌) ((X.σ 1).app (op ⦋0⦌) e) = e := by
    have hh : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, hh]
    simp
  rw [h2, h0, h1, ← HoArrow.id_eq_ofEdge] at h
  exact h

/-- An arrow given by an edge is isomorphic to itself, by the identities of its ends. -/
theorem HoArrow.exists_isIso_square_ofEdge (e : (X _⦋1⦌) _⦋0⦌) :
    ∃ p q c : HoArrow X, p.IsIso ∧ q.IsIso ∧ HoArrow.IsComposite (HoArrow.ofEdge e) q c ∧
      HoArrow.IsComposite p (HoArrow.ofEdge e) c :=
  ⟨HoArrow.id _, HoArrow.id _, HoArrow.ofEdge e, HoArrow.isIso_id _, HoArrow.isIso_id _,
    HoArrow.isComposite_ofEdge_id e, HoArrow.isComposite_id_ofEdge e⟩

end HigherCat
