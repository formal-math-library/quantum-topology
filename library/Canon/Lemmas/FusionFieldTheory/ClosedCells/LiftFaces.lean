/-
Families of closed cells on families of cells, natural in the multi-index.
-/
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Faces of families of closed cells

The family of closed cells with constant paths on a family of cells is natural in the
multi-index: its faces are the families on the faces.

## Main results

* `FusionFieldTheory.familyLift_map`: the faces of the lift.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {W : SSet.{u}}

/-- The lift of a family followed by a map of multi-indices is the lift of the face family. -/
theorem relFamilyLift_map :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      {K K' : Fin n → SimplexCategory} (ψ : K' ⟶ K) (γ : W ⟶ X.obj (op (loopIndex k K)))
      (ε : W ⟶ U.obj (op (loopIndex k K))) (h : HasFaceFamily k u K γ ε)
      (h' : HasFaceFamily k u K' (γ ≫ X.map (loopIndexMap k ψ).op)
        (ε ≫ U.map (loopIndexMap k ψ).op)),
      relFamilyLift k u K γ ε h ≫ (relLooping k u).map ψ.op =
        relFamilyLift k u K' (γ ≫ X.map (loopIndexMap k ψ).op)
          (ε ≫ U.map (loopIndexMap k ψ).op) h'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, n, U, X, u, K, K', ψ, γ, ε, h, h' => by
    have e : hoPullback.lift h.comp_ends ≫ (relHom u).map (loopIndexMap k ψ).op =
        hoPullback.lift h'.comp_ends := by
      change _ ≫ hoPullback.map _ _ _
        (X.ends.naturality (loopIndexMap k ψ).op).symm
        (((curryMap u).app (op ⦋0⦌) ⊗ₘ
          (curryMap u).app (op ⦋0⦌)).naturality (loopIndexMap k ψ).op).symm = _
      erw [hoPullback.lift_map]
      refine hoPullback.lift_congr _ rfl ?_
      exact (Category.assoc _ _ _).trans ((congrArg (ε ≫ ·)
        (U.ends.naturality (loopIndexMap k ψ).op).symm).trans (Category.assoc _ _ _).symm)
    have hs : HasFaceFamily k (relUnit u) K'
        (hoPullback.lift h.comp_ends ≫ (relHom u).map (loopIndexMap k ψ).op)
        (ε ≫ (U.curry _⦋1⦌).map (loopIndexMap k ψ).op) := e.symm ▸ h'.step
    exact (relFamilyLift_map k (relUnit u) ψ _ ε h.step hs).trans
      (relFamilyLift_congr k _ K' e rfl hs h'.step)

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
  {K K' : Fin n → SimplexCategory} {γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))}

/-- The cell of the unit part under a face is the face of the cell under it. -/
theorem comp_map_comp_zeroHom (γ : W ⟶ (A.obj (1 : ℕ)).obj (op (loopIndex k K))) (ψ : K' ⟶ K) :
    (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op) ≫
        (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K')) =
      (γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K))) ≫
        (A.obj (0 : ℕ)).map (loopIndexMap k ψ).op :=
  (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·)
    ((A.map (SegalGamma.zeroHom (1 : ℕ))).naturality (loopIndexMap k ψ).op)).trans
      (Category.assoc _ _ _).symm)

/-- **The faces of the family of closed cells** are the families on the faces. -/
theorem familyLift_map (h : HasUnitFaceFamily k A K γ) (ψ : K' ⟶ K)
    (h' : HasUnitFaceFamily k A K' (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op)) :
    familyLift k A K γ h ≫ (closedCells k A).map ψ.op =
      familyLift k A K' (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op) h' := by
  have hs : HasFaceFamily k (A.map (SegalGamma.unitHom (1 : ℕ))) K'
      (γ ≫ (A.obj (1 : ℕ)).map (loopIndexMap k ψ).op)
      ((γ ≫ (A.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K))) ≫
        (A.obj (0 : ℕ)).map (loopIndexMap k ψ).op) := by
    rw [← comp_map_comp_zeroHom]
    exact h'
  exact (relFamilyLift_map k _ ψ γ _ h hs).trans
    (relFamilyLift_congr k _ K' rfl (comp_map_comp_zeroHom γ ψ).symm hs h')

end FusionFieldTheory
