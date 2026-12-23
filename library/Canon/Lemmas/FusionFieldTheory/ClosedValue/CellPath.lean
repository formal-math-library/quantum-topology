/-
Paths of cells with unit faces, and values of restricted coherent maps.
-/
import Canon.Lemmas.FusionFieldTheory.ClosedValue.Homotopy
import Canon.Lemmas.HigherCat.ClosedCellsLift
import Canon.Lemmas.HigherCat.StrictificationPrecomp

/-!
# Values at closed cells along paths of cells and restrictions

A path of cells all of whose points have unit faces is a path of closed cells, so every
homotopy coherent map has the same values at its two ends. The values of the restriction of a
homotopy coherent map along a natural transformation `ι` are its values at the images under `ι`.

## Main results

* `FusionFieldTheory.π₀_mk_ofCell_eq_of_path`: the closed cells on the ends of a path.
* `FusionFieldTheory.isLoopValue_iff_of_path`: the values at the ends of a path.
* `FusionFieldTheory.isLoopValue_precomp_iff`: the values of a restriction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FusionFieldTheory

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- The closed cells on the two ends of a path of cells with unit faces lie in one path
component. -/
theorem π₀_mk_ofCell_eq_of_path
    (γ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0))))
    (hγ : ∀ (L : Fin (0 + k) → SimplexCategory) (φ : L ⟶ loopIndex k (zeroIndex 0))
      (i : Fin (0 + k)), (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        γ ≫ (F.obj (1 : ℕ)).map φ.op =
          ((γ ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))) ≫
            (F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))) ≫
            (F.obj (1 : ℕ)).map φ.op)
    {p q : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (hq : closedCells.HasUnitFaces k F (zeroIndex 0) q)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const p) (h₁ : intervalVertex 1 ≫ γ = SSet.const q) :
    SSet.π₀.mk (closedCells.ofCell k F (zeroIndex 0) p hp) =
      SSet.π₀.mk (closedCells.ofCell k F (zeroIndex 0) q hq) := by
  obtain ⟨g, -, hg⟩ := relLooping.exists_lift k (F.map (SegalGamma.unitHom (1 : ℕ)))
    (zeroIndex 0) γ _ hγ
  have key : ∀ (i : Fin 2) (r : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
      (hr : closedCells.HasUnitFaces k F (zeroIndex 0) r),
      intervalVertex i ≫ γ = SSet.const r →
        intervalVertex i ≫ g = SSet.const (closedCells.ofCell k F (zeroIndex 0) r hr) := by
    intro i r hr hi
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    have hv : γ.app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex i)) = r := by
      rw [← SSet.yonedaEquiv_comp, hi, SSet.yonedaEquiv_const]
    refine (hg (SSet.yonedaEquiv (intervalVertex i)) r (closedCells.unitCell F _ r) hv
      (congrArg (((F.map (SegalGamma.zeroHom (1 : ℕ))).app _).app _) hv) hr).trans ?_
    exact (closedCells.ofCell_eq_ofParallel k F _ r hr).symm
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨pathSpace.ofHom g, (pathSpace.ofHom_ev g 0).trans (key 0 p hp h₀),
      (pathSpace.ofHom_ev g 1).trans (key 1 q hq h₁)⟩
  exact SSet.π₀.sound e

/-- A homotopy coherent map has the same loops as values at the two ends of a path of cells
with unit faces. -/
theorem isLoopValue_iff_of_path (Z : (symmMonoidalFun F A).Obj)
    (γ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0))))
    (hγ : ∀ (L : Fin (0 + k) → SimplexCategory) (φ : L ⟶ loopIndex k (zeroIndex 0))
      (i : Fin (0 + k)), (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        γ ≫ (F.obj (1 : ℕ)).map φ.op =
          ((γ ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))) ≫
            (F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))) ≫
            (F.obj (1 : ℕ)).map φ.op)
    {p q : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p)
    (hq : closedCells.HasUnitFaces k F (zeroIndex 0) q)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const p) (h₁ : intervalVertex 1 ≫ γ = SSet.const q)
    {e : (A.obj (0 : ℕ)).Obj}
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k Z p e ℓ ↔ symmMonoidalFun.IsLoopValue k Z q e ℓ := by
  rw [symmMonoidalFun.isLoopValue_iff Z p hp, symmMonoidalFun.isLoopValue_iff Z q hq]
  exact symmMonoidalFun.isClosedValue_congr Z (π₀_mk_ofCell_eq_of_path γ hγ hp hq h₀ h₁) rfl

/-- The values of a restriction at a cell with unit faces are the values at its image. -/
theorem isLoopValue_precomp_iff {F' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}
    (ι : F' ⟶ F) (Z : (symmMonoidalFun F A).Obj)
    (p : ((F'.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces k F' (zeroIndex 0) p) {e : (A.obj (0 : ℕ)).Obj}
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k (objMap (symmMonoidalFun.precomp ι A) Z) p e ℓ ↔
      symmMonoidalFun.IsLoopValue k Z
        (((ι.app (1 : ℕ)).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) p) e ℓ := by
  rw [symmMonoidalFun.isLoopValue_iff _ p hp, symmMonoidalFun.isLoopValue_iff Z _ (hp.app ι),
    symmMonoidalFun.isClosedValue_iff, symmMonoidalFun.isClosedValue_iff,
    symmMonoidalFun.strictify_precomp, closedCellsMap_comp,
    ← closedCellsMap_app_ofCell k ι (zeroIndex 0) p hp]
  rfl

end FusionFieldTheory
