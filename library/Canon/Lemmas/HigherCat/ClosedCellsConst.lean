/-
A cell of the constant `Γ`-object of a commutative monoid that is not closed.
-/
import Canon.Lemmas.HigherCat.ClosedCellsStrict
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Closed cells of dimension one of the constant `Γ`-object of a commutative monoid

For a map `u : U ⟶ X` of multi-simplicial spaces such that the levels of `X` have only constant
paths, an arrow of `X` with both ends in `U` has as ends the images of its two objects of `U`.

The `Γ`-object of a commutative monoid `M` that is constant in the multi-index has discrete
levels, its value at `⟨0⟩` is a point that goes to the zero element, and its structure maps in
the multi-index are identities. So the cell under a closed cell of dimension one is the zero
element: a nonzero element of `M`, as a cell of dimension one, is not the cell under any closed
cell. Its source and its target are the element itself, which is not the unit. More generally
two elements of `M`, as cells of any positive dimension, have the same faces only if they are
equal, and the image of the value at `⟨0⟩` is the zero element.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 1)}

/-- When the levels of the target have only constant paths, the source and the target of the
arrow of an arrow with ends in the source are the images of its two objects of the source. -/
theorem relHom.ends_app_fst_eq (u : U ⟶ X) (cX : ∀ M, HasConstantPaths (X.obj M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) (c : ((relHom u).obj K) _⦋0⦌) :
    (X.ends.app K).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) c) =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app K).app (op ⦋0⦌)
        ((hoPullback.snd _ _).app (op ⦋0⦌) c) :=
  congrArg (fun t => t.app (op ⦋0⦌) c)
    (HasConstantPaths.hoPullback_condition ((cX _).tensor (cX _)) (X.ends.app K)
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app K))

end NUpleSimplicialSpace

open NUpleSimplicialSpace

variable {M : Type u} [AddCommMonoid M]

/-- The cell under a closed cell of dimension one of the constant `Γ`-object of a commutative
monoid is the zero element. -/
theorem gammaConst.toCell_app_eq_zero
    (c : (closedCells (n := 0) 1 ((gammaConst (0 + 1)).obj (AddCommMonCat.of M))).Obj) :
    (closedCells.toCell 1 ((gammaConst (0 + 1)).obj (AddCommMonCat.of M)) (zeroIndex 0)).app
        (op ⦋0⦌) c =
      gammaConst.ofElement (0 + 1) (op (loopIndex 1 (zeroIndex 0))) 0 := by
  have h := relHom.ends_app_fst_eq
    (((gammaConst (0 + 1)).obj (AddCommMonCat.of M)).map (SegalGamma.unitHom (1 : ℕ)))
    (fun _ => hasConstantPaths_discrete _) (op (zeroIndex 0)) c
  have h1 := congrArg Prod.fst h
  funext j
  refine (congrFun h1 j).trans ?_
  change gammaPush _ _ j = _
  simp [gammaPush, gammaConst.ofElement]

/-- A nonzero element of a commutative monoid, as a cell of dimension one of its constant
`Γ`-object, is not the cell under a closed cell: its source and its target are the element
itself, and the value at `⟨0⟩` goes to the zero element. -/
theorem gammaConst.toCell_app_ne_ofElement {a : M} (ha : a ≠ 0)
    (c : (closedCells (n := 0) 1 ((gammaConst (0 + 1)).obj (AddCommMonCat.of M))).Obj) :
    (closedCells.toCell 1 ((gammaConst (0 + 1)).obj (AddCommMonCat.of M)) (zeroIndex 0)).app
        (op ⦋0⦌) c ≠
      gammaConst.ofElement (0 + 1) (op (loopIndex 1 (zeroIndex 0))) a := fun h =>
  ha (congrFun ((gammaConst.toCell_app_eq_zero c).symm.trans h) 0).symm

/-- Every cell of the value at `⟨0⟩` of the constant `Γ`-object of a commutative monoid goes to
the zero element under any morphism `⟨0⟩ ⟶ ⟨1⟩` of `Γ`. -/
theorem gammaConst.map_app_app_eq_zero {n : ℕ}
    (f : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (x : ((((gammaConst n).obj (AddCommMonCat.of M)).obj (0 : ℕ)).obj K) _⦋0⦌) :
    ((((gammaConst n).obj (AddCommMonCat.of M)).map f).app K).app (op ⦋0⦌) x =
      gammaConst.ofElement n K 0 := by
  funext j
  change gammaPush _ _ j = _
  simp [gammaPush, gammaConst.ofElement]

/-- Two elements of a commutative monoid, as cells of dimension `k + 1` of its constant
`Γ`-object, have the same faces in the first `k + 1` directions exactly when they are equal:
the structure maps in the multi-index are identities. -/
theorem gammaConst.haveSameFaces_ofElement_iff {n : ℕ} (k : ℕ) (K : Fin n → SimplexCategory)
    (m m' : M) :
    HaveSameFaces (k + 1) (((gammaConst (n + k + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)) K
        (gammaConst.ofElement (n + k + 1) (op (loopIndex (k + 1) K)) m)
        (gammaConst.ofElement (n + k + 1) (op (loopIndex (k + 1) K)) m') ↔ m = m' := by
  refine ⟨fun h => ?_, fun h => h ▸ fun _ _ _ _ _ => rfl⟩
  exact congrFun (congrArg Prod.fst h.ends_app_eq) 0

end HigherCat
