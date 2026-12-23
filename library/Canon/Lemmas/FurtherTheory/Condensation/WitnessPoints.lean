import Canon.HigherCat.HomSpace
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The underlying points of arrows and composition witnesses

The long side of the triangle of a witness is the underlying point of its composite, the identity
arrow lies over the degenerate point, and over a level `0` with constant paths the vertices of
that triangle are the prescribed objects.

## Main results

* `FurtherTheory.Condensation.fst_composite`, `fst_identity`, `witness_vertices`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.Condensation

variable {n : ℕ} (C : NUpleSimplicialSpace.{u} (n + 1))

/-- The underlying point of a composite is the long side of the underlying triangle. -/
theorem fst_composite (x y z : C.Obj) (t : (C.compSpace x y z).Obj) :
    objMap (hoPullbackFunctor.fst _ _ : C.homSpace x z ⟶ C.curry.obj (op ⦋1⦌))
        (objMap (C.compComposite x y z) t) =
      objMap (C.curry.δ 1)
        (objMap (hoPullbackFunctor.fst _ _ : C.compSpace x y z ⟶ C.curry.obj (op ⦋2⦌)) t) := by
  refine congrArg (fun φ => φ.app (op ⦋0⦌) t) (?_ : (C.compComposite x y z).app (op (zeroIndex n)) ≫
      hoPullback.fst _ _ = hoPullback.fst _ _ ≫ (C.curry.δ 1).app (op (zeroIndex n)))
  dsimp only [compComposite, hoPullbackFunctor.map]
  exact hoPullback.map_fst ..

/-- The underlying point of an identity is the degenerate point. -/
theorem fst_identity (x : C.Obj) :
    objMap (hoPullbackFunctor.fst _ _ : C.homSpace x x ⟶ C.curry.obj (op ⦋1⦌)) (C.idHom x) =
      SSet.yonedaEquiv ((C.objPoint x).app (op (zeroIndex n)) ≫
        (C.curry.σ 0).app (op (zeroIndex n))) := by
  unfold NUpleSimplicialSpace.idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)

/-- Over a level `0` with constant paths the triangle of a witness has the prescribed vertices. -/
theorem witness_vertices (x y z : C.Obj)
    (hc : HasConstantPaths ((C.curry.obj (op ⦋0⦌) ⊗
      (C.curry.obj (op ⦋0⦌) ⊗ C.curry.obj (op ⦋0⦌))).obj (op (zeroIndex n))))
    (t : (C.compSpace x y z).Obj) (v : Fin 3) :
    objMap (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op)
        (objMap (hoPullbackFunctor.fst _ _ : C.compSpace x y z ⟶ C.curry.obj (op ⦋2⦌)) t) =
      (C.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) (![x, y, z] v) := by
  have hconst : ∀ {A B : SSet.{u}} (w : A _⦋0⦌) (q : B _⦋0⦌),
      (SSet.const (X := B) w).app (op ⦋0⦌) q = w := fun {A B} w q => by
    change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w = w
    rw [SimplexCategory.const_eq_id]
    simp
  have hv := congrArg (fun φ => φ.app (op ⦋0⦌) t) (hc.hoPullback_condition
    ((lift (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op (zeroIndex n)))
    ((lift (C.objPoint x) (lift (C.objPoint y) (C.objPoint z))).app (op (zeroIndex n))))
  let q := (hoPullback.snd
    ((lift (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (C.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op (zeroIndex n)))
    ((lift (C.objPoint x) (lift (C.objPoint y) (C.objPoint z))).app (op (zeroIndex n)))).app
      (op ⦋0⦌) t
  fin_cases v
  · exact (congrArg Prod.fst hv).trans (hconst (B := Δ[0]) _ q)
  · exact (congrArg (Prod.fst ∘ Prod.snd) hv).trans (hconst (B := Δ[0]) _ q)
  · exact (congrArg (Prod.snd ∘ Prod.snd) hv).trans (hconst (B := Δ[0]) _ q)

end FurtherTheory.Condensation
