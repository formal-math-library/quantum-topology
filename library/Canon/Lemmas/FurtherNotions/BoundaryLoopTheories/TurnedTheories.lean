import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.Restriction
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.Target

/-!
# The values of turned theories

A matrix of `O(d + 1)` turns a framed theory with values in a looping, and the value of the turned
theory at a framed point is the value of the theory at the point turned back.

## Main definitions and results

* `FurtherNotions.BoundaryLoopTheories.turnTheories`: the theories turned by a matrix.
* `FurtherNotions.BoundaryLoopTheories.turnTheories_comp_evalFramed`: their values.
* `FurtherNotions.BoundaryLoopTheories.framedAction_comp_turnTheories`: turned theories and the action.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord CobordismSingularities

noncomputable section

namespace FurtherNotions.BoundaryLoopTheories

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- A matrix as a vertex of the simplicial group. -/
def matrixVertex (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) : (orthogonalSing (d + 1)) _⦋0⦌ :=
  ContinuousMap.const (ExtSimplex 0) g

/-- The theories turned by a matrix `g`. -/
def turnTheories (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    (framedLoopTheories k d e C).X ⟶ (framedLoopTheories k d e C).X :=
  CartesianMonoidalCategory.lift (SSet.const (matrixVertex d g)) (𝟙 _) ≫
    framedAction k d e C

/-- **The values of a turned theory** are the values at the framed bordisms turned back. -/
theorem turnTheories_comp_evalFramed (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ)
    (p : ((Functor.uncurry.obj (framedBlockMod d)).obj
      (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _)).X _⦋0⦌) :
    turnTheories k d e C g ≫ evalFramed k d e C p =
      evalFramed k d e C (StableStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹) p) := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun Z => Subtype.ext ?_)
  funext m σ
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.1 m σ) ?_)
  refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl
  let A : SegalGamma × (Fin (d + 1) → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} (orthogonalSing (d + 1)) :=
    Functor.uncurry.obj (PBordFrGamma.mod (d + 1) (d + 1))
  let h : (orthogonalSing (d + 1)) _⦋0⦌ := invApp _ (matrixVertex d g)
  let t : (((1 : ℕ), op (zeroIndex (d + 1))) : SegalGamma × _) ⟶
      ((1 : ℕ), op ((lastDirections e).obj (morphismIndex n k))) :=
    Prod.mkHom (𝟙 _) (toZero ((lastDirections e).obj (morphismIndex n k))).op
  let r : (((1 : ℕ), op (morphismIndex n k)) : SegalGamma × _) ⟶ σ.left :=
    Prod.mkHom (SegalGamma.ofFun (m := 1) fun _ => x.1.down.1.2) x.1.down.1.1.op
  let r' := (Functor.prod (𝟭 SegalGamma) (lastDirections e).op).map r
  show smulApp (orthogonalSing (d + 1)) (A.obj _).X
      ((orthogonalSing (d + 1)).map (SimplexCategory.const c.unop ⦋0⦌ 0).op h)
      ((A.obj _).X.map (SimplexCategory.const c.unop ⦋0⦌ 0).op
        ((A.map r').hom.app _ ((A.map t).hom.app _ p))) =
    (A.obj _).X.map (SimplexCategory.const c.unop ⦋0⦌ 0).op
      ((A.map r').hom.app _ ((A.map t).hom.app _
        (smulApp (orthogonalSing (d + 1)) (A.obj _).X h p)))
  have hm : ∀ {X Y} (f : X ⟶ Y) (a : (A.obj X).X _⦋0⦌), (A.map f).hom.app _
      (smulApp (orthogonalSing (d + 1)) (A.obj X).X h a) =
        smulApp (orthogonalSing (d + 1)) (A.obj Y).X h ((A.map f).hom.app _ a) := fun f a =>
    (isModHom_iff_smulApp (orthogonalSing (d + 1)) _ _ _).1 inferInstance _ h a
  exact ((congrArg ((A.obj _).X.map (SimplexCategory.const c.unop ⦋0⦌ 0).op)
    ((congrArg ((A.map r').hom.app _) (hm t p)).trans (hm r' _))).trans
      (map_smulApp (orthogonalSing (d + 1)) (A.obj _).X _ _ _)).symm

/-- Conjugation with a matrix `g`, continuous. -/
def conjugation (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    C(Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Matrix.orthogonalGroup (Fin (d + 1)) ℝ) where
  toFun h := g * h * g⁻¹
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

/-- **Turning theories is equivariant** along the conjugation. -/
theorem framedAction_comp_turnTheories (g : Matrix.orthogonalGroup (Fin (d + 1)) ℝ) :
    framedAction k d e C ≫ turnTheories k d e C g =
      (extSing.map (conjugation d g) ⊗ₘ turnTheories k d e C g) ≫ framedAction k d e C := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let G := orthogonalSing (d + 1)
  let Z := (framedLoopTheories k d e C).X
  let P : G.obj Δ := G.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op (matrixVertex d g)
  show smulApp G Z P (smulApp G Z x.1 x.2) =
    smulApp G Z ((extSing.map (conjugation d g)).app Δ x.1) (smulApp G Z P x.2)
  rw [← mulApp_smulApp, ← mulApp_smulApp]
  refine congrArg (fun h => smulApp G Z h x.2) ?_
  let h : C(ExtSimplex Δ.unop.len, Matrix.orthogonalGroup (Fin (d + 1)) ℝ) := x.1
  exact ContinuousMap.ext fun s => (inv_mul_cancel_right (g * h s) g).symm

end FurtherNotions.BoundaryLoopTheories
