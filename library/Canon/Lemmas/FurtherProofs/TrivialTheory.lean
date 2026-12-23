import Canon.HigherCat.GammaComplete
import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.ClosedValueUnit
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# The trivial field theory

The constant map at the unit of a symmetric monoidal `(∞, n)`-category is a field theory on the
bordisms of any kind. Its value at every closed manifold is the iterated identity of the unit, the
scalar `1`.

## Main definitions

* `FurtherProofs.trivialTheory F e`: the constant map from `F` at the images of the object `e` of
  the unit part.

## Main results

* `FurtherProofs.evalObj_trivialTheory`: its value at every object is the unit.
* `FurtherProofs.isLoopValue_trivialTheory`: its value at every closed cell is the iterated
  identity of the unit.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherProofs

variable {n : ℕ}

/-- The trivial field theory: the map of functors from Segal's category that is constant at the
images of an object `e` of the value of the target at `⟨0⟩`, its unit. -/
def trivialTheory (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (e : (A.obj (0 : ℕ)).Obj) : F ⟶ A where
  app m := (F.obj m).constAt (gammaBase A e m)
  naturality m m' f := by
    rw [comp_constAt, ← objMap_map_gammaBase A e f]
    ext K : 2
    exact (congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) (gammaBase A e m))
      ((A.map f).naturality (toZero K.unop).op))).symm.trans (SSet.const_comp
        (((A.obj m).map (toZero K.unop).op).app (op ⦋0⦌) (gammaBase A e m))
        ((A.map f).app K)).symm

/-- At every cell the trivial field theory is the degenerate cell at the unit. -/
theorem trivialTheory_app_vertex (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma)
    (K : Fin n → SimplexCategory) (p : ((F.obj m).obj (op K)) _⦋0⦌) :
    (((trivialTheory F e).app m).app (op K)).app (op ⦋0⦌) p =
      ((A.obj m).map (toZero K).op).app (op ⦋0⦌) (gammaBase A e m) := by
  have h : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  change ((A.obj m).obj (op K)).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op _ = _
  rw [h]
  exact ((A.obj m).obj (op K)).map_id_apply _ _

/-- The trivial field theory sends every object to the unit. -/
theorem objMap_trivialTheory (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma)
    (x : (F.obj m).Obj) : objMap ((trivialTheory F e).app m) x = gammaBase A e m := by
  have h : toZero (zeroIndex n) = 𝟙 (zeroIndex n) := funext fun _ => Subsingleton.elim _ _
  refine (trivialTheory_app_vertex F e m (zeroIndex n) x).trans ?_
  rw [h]
  exact congrArg (fun t => t.app (op ⦋0⦌) (gammaBase A e m)) ((A.obj m).map_id _)

/-- The value of the trivial field theory at every object is the unit. -/
theorem evalObj_trivialTheory (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (e : (A.obj (0 : ℕ)).Obj)
    (x : (F.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj A x).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (trivialTheory F e)) =
      gammaBase A e (1 : ℕ) := by
  rw [symmMonoidalFun.evalObj_eq]
  exact (coherentNat.evalAt_ofNatTrans _ _ _).trans (objMap_trivialTheory F e (1 : ℕ) x)

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- The value of the trivial field theory at every closed cell is the iterated identity of the
unit. -/
theorem isLoopValue_trivialTheory (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj)
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 0) p) :
    symmMonoidalFun.IsLoopValue k (symmMonoidalFun.ofNatTrans (trivialTheory F e)) p e
      (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) := by
  -- the unit cell over `e`
  let e₀ : ((A.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌ :=
    ((A.obj (0 : ℕ)).map (toZero (loopIndex k (zeroIndex 0))).op).app (op ⦋0⦌) e
  have hv : (((trivialTheory F e).app (1 : ℕ)).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌)
      p = ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app
        (op ⦋0⦌) e₀ :=
    (trivialTheory_app_vertex F e (1 : ℕ) (loopIndex k (zeroIndex 0)) p).trans
      (congrArg (fun t => t.app (op ⦋0⦌) e) ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality
        (toZero (loopIndex k (zeroIndex 0))).op)).symm
  have h₁ := (symmMonoidalFun.isLoopValue_unitHom_base (symmMonoidalFun.ofNatTrans (𝟙 A))
    (fun M => hA.isWeakEquivalence_toUnit_obj_zero M) e₀ e).2
  refine ⟨hp, ?_⟩
  unfold symmMonoidalFun.IsClosedValue at h₁ ⊢
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans] at h₁ ⊢
  rw [closedCellsMap_id, Category.id_comp] at h₁
  refine (congrArg (fun c => IsEquivalentObj (closedCells k (symmMonoidalFun.resolution A))
    (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)) c) _)
      ((closedCellsMap_app_ofCell k (trivialTheory F e) (zeroIndex 0) p hp).trans
        (closedCells.ofCell_congr k A (zeroIndex 0) _ _ hv))).mpr h₁

end FurtherProofs
