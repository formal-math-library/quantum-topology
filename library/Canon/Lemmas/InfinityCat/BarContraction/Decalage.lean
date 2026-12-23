import Canon.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.BarContraction.Contraction

/-!
# The extra degeneracy of a shifted simplicial object

Adding a last vertex to `[n]` is natural, the inclusion of `[n]` is split by merging the last two
vertices of `[n + 2]`, and the last vertex is a map out of `[0]`, split by the map `[1] ⟶ [0]`: the
data that contract the base change of a coCartesian fibration over `N(Δᵒᵖ)` along `[n] ↦ [n + 1]`.

## Main definitions

* `InfinityCat.DeltaN.lastVertex`, `InfinityCat.DeltaN.toPoint`, `InfinityCat.DeltaN.mergeLast`.

## Main results

* `InfinityCat.DeltaN.mergeLast_skipMarked`, `InfinityCat.DeltaN.mergeLast_lastVertex`,
  `InfinityCat.DeltaN.toPoint_lastVertex`: the identities of an extra degeneracy.
* `InfinityCat.DeltaN.addMarkedFirst_addMarked`: the two added vertices commute.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.DeltaN

private theorem predAbove_last_last' (n : ℕ) :
    (Fin.last n).predAbove (Fin.last (n + 1)) = Fin.last n := by
  rw [← Fin.succ_last, Fin.predAbove_succ_of_le _ _ le_rfl]

private theorem mergeLast_natural {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 3)) :
    (SimplexCategory.addTop.map f).toOrderHom ((Fin.last (a.len + 1)).predAbove i) =
      (Fin.last (b.len + 1)).predAbove
        ((SimplexCategory.addTop.map (SimplexCategory.addTop.map f)).toOrderHom i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [predAbove_last_last']
    exact (SimplexCategory.addTop_map_apply_last f).trans ((congrArg _
      (SimplexCategory.addTop_map_apply_last (SimplexCategory.addTop.map f))).trans
        (predAbove_last_last' _)).symm
  | cast i =>
    rw [Fin.predAbove_last_castSucc]
    exact ((congrArg _
      (SimplexCategory.addTop_map_apply_castSucc (SimplexCategory.addTop.map f) i)).trans
        Fin.predAbove_last_castSucc).symm

private theorem addTop_addBottom {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 3)) :
    (SimplexCategory.addTop.map (SimplexCategory.addBottom.map f)).toOrderHom i =
      (SimplexCategory.addBottom.map (SimplexCategory.addTop.map f)).toOrderHom i := by
  induction i using Fin.lastCases with
  | last =>
    exact (SimplexCategory.addTop_map_apply_last _).trans
      ((congrArg Fin.succ (SimplexCategory.addTop_map_apply_last f)).trans (Fin.succ_last _)).symm
  | cast i =>
    refine (SimplexCategory.addTop_map_apply_castSucc _ i).trans ?_
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact ((congrArg Fin.succ (SimplexCategory.addTop_map_apply_castSucc f i)).trans
        (Fin.succ_castSucc _)).symm

private theorem mergeLast_skipLast (a : SimplexCategory) (i : Fin (a.len + 2)) :
    (Fin.last (a.len + 1)).predAbove
      ((SimplexCategory.addTop.map (SimplexCategory.δ (Fin.last (a.len + 1)) :
        a ⟶ SimplexCategory.addTop.obj a)).toOrderHom i) = i := by
  induction i using Fin.lastCases with
  | last =>
    exact (congrArg _ (SimplexCategory.addTop_map_apply_last _)).trans
      (predAbove_last_last' _)
  | cast i =>
    refine (congrArg _ (SimplexCategory.addTop_map_apply_castSucc _ i)).trans ?_
    exact Fin.predAbove_last_castSucc.trans (Fin.succAbove_last_apply i)

private theorem mergeLast_constLast (a : SimplexCategory)
    (i : Fin ((SimplexCategory.addTop.obj ⦋0⦌).len + 1)) :
    (Fin.last (a.len + 1)).predAbove
      ((SimplexCategory.addTop.map (SimplexCategory.const ⦋0⦌ (SimplexCategory.addTop.obj a)
        (Fin.last _))).toOrderHom i) = Fin.last (a.len + 1) := by
  induction i using Fin.lastCases with
  | last =>
    exact (congrArg _ (SimplexCategory.addTop_map_apply_last _)).trans
      (predAbove_last_last' _)
  | cast i =>
    exact (congrArg _ (SimplexCategory.addTop_map_apply_castSucc _ i)).trans
      Fin.predAbove_last_castSucc

/-- The interval `[0]`, as an object of `Δᵒᵖ`. -/
abbrev opPoint : (DeltaN.{u} 1)ᵒᵖ := op (of fun _ => ⦋0⦌)

/-- The last of the vertices of `[n + 1]`, natural in `[n]`. -/
def lastVertex :
    addMarked.{u}.op ⟶ (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj opPoint.{u} where
  app X := Quiver.Hom.op (fun k =>
    SimplexCategory.const ⦋0⦌ (SimplexCategory.addTop.obj (X.unop.shape k)) (Fin.last _))
  naturality X Y f := Quiver.Hom.unop_inj (funext fun k => by
    ext i : 3
    exact SimplexCategory.addTop_map_apply_last (f.unop k))

/-- The map from `[1]` to `[0]`. -/
def toPoint : opPoint.{u} ⟶ addMarked.{u}.op.obj opPoint.{u} :=
  Quiver.Hom.op (fun _ => SimplexCategory.const _ ⦋0⦌ 0)

/-- The map from `[n + 2]` to `[n + 1]` that merges the last two vertices, natural in `[n]`. -/
def mergeLast : addMarked.{u}.op ⟶ addMarked.{u}.op ⋙ addMarked.{u}.op where
  app X := Quiver.Hom.op (fun k => SimplexCategory.σ (Fin.last ((X.unop.shape k).len + 1)))
  naturality X Y f := Quiver.Hom.unop_inj (funext fun k => by
    ext i : 3
    exact mergeLast_natural (f.unop k) i)

/-- Merging the last two vertices splits the inclusion that leaves out the last one. -/
theorem mergeLast_skipMarked (c : (DeltaN.{u} 1)ᵒᵖ) :
    mergeLast.app c ≫ addMarked.{u}.op.map
      ((NatTrans.op skipMarked.{u} : addMarked.{u}.op ⟶ 𝟭 _).app c) = 𝟙 _ :=
  Quiver.Hom.unop_inj (funext fun k => by
    ext i : 3
    exact mergeLast_skipLast (c.unop.shape k) i)

/-- Merging the last two vertices sends both of them to the last one. -/
theorem mergeLast_lastVertex (c : (DeltaN.{u} 1)ᵒᵖ) :
    mergeLast.app c ≫ addMarked.{u}.op.map (lastVertex.app c) = lastVertex.app c ≫ toPoint :=
  Quiver.Hom.unop_inj (funext fun k => by
    ext i : 3
    exact mergeLast_constLast (c.unop.shape k) i)

/-- The map `[1] ⟶ [0]` splits the last vertex of `[1]`. -/
theorem toPoint_lastVertex : toPoint.{u} ≫ lastVertex.app opPoint.{u} = 𝟙 _ :=
  Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)

/-- Adding a first and a last vertex commute. -/
theorem addMarkedFirst_addMarked :
    addMarkedFirst.{u}.op ⋙ addMarked.{u}.op = addMarked.{u}.op ⋙ addMarkedFirst.{u}.op :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq
    (Quiver.Hom.unop_inj (funext fun k => by
      ext i : 3
      exact addTop_addBottom (f.unop k) i))

end InfinityCat.DeltaN
