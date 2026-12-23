import Canon.Lemmas.HigherCat.LoopingContraction
import Canon.HigherCat.LoopGamma

/-!
# The cells of iterated loopings, naturally

The levels `X_{1, …, 1, K}`, with `k` entries `1`, of an (n+k)-uple simplicial space form an
n-uple simplicial space, the `k`-fold slice, and the cell maps of the `k`-fold looping are a map
to it, natural in maps that respect the base objects. Conversely a map into the slice with the
faces of the image of a contracted source lifts to the looping, naturally.

## Main definitions and results

* `HigherCat.NUpleSimplicialSpace.loopSlice k X`, `loopSliceMap`: the slice and its maps.
* `HigherCat.NUpleSimplicialSpace.loopCells k X x`: the cell map, with
  `iteratedLoopingMap_comp_cells`.
* `HigherCat.NUpleSimplicialSpace.loopIndexMap`: the maps of the indices `(1, …, 1, K)`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

/-- A morphism of multi-indices with identities put in front at `k` entries `1`. -/
def loopIndexMap : (k : ℕ) → {n : ℕ} → {K K' : Fin n → SimplexCategory} → (K ⟶ K') →
    (loopIndex k K ⟶ loopIndex k K')
  | 0, _, _, _, f => f
  | k + 1, _, K, K', f => (consFunctor _).map
      ((𝟙 ⦋1⦌, loopIndexMap k f) :
        ((⦋1⦌, loopIndex k K) : SimplexCategory × (Fin _ → SimplexCategory)) ⟶
          (⦋1⦌, loopIndex k K'))

/-- The multi-index `(1, …, 1, K)` is functorial in `K`: identities. -/
theorem loopIndexMap_id : ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory),
    loopIndexMap k (𝟙 K) = 𝟙 (loopIndex k K)
  | 0, _, _ => rfl
  | k + 1, _, K => by
      refine Eq.trans ?_ ((consFunctor _).map_id _)
      show (consFunctor _).map _ = _
      rw [loopIndexMap_id k K]
      rfl

/-- The multi-index `(1, …, 1, K)` is functorial in `K`: composites. -/
theorem loopIndexMap_comp : ∀ (k : ℕ) {n : ℕ} {K K' K'' : Fin n → SimplexCategory} (f : K ⟶ K')
    (g : K' ⟶ K''), loopIndexMap k (f ≫ g) = loopIndexMap k f ≫ loopIndexMap k g
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, K, K', K'', f, g => by
      refine Eq.trans ?_ ((consFunctor _).map_comp _ _)
      show (consFunctor _).map _ = _
      rw [loopIndexMap_comp k f g]
      rfl

/-- The functor `K ↦ (1, …, 1, K)`, with `k` entries `1`. -/
def loopIndexFunctor (k : ℕ) {n : ℕ} :
    (Fin n → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory) where
  obj K := loopIndex k K
  map f := loopIndexMap k f
  map_id K := loopIndexMap_id k K
  map_comp f g := loopIndexMap_comp k f g

variable {n : ℕ}

/-- The `k`-fold slice of an (n+k)-uple simplicial space: the n-uple simplicial space with
levels `X_{1, …, 1, K}`. -/
def loopSlice (k : ℕ) (X : NUpleSimplicialSpace.{u} (n + k)) : NUpleSimplicialSpace.{u} n :=
  (loopIndexFunctor k).op ⋙ X

/-- The map of slices induced by a map. -/
def loopSliceMap (k : ℕ) {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) :
    loopSlice k X ⟶ loopSlice k Y :=
  Functor.whiskerLeft _ f

/-- The cell map is natural in the level. -/
theorem toCell_naturality : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj)
    {K K' : Fin n → SimplexCategory} (f : K ⟶ K'),
    (iteratedLooping k X x).map f.op ≫ iteratedLooping.toCell k X x K =
      iteratedLooping.toCell k X x K' ≫ X.map (loopIndexMap k f).op
  | 0, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, X, x, K, K', f => by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (toCell_naturality k (X.homSpace x x) (X.idHom x) f)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (homSpace_map_fst x x (loopIndexMap k f).op)).trans ?_
      exact (Category.assoc _ _ _).symm

/-- The cell map of the `k`-fold looping, as a map of n-uple simplicial spaces to the slice. -/
noncomputable def loopCells (k : ℕ) (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj) :
    iteratedLooping k X x ⟶ loopSlice k X where
  app K := iteratedLooping.toCell k X x K.unop
  naturality _ _ f := toCell_naturality k X x f.unop

/-- The arrow under the image of a point of a space of arrows is the image of its arrow. -/
theorem homSpaceMapOfEq_app_fst {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceMapOfEq f h h).app L ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ ((curryMap f).app (op ⦋1⦌)).app L :=
  hoPullback.map_fst _ _ _
    (congrArg (fun t => t.app L) (ends_comp_tensorHom f))
    (congrArg (fun t => t.app L)
      (show lift (X.objPoint x) (X.objPoint x) ≫
          ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint y) (Y.objPoint y) by
        subst h; ext : 1 <;> simp [objPoint_comp_curryMap]))

/-- The paths of the image of a point of a space of arrows are the images of its paths. -/
theorem homSpaceMapOfEq_app_path {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) {x : X.Obj}
    {y : Y.Obj} (h : objMap f x = y) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceMapOfEq f h h).app L ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫
      (ihom Δ[1]).map (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app L) :=
  hoPullback.map_path _ _ _
    (congrArg (fun t => t.app L) (ends_comp_tensorHom f))
    (congrArg (fun t => t.app L)
      (show lift (X.objPoint x) (X.objPoint x) ≫
          ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint y) (Y.objPoint y) by
        subst h; ext : 1 <;> simp [objPoint_comp_curryMap]))

/-- The cell map is natural in maps that respect the base objects, level by level. -/
theorem iteratedLoopingMap_app_comp_toCell : ∀ (k : ℕ) {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj}
    (h : objMap f x = y) (K : Fin n → SimplexCategory),
    (iteratedLoopingMap k f h).app (op K) ≫ iteratedLooping.toCell k Y y K =
      iteratedLooping.toCell k X x K ≫ f.app (op (loopIndex k K))
  | 0, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, X, Y, f, x, y, h, K => by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (iteratedLoopingMap_app_comp_toCell k (homSpaceMapOfEq f h h)
        (objMap_homSpaceMapOfEq_idHom f h) K)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (_ ≫ ·) (homSpaceMapOfEq_app_fst f h (op (loopIndex k K)))

/-- The cell map is natural in maps that respect the base objects. -/
theorem iteratedLoopingMap_comp_cells (k : ℕ) {X Y : NUpleSimplicialSpace.{u} (n + k)}
    (f : X ⟶ Y) {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    iteratedLoopingMap k f h ≫ loopCells k Y y = loopCells k X x ≫ loopSliceMap k f :=
  NatTrans.ext (funext fun K => iteratedLoopingMap_app_comp_toCell k f h K.unop)

end NUpleSimplicialSpace

end HigherCat
