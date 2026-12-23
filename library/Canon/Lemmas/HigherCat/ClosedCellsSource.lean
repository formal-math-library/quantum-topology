/-
Closed cells that come from the source of the map, and the values of homotopy coherent maps of
functors out of Segal's category on the closed cells that come from the value at `⟨0⟩`.
-/
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.Strictification

/-!
# Closed cells from the source

For a map `u : U ⟶ X` of (n+k)-uple simplicial spaces every cell of `U` of multi-index
`(1, …, 1, K)` gives a cell of `X` that is closed relative to `u`, with constant paths: its
image. This is natural for commuting squares. For a functor `A` out of Segal's category these
are the closed cells that come from `A⟨0⟩`; when the levels of `A⟨0⟩` are weakly contractible
they all lie in one path component, and the strict model of every homotopy coherent map sends
the closed cells from the value at `⟨0⟩` of its source into that component.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The cells of multi-index `(1, …, 1, K)` of an (n+k)-uple simplicial space, with `k` entries
`1`, as an n-uple simplicial space in `K`. -/
noncomputable def onesCells :
    (k : ℕ) → {n : ℕ} → NUpleSimplicialSpace.{u} (n + k) → NUpleSimplicialSpace.{u} n
  | 0, _, X => X
  | k + 1, _, X => onesCells k (X.curry _⦋1⦌)

/-- The map induced on the cells of multi-index `(1, …, 1, K)` by a map of (n+k)-uple
simplicial spaces. -/
noncomputable def onesCellsMap :
    (k : ℕ) → {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} (n + k)} → (X ⟶ Y) →
      (onesCells k X ⟶ onesCells k Y)
  | 0, _, _, _, f => f
  | k + 1, _, _, _, f => onesCellsMap k ((curryMap f).app (op ⦋1⦌))

/-- The level `K` of the cells of multi-index `(1, …, 1, K)` is the level `(1, …, 1, K)`. -/
noncomputable def onesCells.toCell :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) →
      (K : Fin n → SimplexCategory) →
      ((onesCells k X).obj (op K) ⟶ X.obj (op (loopIndex k K)))
  | 0, _, _, _ => 𝟙 _
  | k + 1, _, X, K => onesCells.toCell k (X.curry _⦋1⦌) K

/-- The level `(1, …, 1, K)`, as the level `K` of the cells of multi-index `(1, …, 1, K)`. -/
noncomputable def onesCells.ofCell :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) →
      (K : Fin n → SimplexCategory) →
      (X.obj (op (loopIndex k K)) ⟶ (onesCells k X).obj (op K))
  | 0, _, _, _ => 𝟙 _
  | k + 1, _, X, K => onesCells.ofCell k (X.curry _⦋1⦌) K

/-- Passing from the level `(1, …, 1, K)` to the cells and back is the identity. -/
theorem onesCells.ofCell_toCell :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory),
      onesCells.ofCell k X K ≫ onesCells.toCell k X K = 𝟙 _
  | 0, _, _, _ => Category.comp_id _
  | k + 1, _, X, K => onesCells.ofCell_toCell k (X.curry _⦋1⦌) K

/-- Passing from the cells to the level `(1, …, 1, K)` and back is the identity. -/
theorem onesCells.toCell_ofCell :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory),
      onesCells.toCell k X K ≫ onesCells.ofCell k X K = 𝟙 _
  | 0, _, _, _ => Category.comp_id _
  | k + 1, _, X, K => onesCells.toCell_ofCell k (X.curry _⦋1⦌) K

/-- The induced map on cells of multi-index `(1, …, 1, K)` is the component of the map at that
multi-index. -/
theorem onesCellsMap_app_toCell :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y)
      (K : Fin n → SimplexCategory),
      (onesCellsMap k f).app (op K) ≫ onesCells.toCell k Y K =
        onesCells.toCell k X K ≫ f.app (op (loopIndex k K))
  | 0, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, _, _, f, K => onesCellsMap_app_toCell k ((curryMap f).app (op ⦋1⦌)) K

/-- The levels of the cells of multi-index `(1, …, 1, K)` are weakly contractible when the
levels of the space are. -/
theorem isWeakEquivalence_toUnit_onesCells_obj :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)),
      (∀ M, IsWeakEquivalence (toUnit (X.obj M))) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, IsWeakEquivalence (toUnit ((onesCells k X).obj K))
  | 0, _, _, cX, K => cX K
  | k + 1, _, X, cX, K =>
      isWeakEquivalence_toUnit_onesCells_obj k (X.curry _⦋1⦌) (fun _ => cX _) K

/-- The closed cell given by a cell of the source: for a map `u : U ⟶ X` of (n+k)-uple
simplicial spaces, the map from the cells of `U` of multi-index `(1, …, 1, K)` to the cells of
`X` of dimension `k` that are closed relative to `u`, sending a cell of `U` to its image, with
its own faces and constant paths. -/
noncomputable def relLooping.ofSource :
    (k : ℕ) → {n : ℕ} → {U X : NUpleSimplicialSpace.{u} (n + k)} → (u : U ⟶ X) →
      (onesCells k U ⟶ relLooping k u)
  | 0, _, _, _, u => u
  | k + 1, _, _, _, u => relLooping.ofSource k (relUnit u)

/-- The cell under the closed cell given by a cell of the source is its image. -/
theorem relLooping.ofSource_app_toCell :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
      (K : Fin n → SimplexCategory),
      (relLooping.ofSource k u).app (op K) ≫ relLooping.toCell k u K =
        onesCells.toCell k U K ≫ u.app (op (loopIndex k K))
  | 0, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, U, X, u, K => by
      have h := relLooping.ofSource_app_toCell k (relUnit u) K
      have h' : (relUnit u).app (op (loopIndex k K)) ≫ hoPullback.fst _ _ =
          u.app (op (loopIndex (k + 1) K)) := by
        dsimp only [relUnit, hoPullbackFunctor.lift]
        exact hoPullback.lift_fst _
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ hoPullback.fst _ _) h).trans (Category.assoc _ _ _))).trans
        (congrArg (onesCells.toCell k (U.curry _⦋1⦌) K ≫ ·) h')

/-- The closed cells given by cells of the source are natural for commuting squares. -/
theorem relLooping.ofSource_comp_relLoopingMap :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X}
      {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u'),
      relLooping.ofSource k u ≫ relLoopingMap k a b h =
        onesCellsMap k a ≫ relLooping.ofSource k u'
  | 0, _, _, _, _, _, _, _, _, _, h => h
  | k + 1, _, _, _, _, _, _, _, a, b, h =>
      relLooping.ofSource_comp_relLoopingMap k ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
        (relUnit_comp_relHomMap a b h)

/-- The iterated identity arrow of an object `x`, as an object of the `k`-fold looping at `x`:
for `k = 0` it is `x`, for `k + 1` the iterated identity arrow of the identity arrow of `x`. -/
noncomputable def iteratedLooping.base :
    (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (x : X.Obj) →
      (iteratedLooping k X x).Obj
  | 0, _, _, x => x
  | k + 1, _, X, x => iteratedLooping.base k (X.homSpace x x) (X.idHom x)

/-- The map induced on iterated loopings carries the iterated identity arrow of the base
object to the iterated identity arrow of its image. -/
theorem objMap_iteratedLoopingMap_base :
    ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y) {x : X.Obj}
      {y : Y.Obj} (h : objMap f x = y),
      objMap (iteratedLoopingMap k f h) (iteratedLooping.base k X x) =
        iteratedLooping.base k Y y
  | 0, _, _, _, _, _, _, h => h
  | k + 1, _, _, _, f, _, _, h =>
      objMap_iteratedLoopingMap_base k (homSpaceMapOfEq f h h)
        (objMap_homSpaceMapOfEq_idHom f h)

/-- The degenerate cell of multi-index `(1, …, 1, 0, …, 0)` on an object `e`: for `k = 0` it
is `e`, for `k + 1` the degenerate cell on the identity arrow of `e`. -/
noncomputable def degenerateCell :
    (k : ℕ) → {n : ℕ} → (U : NUpleSimplicialSpace.{u} (n + k)) → U.Obj → (onesCells k U).Obj
  | 0, _, _, e => e
  | k + 1, _, U, e => degenerateCell k (U.curry _⦋1⦌) (U.idArrow e)

/-- The iterated identity arrow of the image of an object `e` of the source, as a closed
cell, is the closed cell given by the degenerate cell on `e`. -/
theorem objMap_loopToRel_base :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) (e : U.Obj),
      objMap (loopToRel k u e) (iteratedLooping.base k X (objMap u e)) =
        objMap (relLooping.ofSource k u) (degenerateCell k U e)
  | 0, _, _, _, _, _ => rfl
  | k + 1, _, U, _, u, e =>
      (congrArg (objMap (loopToRel k (relUnit u) (U.idArrow e)))
        (objMap_iteratedLoopingMap_base k (homSpaceToRelHom u e e)
          (objMap_homSpaceToRelHom_idHom u e))).trans
        (objMap_loopToRel_base k (relUnit u) (U.idArrow e))

end NUpleSimplicialSpace

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The closed cell of dimension `k` of a functor `A` out of Segal's category given by a cell
of `A⟨0⟩` of multi-index `(1, …, 1, K)`: its image in `A⟨1⟩`, with its own faces and constant
paths. For a symmetric monoidal `A` these are the iterated identities of the unit. -/
noncomputable def closedCells.ofZero (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    onesCells k (A.obj (0 : ℕ)) ⟶ closedCells k A :=
  relLooping.ofSource k (A.map (SegalGamma.unitHom (1 : ℕ)))

/-- The cell of `A⟨1⟩` under the closed cell given by a cell of `A⟨0⟩` is its image. -/
theorem closedCells.ofZero_app_toCell (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (K : Fin n → SimplexCategory) :
    (closedCells.ofZero k A).app (op K) ≫
        relLooping.toCell k (A.map (SegalGamma.unitHom (1 : ℕ))) K =
      onesCells.toCell k (A.obj (0 : ℕ)) K ≫
        (A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K)) :=
  relLooping.ofSource_app_toCell k _ K

/-- A map of functors out of Segal's category carries the closed cells given by cells of the
value at `⟨0⟩` to the closed cells given by their images. -/
theorem closedCells.ofZero_comp_closedCellsMap (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A') :
    closedCells.ofZero k A ≫ closedCellsMap k α =
      onesCellsMap k (α.app (0 : ℕ)) ≫ closedCells.ofZero k A' :=
  relLooping.ofSource_comp_relLoopingMap k _ _ _

/-- The iterated identity arrow of the image in `A⟨1⟩` of an object `e` of `A⟨0⟩`, as a closed
cell of `A`, is the closed cell given by the degenerate cell on `e`. -/
theorem closedCells.objMap_ofLoop_base (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj) :
    objMap (closedCells.ofLoop k A e)
        (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) =
      objMap (closedCells.ofZero k A) (degenerateCell k (A.obj (0 : ℕ)) e) :=
  objMap_loopToRel_base k _ e

/-- If the levels of `A⟨0⟩` are weakly contractible, any two closed cells of `A` given by cells
of `A⟨0⟩` lie in the same path component of the closed cells. -/
theorem closedCells.π₀_mk_ofZero_eq (k : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) (e e' : ((onesCells k (A.obj (0 : ℕ))).obj K) _⦋0⦌) :
    SSet.π₀.mk (((closedCells.ofZero k A).app K).app (op ⦋0⦌) e) =
      SSet.π₀.mk (((closedCells.ofZero k A).app K).app (op ⦋0⦌) e') := by
  have h := π₀_mk_eq_of_isWeakEquivalence_toUnit
    (isWeakEquivalence_toUnit_onesCells_obj k (A.obj (0 : ℕ)) cA K) e e'
  have h' := congrArg (SSet.mapπ₀ ((closedCells.ofZero k A).app K)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'

/-- The levels of the value at `⟨0⟩` of the resolution of `A` are weakly contractible when the
levels of `A⟨0⟩` are. -/
theorem symmMonoidalFun.isWeakEquivalence_toUnit_resolution_obj_zero_obj
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (M : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((symmMonoidalFun.resolution A).obj (0 : ℕ)).obj M)) := by
  have h₁ := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A (0 : ℕ) M
  have h₂ : ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)).app M ≫
      toUnit (((symmMonoidalFun.resolution A).obj (0 : ℕ)).obj M) =
      toUnit ((A.obj (0 : ℕ)).obj M) := toUnit_unique _ _
  have h₃ : IsWeakEquivalence (((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)).app M ≫
      toUnit (((symmMonoidalFun.resolution A).obj (0 : ℕ)).obj M)) := h₂ ▸ cA M
  exact h₁.of_comp_left h₃

/-- The strict model of a homotopy coherent map `Z` from `F` to `A` sends every closed cell of
`F` given by a cell of `F⟨0⟩` into the path component of the images, in the resolution of `A`,
of the closed cells of `A` given by cells of `A⟨0⟩`, when the levels of `A⟨0⟩` are weakly
contractible: every `Z` takes the iterated identities of the unit to the iterated identities
of the unit. -/
theorem symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (Z : (symmMonoidalFun F A).Obj)
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) (e : ((onesCells k (F.obj (0 : ℕ))).obj K) _⦋0⦌)
    (e' : ((onesCells k (A.obj (0 : ℕ))).obj K) _⦋0⦌) :
    SSet.π₀.mk (((closedCellsMap k (symmMonoidalFun.strictify Z)).app K).app (op ⦋0⦌)
        (((closedCells.ofZero k F).app K).app (op ⦋0⦌) e)) =
      SSet.π₀.mk (((closedCellsMap k (symmMonoidalFun.resolutionUnit A)).app K).app (op ⦋0⦌)
        (((closedCells.ofZero k A).app K).app (op ⦋0⦌) e')) := by
  have h₁ := congrArg (fun t => (t.app K).app (op ⦋0⦌) e)
    (closedCells.ofZero_comp_closedCellsMap k (symmMonoidalFun.strictify Z))
  have h₂ := congrArg (fun t => (t.app K).app (op ⦋0⦌) e')
    (closedCells.ofZero_comp_closedCellsMap k (symmMonoidalFun.resolutionUnit A))
  refine (congrArg SSet.π₀.mk h₁).trans (Eq.trans ?_ (congrArg SSet.π₀.mk h₂).symm)
  exact closedCells.π₀_mk_ofZero_eq k (symmMonoidalFun.resolution A)
    (symmMonoidalFun.isWeakEquivalence_toUnit_resolution_obj_zero_obj A cA) K _ _

/-- The strict model of a homotopy coherent map `Z` from `F` to `A` sends every closed cell of
`F` given by an object of the cells of `F⟨0⟩` into the path component of the iterated identity
arrow of the image in `A⟨1⟩` of any object of `A⟨0⟩`, when the levels of `A⟨0⟩` are weakly
contractible. -/
theorem symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero_eq_ofLoop_base (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (Z : (symmMonoidalFun F A).Obj)
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (onesCells k (F.obj (0 : ℕ))).Obj) (a : (A.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.strictify Z))
        (objMap (closedCells.ofZero k F) e)) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A))
        (objMap (closedCells.ofLoop k A a)
          (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A a (1 : ℕ))))) := by
  rw [closedCells.objMap_ofLoop_base k A a]
  exact symmMonoidalFun.π₀_mk_closedCellsMap_strictify_ofZero k Z cA (op (zeroIndex n)) e
    (degenerateCell k (A.obj (0 : ℕ)) a)

end HigherCat
