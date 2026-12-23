/-
Paths of closed cells on given paths of cells, and the action of loops on the value of the
functor that is constant at the unit.
-/
import Canon.HigherCat.LoopAction
import Canon.HigherCat.TrivialTheory
import Canon.Lemmas.HigherCat.ClosedCellsLift
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.HigherCat.UnitCell

/-!
# Loops of closed cells and the trivial action

A map of a simplicial set into a level of cells whose faces are those of its image in the unit
part lifts to a map into the closed cells, with constant paths: in particular a path of closed
manifolds is a path of closed cells.

The functor from `F` to `A` that is constant at the unit `e` factors through the point, whose
closed cells form a space with one simplex in each dimension. So it has the iterated identity of
`e` as value at every closed cell, and every loop acts on this value by the identity.

## Main results

* `HigherCat.closedCells.exists_path`: paths of cells with unit faces lift to paths of closed
  cells.
* `HigherCat.symmMonoidalFun.isEquivalentObj_closedCellsMap_strictify_unitObj`: the value of the
  functor that is constant at the unit.
* `HigherCat.symmMonoidalFun.sendsLoopsTo_unitObj`: loops act on it trivially.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- The arrows with ends in the source have terminal levels when the source and the target
have. -/
theorem nonempty_isTerminal_relHom_obj {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X)
    (hU : ∀ M, Nonempty (IsTerminal (U.obj M))) (hX : ∀ M, Nonempty (IsTerminal (X.obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Nonempty (IsTerminal ((relHom u).obj K)) := by
  obtain ⟨h1⟩ := hX (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  obtain ⟨h0⟩ := hX (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  obtain ⟨g0⟩ := hU (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  exact ⟨hoPullback.isTerminal _ _ h1 (isTerminalTensor g0 g0) (isTerminalTensor h0 h0)⟩

/-- The closed cells have terminal levels when the source and the target have. -/
theorem nonempty_isTerminal_relLooping_obj :
    ∀ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X),
      (∀ M, Nonempty (IsTerminal (U.obj M))) → (∀ M, Nonempty (IsTerminal (X.obj M))) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, Nonempty (IsTerminal ((relLooping k u).obj K))
  | 0, _, _, _, _, _, hX, K => hX K
  | k + 1, _, _, _, u, hU, hX, K =>
    nonempty_isTerminal_relLooping_obj k (relUnit u) (fun _ => hU _)
      (nonempty_isTerminal_relHom_obj u hU hX) K

/-- A map of multisimplicial spaces carries the degenerate cell on an object to the degenerate
cell on its image. -/
theorem objMap_onesCellsMap_degenerateCell :
    ∀ (k : ℕ) {n : ℕ} {U V : NUpleSimplicialSpace.{u} (n + k)} (f : U ⟶ V) (e : U.Obj),
      objMap (onesCellsMap k f) (degenerateCell k U e) = degenerateCell k V (objMap f e)
  | 0, _, _, _, _, _ => rfl
  | k + 1, _, U, V, f, e =>
    (objMap_onesCellsMap_degenerateCell k ((curryMap f).app (op ⦋1⦌)) (U.idArrow e)).trans
      (congrArg (degenerateCell k (V.curry _⦋1⦌)) (objMap_idArrow f e))

/-- Equivalence of objects is symmetric. -/
theorem isEquivalentObj_symm : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n} {x y : X.Obj},
    IsEquivalentObj X x y → IsEquivalentObj X y x
  | 0, _, _, _, h => h.symm
  | _ + 1, _, _, _, ⟨u, v, h, h'⟩ => ⟨v, u, h', h⟩

end NUpleSimplicialSpace

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Equivalent objects of an (n+1)-uple simplicial space are isomorphic in its homotopy
category. -/
theorem hoCat.nonempty_iso_of_isEquivalentObj {X : NUpleSimplicialSpace.{u} (n + 1)}
    {x y : X.Obj} (h : IsEquivalentObj X x y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  obtain ⟨_, _, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  refine ⟨⟨hoCat.homMk (objMap (X.compFirst x y x) t),
    hoCat.homMk (objMap (X.compSecond x y x) t), ?_, ?_⟩⟩
  · rw [hoCat.homMk_comp, hoCat.homMk_congr h3, hoCat.homMk_idHom]
  · rw [hoCat.homMk_congr (h2.trans h1'.symm), hoCat.homMk_congr (h1.trans h2'.symm),
      hoCat.homMk_comp, hoCat.homMk_congr h3', hoCat.homMk_idHom]

/-- A map into a space with terminal levels sends every endomorphism given by an arrow to the
identity of the homotopy category. -/
theorem hoCat.map_map_homMk_eq_id {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (hY : ∀ M, Nonempty (IsTerminal (Y.obj M))) {x : X.Obj} (a : (X.homSpace x x).Obj) :
    (hoCat.map f).map (hoCat.homMk a) = 𝟙 _ := by
  obtain ⟨h⟩ := nonempty_isTerminal_homSpace_obj Y hY (objMap f x) (objMap f x) (op (zeroIndex n))
  have := subsingleton_vertices_of_isTerminal h
  rw [hoCat.map_map_homMk, Subsingleton.elim (objMap (homSpaceMap f x x) a) (Y.idHom (objMap f x))]
  exact hoCat.homMk_idHom _

/-- The levels of the closed cells of the point are terminal. -/
theorem closedCells.nonempty_isTerminal_pointGamma_obj (k : ℕ)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((closedCells k (pointGamma.{u} (n + k))).obj K)) :=
  nonempty_isTerminal_relLooping_obj k _ (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)
    (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) K

/-- A map of functors out of `Γ` carries the iterated identity of the image of `e`, as a closed
cell, to that of the image of `e`. -/
theorem closedCellsMap_objMap_ofLoop_base (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A') (e : (A.obj (0 : ℕ)).Obj) :
    objMap (closedCellsMap k α) (objMap (closedCells.ofLoop k A e)
        (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))) =
      objMap (closedCells.ofLoop k A' (objMap (α.app (0 : ℕ)) e))
        (iteratedLooping.base k (A'.obj (1 : ℕ))
          (gammaBase A' (objMap (α.app (0 : ℕ)) e) (1 : ℕ))) := by
  rw [closedCells.objMap_ofLoop_base, closedCells.objMap_ofLoop_base]
  exact (congrArg (fun t => objMap t (degenerateCell k (A.obj (0 : ℕ)) e))
    (closedCells.ofZero_comp_closedCellsMap k α)).trans
    (congrArg (objMap (closedCells.ofZero k A'))
      (objMap_onesCellsMap_degenerateCell k (α.app (0 : ℕ)) e))

namespace symmMonoidalFun

/-- The closed cells see the functor constant at the unit as a map through those of the point. -/
theorem closedCellsMap_strictify_unitObj (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (e : (A.obj (0 : ℕ)).Obj) :
    closedCellsMap k (strictify (unitObj F A e)) =
      closedCellsMap k (toPointGamma F) ≫
        closedCellsMap k (unitTransFrom (pointGamma (n + k)) A e) ≫
          closedCellsMap k (resolutionUnit A) := by
  rw [← closedCellsMap_comp, ← closedCellsMap_comp, ← Category.assoc, comp_unitTransFrom]
  exact congrArg (closedCellsMap k) (strictify_ofNatTrans _)

/-- The functor constant at the unit `e` sends every closed cell to the iterated identity of
`e`. -/
theorem objMap_closedCellsMap_strictify_unitObj (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (e : (A.obj (0 : ℕ)).Obj)
    (c : (closedCells k F).Obj) :
    objMap (closedCellsMap k (strictify (unitObj F A e))) c =
      objMap (closedCellsMap k (resolutionUnit A)) (objMap (closedCells.ofLoop k A e)
        (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))) := by
  rw [closedCellsMap_strictify_unitObj]
  obtain ⟨h⟩ := closedCells.nonempty_isTerminal_pointGamma_obj.{u} k (op (zeroIndex n))
  have := subsingleton_vertices_of_isTerminal h
  let e₀ : ((pointGamma.{u} (n + k)).obj (0 : ℕ)).Obj := SSet.yonedaEquiv (𝟙 Δ[0])
  have hc : objMap (closedCellsMap k (toPointGamma F)) c =
      objMap (closedCells.ofLoop k (pointGamma (n + k)) e₀)
        (iteratedLooping.base k _ (gammaBase (pointGamma (n + k)) e₀ (1 : ℕ))) :=
    Subsingleton.elim _ _
  have he : objMap ((unitTransFrom (pointGamma (n + k)) A e).app (0 : ℕ)) e₀ = e :=
    (unitTransFrom_app_app (pointGamma (n + k)) A e (0 : ℕ) _ e₀).trans (unitCell_zero A e)
  refine (congrArg (fun x => objMap (closedCellsMap k (resolutionUnit A))
    (objMap (closedCellsMap k (unitTransFrom (pointGamma (n + k)) A e)) x)) hc).trans ?_
  rw [closedCellsMap_objMap_ofLoop_base]
  congr 1
  rw [he]

/-- A loop equivalent to the iterated identity of `e` is the value of the functor constant at
`e` at every closed cell. -/
theorem isEquivalentObj_closedCellsMap_strictify_unitObj (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (e : (A.obj (0 : ℕ)).Obj)
    (c : (closedCells k F).Obj) {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hℓ : IsEquivalentObj _ (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ) :
    IsClosedValue k (unitObj F A e) c (objMap (closedCells.ofLoop k A e) ℓ) := by
  unfold IsClosedValue
  rw [objMap_closedCellsMap_strictify_unitObj]
  exact isEquivalentObj_objMap _ (isEquivalentObj_objMap _ hℓ)

/-- The functor constant at the unit sends the morphism of every path of closed cells at a
closed cell to the identity. -/
theorem map_homOfPath_unitObj (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (e : (A.obj (0 : ℕ)).Obj)
    {c : (closedCells k F).Obj} (q : Δ[1] ⟶ (closedCells k F).zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const ((closedCells k F).objZero c))
    (h₁ : intervalVertex 1 ≫ q = SSet.const ((closedCells k F).objZero c)) :
    (hoCat.map (closedCellsMap k (strictify (unitObj F A e)))).map
      (hoCat.homOfPath q h₀ h₁) = 𝟙 _ := by
  rw [Functor.congr_hom ((congrArg hoCat.map (closedCellsMap_strictify_unitObj k e)).trans
    (hoCat.map_comp _ _))]
  unfold hoCat.homOfPath
  simp only [Functor.comp_map]
  rw [hoCat.map_map_homMk_eq_id _ (closedCells.nonempty_isTerminal_pointGamma_obj k)]
  simp

/-- On the value of the functor constant at the unit every loop acts by the identity: any
arrows of the value with the class of the identity give the action. -/
theorem sendsLoopsTo_unitObj (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (e : (A.obj (0 : ℕ)).Obj)
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k F (zeroIndex 1) p)
    {ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    (hℓ : IsEquivalentObj _ (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) ℓ)
    {G : Type*} {loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop}
    {act : G → ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj}
    (hact : ∀ g, hoCat.homMk (act g) = 𝟙 _) :
    SendsLoopsTo k (unitObj F A e) p e ℓ loop act := by
  refine ⟨hp, ?_⟩
  obtain ⟨θ⟩ := hoCat.nonempty_iso_of_isEquivalentObj (X := closedCells k (resolution A))
    (isEquivalentObj_closedCellsMap_strictify_unitObj k e (closedCells.ofCell k F _ p hp) hℓ)
  refine ⟨θ, fun g q h₀ h₁ _ => ?_⟩
  have hr : (hoCat.map (loopComparison k A e)).map (hoCat.homMk (act g)) = 𝟙 _ :=
    (congrArg _ (hact g)).trans ((hoCat.map (loopComparison k A e)).map_id _)
  refine (congrArg (· ≫ θ.hom) (map_homOfPath_unitObj k e q h₀ h₁)).trans ?_
  exact (Category.id_comp _).trans
    ((congrArg (θ.hom ≫ ·) hr).trans (Category.comp_id _)).symm

end symmMonoidalFun

/-- A path of cells of `F⟨1⟩` with unit faces lifts to a path of closed cells; over a vertex
where the path is the degenerate image of `p` the lift is the object `ofCell p`. -/
theorem closedCells.exists_path (k : ℕ) {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    {K : Fin n → SimplexCategory} (hK : K = zeroIndex n)
    (γ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex k K)))
    (hγ : ∀ (L : Fin (n + k) → SimplexCategory) (φ : L ⟶ loopIndex k K) (i : Fin (n + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        γ ≫ (F.obj (1 : ℕ)).map φ.op =
          ((γ ≫ (F.map (SegalGamma.zeroHom (1 : ℕ))).app (op (loopIndex k K))) ≫
            (F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))) ≫
            (F.obj (1 : ℕ)).map φ.op)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex n)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces k F (zeroIndex n) p)
    (hends : ∀ i : Fin 2, intervalVertex i ≫ γ = SSet.const (((F.obj (1 : ℕ)).map
      (eqToHom (congrArg (fun L => op (loopIndex k L)) hK.symm))).app (op ⦋0⦌) p)) :
    ∃ q : Δ[1] ⟶ (closedCells k F).obj (op K), q ≫ closedCells.toCell k F K = γ ∧
      ∀ i : Fin 2, intervalVertex i ≫ q = SSet.const (((closedCells k F).map
        (eqToHom (congrArg op hK.symm))).app (op ⦋0⦌) (closedCells.ofCell k F _ p hp)) := by
  subst hK
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id] at hends ⊢
  obtain ⟨q, hq₁, hq₂⟩ := relLooping.exists_lift k (F.map (SegalGamma.unitHom (1 : ℕ)))
    (zeroIndex n) γ _ hγ
  refine ⟨q, hq₁, fun i => SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  have hv : γ.app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex i)) = p := by
    rw [← SSet.yonedaEquiv_comp, hends i]
    simp only [NatTrans.id_app, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    rfl
  refine (hq₂ (SSet.yonedaEquiv (intervalVertex i)) p (closedCells.unitCell F _ p) hv
    (congrArg (((F.map (SegalGamma.zeroHom (1 : ℕ))).app _).app _) hv) hp).trans ?_
  refine (closedCells.ofCell_eq_ofParallel k F _ p hp).symm.trans ?_
  simp only [NatTrans.id_app, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  rfl

end HigherCat
