/-
Images of grids of double loops under maps of simplices.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.GridComparisons

/-!
# Images of grids

Maps of grids compose, the columns and cells of an image are those at the image indices, and the
comparison along an object at an image is the comparison at the image triangle and row, natural
in the grid.

* `HigherFusion.gridMap_comp_gridMap`: maps of grids compose.
* `HigherFusion.horizontalIsoAt_map_gridMap`: comparisons along the object at an image.
* `HigherFusion.horizontalIsoAt_naturality`: these comparisons are natural.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B]

/-- Equal maps induce equal maps on chains. -/
theorem endChainsPush_congr {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} {g g' : Y ⟶ Y'} (e : g = g')
    {y : Y.Obj} {y' : Y'.Obj} (h : objMap g y = y') (h' : objMap g' y = y')
    (a : SimplexCategory) : endChainsPush g h a = endChainsPush g' h' a := by
  subst e
  rfl

/-- Maps of grids compose. -/
theorem gridMap_comp_gridMap {a a' a'' b b' b'' : SimplexCategory} (φ : a' ⟶ a) (φ' : a'' ⟶ a')
    (ψ : b' ⟶ b) (ψ' : b'' ⟶ b') :
    gridMap X x φ ψ ≫ gridMap X x φ' ψ' = gridMap X x (φ' ≫ φ) (ψ' ≫ ψ) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ endChainsMap (idChain X x a'') ψ')
      (endChainsMap_comp_endChainsPush (endChainsMap x φ') _ ψ)))).trans ?_
  refine (congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg₂ (· ≫ ·) ((endChainsPush_comp _ _ _ _ b).trans
    (endChainsPush_congr ((endChains X x).map_comp φ.op φ'.op).symm _ _ b))
      ((endChains _ _).map_comp ψ.op ψ'.op).symm

/-- The image of an image of a grid. -/
theorem map_gridMap_obj_map_gridMap {a a' a'' b b' b'' : SimplexCategory} (φ : a' ⟶ a)
    (φ' : a'' ⟶ a') (ψ : b' ⟶ b) (ψ' : b'' ⟶ b') {φ'' : a'' ⟶ a} {ψ'' : b'' ⟶ b}
    (hφ : φ' ≫ φ = φ'') (hψ : ψ' ≫ ψ = ψ'') (T : hoCat (gridSpace X x a b)) :
    (hoCat.map (gridMap X x φ' ψ')).obj ((hoCat.map (gridMap X x φ ψ)).obj T) =
      (hoCat.map (gridMap X x φ'' ψ'')).obj T := by
  subst hφ hψ
  rw [← Functor.comp_obj, ← hoCat.map_comp, gridMap_comp_gridMap]

/-- A column of an image is the image of a column. -/
theorem map_gridColumn_obj_map_gridMap {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b)
    {f : ⦋1⦌ ⟶ a'} {c : ⦋1⦌ ⟶ a} (hc : f ≫ φ = c) (T : hoCat (gridSpace X x a b)) :
    (hoCat.map (gridColumn X x f)).obj ((hoCat.map (gridMap X x φ ψ)).obj T) =
      (hoCat.map (endChainsMap (X.idHom x) ψ)).obj ((hoCat.map (gridColumn X x c)).obj T) := by
  subst hc
  rw [← Functor.comp_obj, ← hoCat.map_comp, gridMap_comp_gridColumn, hoCat.map_comp,
    Functor.comp_obj]

/-- The value at a cell of an image is the value at the image cell. -/
theorem cellFunctor_obj_map_gridMap
    (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
    {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ b'}
    {c : ⦋1⦌ ⟶ a} {d : ⦋1⦌ ⟶ b} (hc : f ≫ φ = c) (hd : g ≫ ψ = d)
    (T : hoCat (gridSpace X x a b)) :
    (cellFunctor X x G f g).obj ((hoCat.map (gridMap X x φ ψ)).obj T) =
      (cellFunctor X x G c d).obj T := by
  subst hc hd
  have h := congrArg (fun m => (hoCat.map m).obj T)
    (show gridColumn X x (f ≫ φ) ≫ chainEdge (X.idHom x) (g ≫ ψ) =
        gridMap X x φ ψ ≫ gridColumn X x f ≫ chainEdge (X.idHom x) g by
      rw [← Category.assoc (gridMap X x φ ψ), gridMap_comp_gridColumn, Category.assoc,
        endChainsMap_comp_chainEdge])
  simp only [hoCat.map_comp] at h
  exact (congrArg G.obj h).symm

variable [MonoidalCategory B] {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}
  (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))

/-- The comparison along the object read at the image of the grid in the triangle and the row. -/
theorem horizontalIsoAt_hom {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (gridSpace X x a b)) {S : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)}
    (hS : (hoCat.map (gridMap X x φ g)).obj T = S)
    (ea : (cellFunctor X x G p g).obj T =
      (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).obj S)
    (eb : (cellFunctor X x G q g).obj T =
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).obj S)
    (er : (cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).obj S =
      (cellFunctor X x G r g).obj T) :
    (horizontalIsoAt X x G η φ g hp hq hr T).hom =
      (eqToHom ea ⊗ₘ eqToHom eb) ≫ η.hom.app S ≫ eqToHom er := by
  subst hS
  simp [horizontalIsoAt, cellCompIso]

/-- The comparison along the object at an image is that at the image triangle and row. -/
theorem horizontalIsoAt_map_gridMap {a a' b b' : SimplexCategory} (ψ : a' ⟶ a) (χ : b' ⟶ b)
    (φ : ⦋2⦌ ⟶ a') (g : ⦋1⦌ ⟶ b') {p q r : ⦋1⦌ ⟶ a'} {p' q' r' : ⦋1⦌ ⟶ a}
    {φ' : ⦋2⦌ ⟶ a} {g' : ⦋1⦌ ⟶ b} (hφ : φ ≫ ψ = φ') (hg : g ≫ χ = g')
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (hp' : SimplexCategory.δ (2 : Fin 3) ≫ φ' = p') (hq' : SimplexCategory.δ (0 : Fin 3) ≫ φ' = q')
    (hr' : SimplexCategory.δ (1 : Fin 3) ≫ φ' = r') (T : hoCat (gridSpace X x a b))
    (ea : (cellFunctor X x G p g).obj ((hoCat.map (gridMap X x ψ χ)).obj T) =
      (cellFunctor X x G p' g').obj T)
    (eb : (cellFunctor X x G q g).obj ((hoCat.map (gridMap X x ψ χ)).obj T) =
      (cellFunctor X x G q' g').obj T)
    (er : (cellFunctor X x G r' g').obj T =
      (cellFunctor X x G r g).obj ((hoCat.map (gridMap X x ψ χ)).obj T)) :
    (horizontalIsoAt X x G η φ g hp hq hr ((hoCat.map (gridMap X x ψ χ)).obj T)).hom =
      (eqToHom ea ⊗ₘ eqToHom eb) ≫ (horizontalIsoAt X x G η φ' g' hp' hq' hr' T).hom ≫
        eqToHom er := by
  have k : ∀ {f : ⦋1⦌ ⟶ ⦋2⦌} {c : ⦋1⦌ ⟶ a}, f ≫ φ' = c →
      (cellFunctor X x G c g').obj T = (cellFunctor X x G f (𝟙 ⦋1⦌)).obj
        ((hoCat.map (gridMap X x φ' g')).obj T) := fun h =>
    (cellFunctor_obj_map_gridMap G φ' g' h (Category.id_comp g') T).symm
  rw [horizontalIsoAt_hom η φ g hp hq hr _ (map_gridMap_obj_map_gridMap ψ φ χ g hφ hg T)
      (ea.trans (k hp')) (eb.trans (k hq')) ((k hr').symm.trans er),
    horizontalIsoAt_hom η φ' g' hp' hq' hr' T rfl (k hp') (k hq') (k hr').symm]
  simp [tensorHom_comp_tensorHom_assoc]

/-- The comparisons along the object are natural. -/
theorem horizontalIsoAt_naturality {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    {T T' : hoCat (gridSpace X x a b)} (f : T ⟶ T') :
    ((cellFunctor X x G p g).map f ⊗ₘ (cellFunctor X x G q g).map f) ≫
        (horizontalIsoAt X x G η φ g hp hq hr T').hom =
      (horizontalIsoAt X x G η φ g hp hq hr T).hom ≫ (cellFunctor X x G r g).map f := by
  subst hp hq hr
  have k : ∀ h : ⦋1⦌ ⟶ ⦋2⦌, cellFunctor X x G (h ≫ φ) g =
      hoCat.map (gridMap X x φ g) ⋙ cellFunctor X x G h (𝟙 ⦋1⦌) := fun h => by
    rw [cellFunctor, cellFunctor, edgeFunctor, edgeFunctor]
    simp only [← Functor.assoc, ← hoCat.map_comp]
    rw [← Category.assoc (gridMap X x φ g), gridMap_comp_gridColumn, Category.assoc,
      endChainsMap_comp_chainEdge, Category.id_comp]
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc,
    Iso.app_hom]
  rw [tensorHom_comp_tensorHom_assoc, Functor.congr_hom (k _) f, Functor.congr_hom (k _) f,
    Functor.congr_hom (k _) f]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp, Functor.comp_map]
  rw [← tensorHom_comp_tensorHom_assoc]
  exact congrArg (_ ≫ ·) ((reassoc_of% (η.hom.naturality ((hoCat.map (gridMap X x φ g)).map f))) _)

end HigherFusion

end
