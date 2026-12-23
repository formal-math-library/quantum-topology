/-
Pulling back comparisons with categories of double loops along maps.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPullback
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# Loop comparisons along maps

A map `g` of multiple simplicial spaces that carries `x` to `x'` carries grids of endomorphisms
of the identity of `x` to grids at `x'`, compatibly with cells and structure maps. If it induces
an equivalence between the homotopy categories of endomorphisms of the identities, comparisons of
`x'` with a braided category give comparisons of `x` with the same braided category.

* `HigherFusion.gridPush`, `HigherFusion.loopMap`: the maps on grids and on double loops.
* `HigherFusion.GridComparisons.pullback`: the comparisons along the map.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

universe u v w

noncomputable section

namespace HigherFusion

variable {n : ℕ}

section Chains

variable {Y Y' : NUpleSimplicialSpace.{u} (n + 1)} (g : Y ⟶ Y') {y : Y.Obj} {y' : Y'.Obj}
  (h : objMap g y = y')

/-- The chain of identities goes to the chain of identities. -/
theorem objMap_endChainsPush_idChain (a : SimplexCategory) :
    objMap (endChainsPush g h a) (idChain Y y a) = idChain Y' y' a := by
  subst h
  unfold idChain
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _)
    ((endChainsPush g rfl a).app (op (zeroIndex n)))).symm.trans ?_
  congr 1
  dsimp only [endChainsPush, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · rw [Category.assoc, ← NatTrans.comp_app, curryMap_naturality, NatTrans.comp_app,
      ← Category.assoc, ← NatTrans.comp_app, objPoint_comp_curryMap]
  · exact Category.comp_id _

end Chains

section Grids

variable {X X' : NUpleSimplicialSpace.{u} (n + 3)} (g : X ⟶ X') {x : X.Obj} {x' : X'.Obj}
  (h : objMap g x = x')

/-- The map induced on grids of endomorphisms of the identity by a map that carries `x` to
`x'`. -/
def gridPush (a b : SimplexCategory) : gridSpace X x a b ⟶ gridSpace X' x' a b :=
  endChainsPush (endChainsPush g h a) (objMap_endChainsPush_idChain g h a) b

/-- The map induced on endomorphisms of the identity by a map that carries `x` to `x'`. -/
abbrev loopMap : (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) ⟶
    (X'.homSpace x' x').homSpace (X'.idHom x') (X'.idHom x') :=
  homSpaceMapOfEq (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h)
    (objMap_homSpaceMapOfEq_idHom g h)

/-- The columns of the image of a grid are the images of its columns. -/
theorem gridColumn_comp_endChainsPush {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    gridColumn X x f ≫ endChainsPush (homSpaceMapOfEq g h h)
        (objMap_homSpaceMapOfEq_idHom g h) b =
      gridPush g h a b ≫ gridColumn X' x' f := by
  refine (endChainsPush_comp _ _ _ _ b).trans (Eq.trans ?_ (endChainsPush_comp _ _ _ _ b).symm)
  exact endChainsPush_congr (chainEdge_comp_homSpaceMapOfEq g h f) _ _ b

/-- The maps induced on grids commute with the structure maps. -/
theorem gridMap_comp_gridPush {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    gridMap X x φ ψ ≫ gridPush g h a' b' = gridPush g h a b ≫ gridMap X' x' φ ψ := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·)
    (endChainsMap_comp_endChainsPush (endChainsPush g h a') _ ψ)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ endChainsMap (idChain X' x' a') ψ) ?_
  refine (endChainsPush_comp _ _ _ _ b).trans (Eq.trans ?_ (endChainsPush_comp _ _ _ _ b).symm)
  exact endChainsPush_congr (endChainsMap_comp_endChainsPush g h φ) _ _ b

variable {B : Type w} [Category.{v} B]
  (G : hoCat ((X'.homSpace x' x').homSpace (X'.idHom x') (X'.idHom x')) ⥤ B)

/-- The value of a pulled back functor at a cell of a grid is the value at that cell of the
image of the grid. -/
theorem cellFunctor_push {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (d : ⦋1⦌ ⟶ b) :
    cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) f d =
      hoCat.map (gridPush g h a b) ⋙ cellFunctor X' x' G f d := by
  rw [cellFunctor, cellFunctor, edgeFunctor_push, ← Functor.assoc, ← Functor.assoc,
    ← hoCat.map_comp, ← hoCat.map_comp, gridColumn_comp_endChainsPush]

/-- The value of a pulled back functor at a cell, on objects. -/
theorem cellFunctor_push_obj {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (d : ⦋1⦌ ⟶ b)
    (T : hoCat (gridSpace X x a b)) :
    (cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) f d).obj T =
      (cellFunctor X' x' G f d).obj ((hoCat.map (gridPush g h a b)).obj T) :=
  obj_eq_of_eq_comp (cellFunctor_push g h G f d) T

/-- The structure maps of grids commute with the maps induced on homotopy categories. -/
theorem push_obj_map_gridMap {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b)
    (T : hoCat (gridSpace X x a b)) :
    (hoCat.map (gridPush g h a' b')).obj ((hoCat.map (gridMap X x φ ψ)).obj T) =
      (hoCat.map (gridMap X' x' φ ψ)).obj ((hoCat.map (gridPush g h a b)).obj T) := by
  have := congrArg (fun m => (hoCat.map m).obj T) (gridMap_comp_gridPush g h φ ψ)
  simpa only [hoCat.map_comp, Functor.comp_obj] using this

/-- The image of a column of a grid is the column of the image. -/
theorem push_obj_map_gridColumn {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (gridSpace X x a b)) :
    (hoCat.map (endChainsPush (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h) b)).obj
        ((hoCat.map (gridColumn X x f)).obj T) =
      (hoCat.map (gridColumn X' x' f)).obj ((hoCat.map (gridPush g h a b)).obj T) := by
  have := congrArg (fun m => (hoCat.map m).obj T) (gridColumn_comp_endChainsPush g h f)
  simpa only [hoCat.map_comp, Functor.comp_obj] using this

variable [MonoidalCategory B]

/-- The comparison of composition along `x` of the pulled back functor, at equal objects the
comparison of composition along `x'`. -/
def pullbackHorizontalIso
    (η : (cellFunctor X' x' G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X' x' G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X' x' G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)) :
    (cellFunctor X x (hoCat.map (loopMap g h) ⋙ G)
        (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x (hoCat.map (loopMap g h) ⋙ G)
          (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x (hoCat.map (loopMap g h) ⋙ G)
        (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) :=
  conjTensorIso (hoCat.map (gridPush g h ⦋2⦌ ⦋1⦌)) (cellFunctor_push g h G _ _)
    (cellFunctor_push g h G _ _) (cellFunctor_push g h G _ _) η

/-- The pulled back comparison along a triangle and a row of a grid is the comparison at those
of the image. -/
theorem horizontalIsoAt_pullbackHorizontalIso_hom
    (η : (cellFunctor X' x' G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X' x' G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X' x' G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (d : ⦋1⦌ ⟶ b) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (gridSpace X x a b)) :
    (horizontalIsoAt X x _ (pullbackHorizontalIso g h G η) φ d hp hq hr T).hom =
      (eqToHom (cellFunctor_push_obj g h G p d T) ⊗ₘ
          eqToHom (cellFunctor_push_obj g h G q d T)) ≫
        (horizontalIsoAt X' x' G η φ d hp hq hr
          ((hoCat.map (gridPush g h a b)).obj T)).hom ≫
          eqToHom (cellFunctor_push_obj g h G r d T).symm :=
  conjTensorIso_conj_hom _ _ _ _ η (push_obj_map_gridMap g h φ d T) _ _ _ _ _ _
    (cellFunctor_push_obj g h G p d T)
    (cellFunctor_push_obj g h G q d T)
    (cellFunctor_push_obj g h G r d T)

/-- The comparison of composites of `x'` read at the images of equal columns. -/
theorem compositeIsoAt_pullbackTensorIso_gridColumn_hom
    (τ : (edgeFunctor (X'.homSpace x' x') (X'.idHom x') G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor (X'.homSpace x' x') (X'.idHom x') G (SimplexCategory.δ (2 : Fin 3))) ⋙
          tensor B ≅
      edgeFunctor (X'.homSpace x' x') (X'.idHom x') G (SimplexCategory.δ (1 : Fin 3)))
    {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (φ : ⦋2⦌ ⟶ b) {p q r : ⦋1⦌ ⟶ b}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (gridSpace X x a b)) :
    (compositeIsoAt (X.homSpace x x) (X.idHom x) _
        (pullbackTensorIso (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h) G τ) φ
        hp hq hr ((hoCat.map (gridColumn X x f)).obj T)).hom =
      (eqToHom (cellFunctor_push_obj g h G f p T) ⊗ₘ
          eqToHom (cellFunctor_push_obj g h G f q T)) ≫
        (compositeIsoAt (X'.homSpace x' x') (X'.idHom x') G τ φ hp hq hr
          ((hoCat.map (gridColumn X' x' f)).obj ((hoCat.map (gridPush g h a b)).obj T))).hom ≫
          eqToHom (cellFunctor_push_obj g h G f r T).symm :=
  conjTensorIso_conj_hom _ _ _ _ τ
    ((push_obj_map_endChainsMap (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h) φ
      _).trans
      (congrArg (hoCat.map (endChainsMap (X'.idHom x') φ)).obj (push_obj_map_gridColumn g h f T)))
    _ _ _ _ _ _
    (cellFunctor_push_obj g h G f p T)
    (cellFunctor_push_obj g h G f q T)
    (cellFunctor_push_obj g h G f r T)

/-- An interchange law, read at equal objects. -/
theorem interchange_conj [BraidedCategory B] {a b c d u w m n r a' b' c' d' u' w' m' n' r' : B}
    (pa : a = a') (pb : b = b') (pc : c = c') (pd : d = d') (pu : u = u') (pw : w = w')
    (pm : m = m') (pn : n = n') (pr : r = r') {H₀ : a' ⊗ b' ⟶ u'} {H₂ : c' ⊗ d' ⟶ w'}
    {V : u' ⊗ w' ⟶ r'} {V₁ : a' ⊗ c' ⟶ m'} {V₂ : b' ⊗ d' ⟶ n'} {H : m' ⊗ n' ⟶ r'}
    (hn : (H₀ ⊗ₘ H₂) ≫ V = tensorμ a' b' c' d' ≫ (V₁ ⊗ₘ V₂) ≫ H) :
    (((eqToHom pa ⊗ₘ eqToHom pb) ≫ H₀ ≫ eqToHom pu.symm) ⊗ₘ
        ((eqToHom pc ⊗ₘ eqToHom pd) ≫ H₂ ≫ eqToHom pw.symm)) ≫
      (eqToHom pu ⊗ₘ eqToHom pw) ≫ V ≫ eqToHom pr.symm =
    tensorμ a b c d ≫
      (((eqToHom pa ⊗ₘ eqToHom pc) ≫ V₁ ≫ eqToHom pm.symm) ⊗ₘ
        ((eqToHom pb ⊗ₘ eqToHom pd) ≫ V₂ ≫ eqToHom pn.symm)) ≫
        (eqToHom pm ⊗ₘ eqToHom pn) ≫ H ≫ eqToHom pr.symm := by
  subst pa pb pc pd pu pw pm pn pr
  simpa using hn

/-- The pulled back unit at the image of a grid is the unit at the image. -/
theorem pullbackUnit_cellCompIso_inv {a a' b b' : SimplexCategory} {f : ⦋1⦌ ⟶ a'} {e : ⦋1⦌ ⟶ b'}
    (u : (Functor.const (hoCat (gridSpace X' x' a' b'))).obj (𝟙_ B) ≅ cellFunctor X' x' G f e)
    (φ : a' ⟶ a) (ψ : b' ⟶ b) {p : ⦋1⦌ ⟶ a} {d : ⦋1⦌ ⟶ b} (hc : f ≫ φ = p) (hd : e ≫ ψ = d)
    (T : hoCat (gridSpace X x a b)) :
    (conjUnitIso (hoCat.map (gridPush g h a' b')) (cellFunctor_push g h G f e) u).hom.app
        ((hoCat.map (gridMap X x φ ψ)).obj T) ≫
      (cellCompIso X x _ φ ψ hc hd T).inv =
    (u.hom.app ((hoCat.map (gridMap X' x' φ ψ)).obj ((hoCat.map (gridPush g h a b)).obj T)) ≫
        (cellCompIso X' x' G φ ψ hc hd ((hoCat.map (gridPush g h a b)).obj T)).inv) ≫
      eqToHom (cellFunctor_push_obj g h G p d T).symm :=
  conjUnitIso_hom_app _ _ _ (push_obj_map_gridMap g h φ ψ T) _ _
    (cellFunctor_push_obj g h G p d T)

/-- The comparison of the unit with the identity along `x` of the pulled back functor. -/
def pullbackHorizontalUnitIso
    (u : (Functor.const (hoCat (gridSpace X' x' ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X' x' G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌)) :
    (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x (hoCat.map (loopMap g h) ⋙ G)
        (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) :=
  conjUnitIso (hoCat.map (gridPush g h ⦋0⦌ ⦋1⦌)) (cellFunctor_push g h G _ _) u

/-- The left unitor law along `x` is kept along the map. -/
theorem horizontalLeftUnitor_pullback
    (η : (cellFunctor X' x' G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X' x' G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X' x' G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {a a' b b' : SimplexCategory} {f : ⦋1⦌ ⟶ a'} {e : ⦋1⦌ ⟶ b'}
    (u : (Functor.const (hoCat (gridSpace X' x' a' b'))).obj (𝟙_ B) ≅ cellFunctor X' x' G f e)
    (φ : a' ⟶ a) (ψ : b' ⟶ b) (φ₂ : ⦋2⦌ ⟶ a) {p q : ⦋1⦌ ⟶ a} {d : ⦋1⦌ ⟶ b}
    (hc : f ≫ φ = p) (hd : e ≫ ψ = d) (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ₂ = p)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ₂ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ₂ = q) (T : hoCat (gridSpace X x a b))
    (hn : (λ_ ((cellFunctor X' x' G q d).obj ((hoCat.map (gridPush g h a b)).obj T))).hom =
      ((u.hom.app ((hoCat.map (gridMap X' x' φ ψ)).obj ((hoCat.map (gridPush g h a b)).obj T)) ≫
          (cellCompIso X' x' G φ ψ hc hd ((hoCat.map (gridPush g h a b)).obj T)).inv) ▷
            ((cellFunctor X' x' G q d).obj ((hoCat.map (gridPush g h a b)).obj T))) ≫
        (horizontalIsoAt X' x' G η φ₂ d hp hq hr ((hoCat.map (gridPush g h a b)).obj T)).hom) :
    (λ_ ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) q d).obj T)).hom =
      (((conjUnitIso (hoCat.map (gridPush g h a' b')) (cellFunctor_push g h G f e) u).hom.app
            ((hoCat.map (gridMap X x φ ψ)).obj T) ≫
          (cellCompIso X x (hoCat.map (loopMap g h) ⋙ G) φ ψ hc hd T).inv) ▷
            ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) q d).obj T)) ≫
        (horizontalIsoAt X x (hoCat.map (loopMap g h) ⋙ G) (pullbackHorizontalIso g h G η)
          φ₂ d hp hq hr T).hom := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (horizontalIsoAt_pullbackHorizontalIso_hom g h G η φ₂ d hp hq hr T).symm)
  exact leftUnitor_conj (cellFunctor_push_obj g h G q d T) _
    (pullbackUnit_cellCompIso_inv g h G u φ ψ hc hd T) hn

/-- The right unitor law along `x` is kept along the map. -/
theorem horizontalRightUnitor_pullback
    (η : (cellFunctor X' x' G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X' x' G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X' x' G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {a a' b b' : SimplexCategory} {f : ⦋1⦌ ⟶ a'} {e : ⦋1⦌ ⟶ b'}
    (u : (Functor.const (hoCat (gridSpace X' x' a' b'))).obj (𝟙_ B) ≅ cellFunctor X' x' G f e)
    (φ : a' ⟶ a) (ψ : b' ⟶ b) (φ₂ : ⦋2⦌ ⟶ a) {p q : ⦋1⦌ ⟶ a} {d : ⦋1⦌ ⟶ b}
    (hc : f ≫ φ = p) (hd : e ≫ ψ = d) (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ₂ = q)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ₂ = p)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ₂ = q) (T : hoCat (gridSpace X x a b))
    (hn : (ρ_ ((cellFunctor X' x' G q d).obj ((hoCat.map (gridPush g h a b)).obj T))).hom =
      (((cellFunctor X' x' G q d).obj ((hoCat.map (gridPush g h a b)).obj T)) ◁
          (u.hom.app ((hoCat.map (gridMap X' x' φ ψ)).obj ((hoCat.map (gridPush g h a b)).obj T)) ≫
          (cellCompIso X' x' G φ ψ hc hd ((hoCat.map (gridPush g h a b)).obj T)).inv)) ≫
        (horizontalIsoAt X' x' G η φ₂ d hp hq hr ((hoCat.map (gridPush g h a b)).obj T)).hom) :
    (ρ_ ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) q d).obj T)).hom =
      (((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) q d).obj T) ◁
          ((conjUnitIso (hoCat.map (gridPush g h a' b')) (cellFunctor_push g h G f e) u).hom.app
            ((hoCat.map (gridMap X x φ ψ)).obj T) ≫
          (cellCompIso X x (hoCat.map (loopMap g h) ⋙ G) φ ψ hc hd T).inv)) ≫
        (horizontalIsoAt X x (hoCat.map (loopMap g h) ⋙ G) (pullbackHorizontalIso g h G η)
          φ₂ d hp hq hr T).hom := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (horizontalIsoAt_pullbackHorizontalIso_hom g h G η φ₂ d hp hq hr T).symm)
  exact rightUnitor_conj (cellFunctor_push_obj g h G q d T) _
    (pullbackUnit_cellCompIso_inv g h G u φ ψ hc hd T) hn

/-- The interchange law is kept along the map. -/
theorem interchange_pullback [BraidedCategory B]
    (η : (cellFunctor X' x' G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X' x' G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X' x' G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    (τ : (edgeFunctor (X'.homSpace x' x') (X'.idHom x') G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor (X'.homSpace x' x') (X'.idHom x') G (SimplexCategory.δ (2 : Fin 3))) ⋙
          tensor B ≅
      edgeFunctor (X'.homSpace x' x') (X'.idHom x') G (SimplexCategory.δ (1 : Fin 3)))
    {a b : SimplexCategory} (φ₂ : ⦋2⦌ ⟶ a) (ψ₂ : ⦋2⦌ ⟶ b) {p q r : ⦋1⦌ ⟶ a}
    {p' q' r' : ⦋1⦌ ⟶ b} (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ₂ = p)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ₂ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ₂ = r)
    (hp' : SimplexCategory.δ (0 : Fin 3) ≫ ψ₂ = p') (hq' : SimplexCategory.δ (2 : Fin 3) ≫ ψ₂ = q')
    (hr' : SimplexCategory.δ (1 : Fin 3) ≫ ψ₂ = r') (T : hoCat (gridSpace X x a b))
    (hn :
      ((horizontalIsoAt X' x' G η φ₂ p' hp hq hr ((hoCat.map (gridPush g h a b)).obj T)).hom ⊗ₘ
          (horizontalIsoAt X' x' G η φ₂ q' hp hq hr ((hoCat.map (gridPush g h a b)).obj T)).hom) ≫
        (compositeIsoAt (X'.homSpace x' x') (X'.idHom x') G τ ψ₂ hp' hq' hr'
          ((hoCat.map (gridColumn X' x' r)).obj ((hoCat.map (gridPush g h a b)).obj T))).hom =
      tensorμ ((cellFunctor X' x' G p p').obj ((hoCat.map (gridPush g h a b)).obj T))
          ((cellFunctor X' x' G q p').obj ((hoCat.map (gridPush g h a b)).obj T))
          ((cellFunctor X' x' G p q').obj ((hoCat.map (gridPush g h a b)).obj T))
          ((cellFunctor X' x' G q q').obj ((hoCat.map (gridPush g h a b)).obj T)) ≫
        ((compositeIsoAt (X'.homSpace x' x') (X'.idHom x') G τ ψ₂ hp' hq' hr'
          ((hoCat.map (gridColumn X' x' p)).obj ((hoCat.map (gridPush g h a b)).obj T))).hom ⊗ₘ
          (compositeIsoAt (X'.homSpace x' x') (X'.idHom x') G τ ψ₂ hp' hq' hr'
          ((hoCat.map (gridColumn X' x' q)).obj ((hoCat.map (gridPush g h a b)).obj T))).hom) ≫
        (horizontalIsoAt X' x' G η φ₂ r' hp hq hr ((hoCat.map (gridPush g h a b)).obj T)).hom) :
      ((horizontalIsoAt X x (hoCat.map (loopMap g h) ⋙ G) (pullbackHorizontalIso g h G η)
            φ₂ p' hp hq hr T).hom ⊗ₘ
          (horizontalIsoAt X x (hoCat.map (loopMap g h) ⋙ G) (pullbackHorizontalIso g h G η)
            φ₂ q' hp hq hr T).hom) ≫
        (compositeIsoAt (X.homSpace x x) (X.idHom x) (hoCat.map (loopMap g h) ⋙ G)
            (pullbackTensorIso (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h) G τ)
            ψ₂ hp' hq' hr'
          ((hoCat.map (gridColumn X x r)).obj T)).hom =
      tensorμ ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) p p').obj T)
          ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) q p').obj T)
          ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) p q').obj T)
          ((cellFunctor X x (hoCat.map (loopMap g h) ⋙ G) q q').obj T) ≫
        ((compositeIsoAt (X.homSpace x x) (X.idHom x) (hoCat.map (loopMap g h) ⋙ G)
            (pullbackTensorIso (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h) G τ)
            ψ₂ hp' hq' hr'
          ((hoCat.map (gridColumn X x p)).obj T)).hom ⊗ₘ
          (compositeIsoAt (X.homSpace x x) (X.idHom x) (hoCat.map (loopMap g h) ⋙ G)
            (pullbackTensorIso (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h) G τ)
            ψ₂ hp' hq' hr'
          ((hoCat.map (gridColumn X x q)).obj T)).hom) ≫
        (horizontalIsoAt X x (hoCat.map (loopMap g h) ⋙ G) (pullbackHorizontalIso g h G η)
            φ₂ r' hp hq hr T).hom := by
  refine Eq.trans (congrArg₂ (· ≫ ·) (congrArg₂ (· ⊗ₘ ·)
      (horizontalIsoAt_pullbackHorizontalIso_hom g h G η φ₂ p' hp hq hr T)
      (horizontalIsoAt_pullbackHorizontalIso_hom g h G η φ₂ q' hp hq hr T))
    (compositeIsoAt_pullbackTensorIso_gridColumn_hom g h G τ r ψ₂ hp' hq' hr' T)) ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ⊗ₘ ·)
      (compositeIsoAt_pullbackTensorIso_gridColumn_hom g h G τ p ψ₂ hp' hq' hr' T)
      (compositeIsoAt_pullbackTensorIso_gridColumn_hom g h G τ q ψ₂ hp' hq' hr' T))
    (horizontalIsoAt_pullbackHorizontalIso_hom g h G η φ₂ r' hp hq hr T))).symm
  exact interchange_conj (cellFunctor_push_obj g h G p p' T) (cellFunctor_push_obj g h G q p' T)
    (cellFunctor_push_obj g h G p q' T) (cellFunctor_push_obj g h G q q' T)
    (cellFunctor_push_obj g h G r p' T) (cellFunctor_push_obj g h G r q' T)
    (cellFunctor_push_obj g h G p r' T) (cellFunctor_push_obj g h G q r' T)
    (cellFunctor_push_obj g h G r r' T) hn

/-- Comparisons of the double loops at `x'` with a braided category give, along a map that
carries `x` to `x'` and is an equivalence on homotopy categories of double loops, comparisons of
those at `x`. -/
def GridComparisons.pullback [BraidedCategory B]
    [(hoCat.map (loopMap g h)).IsEquivalence]
    (c : GridComparisons X' x' B) : GridComparisons X x B :=
  FurtherNotions.LoopUnits.ofInterchange
    (c.toEndComparisons.pullback (homSpaceMapOfEq g h h) (objMap_homSpaceMapOfEq_idHom g h))
    (pullbackHorizontalIso g h c.realize c.horizontalIso)
    (pullbackHorizontalUnitIso g h c.realize c.horizontalUnitIso)
    (horizontalLeftUnitor_eq := fun T => by
      dsimp only [EndComparisons.pullback]
      refine horizontalLeftUnitor_pullback g h c.realize c.horizontalIso c.horizontalUnitIso
        _ _ _ _ _ _ _ _ T ?_
      exact c.horizontalLeftUnitor_eq _)
    (horizontalRightUnitor_eq := fun T => by
      dsimp only [EndComparisons.pullback]
      refine horizontalRightUnitor_pullback g h c.realize c.horizontalIso c.horizontalUnitIso
        _ _ _ _ _ _ _ _ T ?_
      exact c.horizontalRightUnitor_eq _)
    (horizontalAssociator_eq := fun T => by
      dsimp only [EndComparisons.pullback]
      have hn := c.horizontalAssociator_eq ((hoCat.map (gridPush g h ⦋3⦌ ⦋1⦌)).obj T)
      simp only [horizontalIsoAt_pullbackHorizontalIso_hom, eqToHom_tensorHom_eqToHom]
      simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc]
      rw [associator_hom_eqToHom (cellFunctor_push_obj g h c.realize _ _ T)
          (cellFunctor_push_obj g h c.realize _ _ T) (cellFunctor_push_obj g h c.realize _ _ T),
        whiskerLeft_eqToHom_conj (cellFunctor_push_obj g h c.realize _ _ T),
        whiskerRight_eqToHom_conj (cellFunctor_push_obj g h c.realize _ _ T)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hn])
    (interchange_eq := fun T => by
      dsimp only [EndComparisons.pullback]
      simp only [← compositeIsoAt_id]
      refine interchange_pullback g h c.realize c.horizontalIso c.tensorIso
        _ _ _ _ _ _ _ _ T ?_
      simp only [compositeIsoAt_id]
      exact c.interchange_eq _)

end Grids

end HigherFusion
