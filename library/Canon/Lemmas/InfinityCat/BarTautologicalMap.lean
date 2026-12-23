import Canon.HigherCat.ClosedValue
import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.HigherCat.LoopComparisonCell
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.MappingVertices

/-!
# The tautological map of a bar construction to a classifying diagram

The bar construction of the natural numbers has discrete levels, so it maps to the classifying
diagram of the simplicial set of its cells by sending every cell to itself.  For doubling, the
loop with constant paths of an arrow is the value at the cell of `3` exactly when the arrow is
`6`.

## Main definitions and results

* `InfinityCat.BarTautological.barCells`, `InfinityCat.BarTautological.tautMap`.
* `InfinityCat.BarTautological.cellEdge r`: the endomorphism of the number `r`.
* `InfinityCat.BarTautological.isLoopValue_point_iff`.
-/

namespace InfinityCat.BarTautological

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat HigherCat.NUpleSimplicialSpace

/-- The vertices in degree `m` of a classifying diagram are the `m`-simplices. -/
noncomputable def diagramVertexEquiv (C : SSet.{u}) (m : ℕ) :
    ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌ ≃ C _⦋m⦌ :=
  (show ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌ ≃ ((ihom Δ[m]).obj C) _⦋0⦌ from
    { toFun := fun v => v.1
      invFun := fun x => ⟨x, vertex_mem_core _ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans ((ihomVertexEquiv Δ[m] C).trans SSet.yonedaEquiv)

/-- The structure maps act on these vertices as on simplices. -/
theorem diagramVertexEquiv_map (C : SSet.{u}) {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (v : ((classifyingDiagram C).obj (op ⦋m⦌)) _⦋0⦌) :
    diagramVertexEquiv C m' (((classifyingDiagram C).map θ.op).app _ v) =
      C.map θ.op (diagramVertexEquiv C m v) := by
  show SSet.yonedaEquiv (ihomVertexEquiv Δ[m'] C
      (((MonoidalClosed.pre (stdSimplex.{u}.map θ)).app C).app _ v.1)) =
    C.map θ.op (SSet.yonedaEquiv (ihomVertexEquiv Δ[m] C v.1))
  rw [ihomVertexEquiv_pre]
  exact (SSet.yonedaEquiv_naturality θ _).symm

/-- The bar construction of the natural numbers. -/
abbrev barNat : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  (barGamma (0 + 1)).obj (AddCommMonCat.of ℕ)

/-- The cells of the bar construction at `⟨1⟩`, by shape. -/
abbrev cellsOf : (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ Type :=
  barNat.obj (1 : ℕ) ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- The simplicial set of the cells. -/
noncomputable def barCells : SSet.{0} :=
  (Functor.pi' fun _ : Fin (0 + 1) => 𝟭 SimplexCategory).op ⋙ cellsOf

/-- A shape of length one is constant. -/
def shapeHom (K : (Fin (0 + 1) → SimplexCategory)ᵒᵖ) : K ⟶ op fun _ => K.unop 0 :=
  Quiver.Hom.op (show (fun _ => K.unop 0) ⟶ K.unop from
    fun i => eqToHom (congrArg K.unop (Fin.fin_one_eq_zero i).symm))

/-- A cell of some shape, as a simplex. -/
noncomputable def toSimplex {K : (Fin (0 + 1) → SimplexCategory)ᵒᵖ} (c : cellsOf.obj K) :
    barCells _⦋(K.unop 0).len⦌ :=
  cellsOf.map (shapeHom K) c

/-- Every cell goes to itself. -/
noncomputable def tautMap :
    barNat.obj (1 : ℕ) ⟶ classifyingSegalSpace.obj barCells where
  app K := discreteVertexMap (S := cellsOf.obj K)
    (fun c => (diagramVertexEquiv barCells (K.unop 0).len).symm (toSimplex c))
  naturality K K' f := by
    ext Δ c
    refine Eq.trans ?_ (NatTrans.naturality_apply ((classifyingSegalSpace.obj barCells).map f)
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op _).symm
    refine congrArg (((classifyingSegalSpace.obj barCells).obj K').map
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op) ?_
    refine (diagramVertexEquiv barCells (K'.unop 0).len).injective ?_
    refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_
      (diagramVertexEquiv_map barCells (f.unop 0) _).symm)
    rw [Equiv.apply_symm_apply]
    refine (Functor.map_comp_apply cellsOf f (shapeHom K') c).symm.trans
      (Eq.trans ?_ (Functor.map_comp_apply cellsOf (shapeHom K) _ c))
    refine congrArg (fun h => cellsOf.map h c) (Quiver.Hom.unop_inj (funext fun i => ?_))
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    show eqToHom rfl ≫ f.unop 0 = f.unop 0 ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The vertex that is a map out of the point, read by the two equivalences. -/
theorem yonedaEquiv_homVertexEquiv_symm (X : SSet.{u}) (n : ℕ)
    (v : ((classifyingDiagram X).obj (op ⦋n⦌)) _⦋0⦌) :
    SSet.yonedaEquiv ((homVertexEquiv (Δ[n] : SSet.{u}) X).symm v.1) =
      diagramVertexEquiv X n v :=
  rfl

/-- The object of the unit part. -/
def unitObj : (barNat.obj (0 : ℕ)).Obj :=
  fun i => i.elim0

/-- The scalar of an arrow. -/
noncomputable def cellScalar (g : ((barNat.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌) : ℕ :=
  boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
    ((show Fin 1 → boxSubmonoid ℕ (loopIndex 1 (zeroIndex 0)) from g) 0)

/-- The arrow of a number. -/
noncomputable def arrowOf (r : ℕ) : ((barNat.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ :=
  fun _ => Function.surjInv
    (boxSubmonoid.eval_corner_bijective (A := ℕ) (loopIndex_zeroIndex 1)).2 r

/-- The arrow of a number has it for scalar. -/
theorem cellScalar_arrowOf (r : ℕ) : cellScalar (arrowOf r) = r :=
  Function.surjInv_eq
    (boxSubmonoid.eval_corner_bijective (A := ℕ) (loopIndex_zeroIndex 1)).2 r

/-- The shape without length has one cell. -/
theorem eq_of_zero (a b : ((barNat.obj (1 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌) : a = b :=
  funext fun _ => (boxSubmonoid.eq_zero_of_len_eq_zero (i := 0) rfl _).trans
    (boxSubmonoid.eq_zero_of_len_eq_zero (i := 0) rfl _).symm

/-- The simplicial set of cells has one vertex. -/
theorem vertex_eq (a b : barCells _⦋0⦌) : a = b :=
  funext fun _ => (boxSubmonoid.eq_zero_of_len_eq_zero (i := 0) rfl _).trans
    (boxSubmonoid.eq_zero_of_len_eq_zero (i := 0) rfl _).symm

/-- The endomorphism of a number. -/
noncomputable def cellEdge (r : ℕ) :
    SSet.Edge (toSimplex (HigherCat.gammaBase barNat unitObj (1 : ℕ)))
      (toSimplex (HigherCat.gammaBase barNat unitObj (1 : ℕ))) :=
  SSet.Edge.mk (toSimplex (K := op (loopIndex 1 (zeroIndex 0))) (arrowOf r))
    (vertex_eq _ _) (vertex_eq _ _)

/-- The scalar of a simplex of an arrow is that of the arrow. -/
theorem eval_toSimplex (g : ((barNat.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌) :
    boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
        ((show Fin 1 → boxSubmonoid ℕ (fun _ => ⦋1⦌) from
          toSimplex (K := op (loopIndex 1 (zeroIndex 0))) g) 0) = cellScalar g := by
  refine congrArg₂ ((show Fin 1 → boxSubmonoid ℕ (loopIndex 1 (zeroIndex 0)) from g) 0).1
    (funext fun i => ?_) (funext fun i => ?_) <;>
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl

/-- The cell under the closed cell of a loop is the cell under the loop. -/
theorem toCell_ofLoop {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (o : (A.obj (0 : ℕ)).Obj)
    (l : (iteratedLooping 1 (A.obj (1 : ℕ)) (HigherCat.gammaBase A o (1 : ℕ))).Obj) :
    (closedCells.toCell 1 A (zeroIndex 0)).app (op ⦋0⦌) (objMap (closedCells.ofLoop 1 A o) l) =
      (iteratedLooping.toCell 1 (A.obj (1 : ℕ)) (HigherCat.gammaBase A o (1 : ℕ))
        (zeroIndex 0)).app (op ⦋0⦌) l :=
  congrArg (fun t => t.app (op ⦋0⦌) l) (closedCells.ofLoop_app_toCell 1 A o (zeroIndex 0))

/-- The cell under a loop with constant paths is its arrow. -/
theorem toCell_point {X : NUpleSimplicialSpace.{u} (0 + 1)} (x : X.Obj)
    (g : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice g = X.objZero x)
    (ht : edgeTarget X.zeroSlice g = X.objZero x) :
    (iteratedLooping.toCell 1 X x (zeroIndex 0)).app (op ⦋0⦌)
      (mapSpace.point X.zeroSlice g hs ht) = g := by
  have h : iteratedLooping.toCell 1 X x (zeroIndex 0) = hoPullback.fst _ _ := Category.id_comp _
  rw [h]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))

/-- The closed cell of a loop with constant paths has the scalar of its arrow. -/
theorem closedScalar_point (g : ((barNat.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (barNat.obj (1 : ℕ)).zeroSlice g =
      (barNat.obj (1 : ℕ)).objZero (HigherCat.gammaBase barNat unitObj (1 : ℕ)))
    (ht : edgeTarget (barNat.obj (1 : ℕ)).zeroSlice g =
      (barNat.obj (1 : ℕ)).objZero (HigherCat.gammaBase barNat unitObj (1 : ℕ))) :
    barGamma.closedScalar 1 ℕ (objMap (closedCells.ofLoop 1 barNat unitObj)
      (mapSpace.point (barNat.obj (1 : ℕ)).zeroSlice g hs ht)) = cellScalar g := by
  exact congrArg (fun t => boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
    ((show Fin 1 → boxSubmonoid ℕ (loopIndex 1 (zeroIndex 0)) from t) 0))
    ((toCell_ofLoop unitObj _).trans (toCell_point _ g hs ht))

/-- Doubling, as a field theory. -/
noncomputable def doubling : (symmMonoidalFun barNat barNat).Obj :=
  symmMonoidalFun.ofNatTrans
    ((barGamma (0 + 1)).map (AddCommMonCat.ofHom (AddMonoidHom.mulLeft (2 : ℕ))))

/-- The closed cell of `3`. -/
noncomputable def three : (closedCells 1 (n := 0) barNat).Obj :=
  Function.surjInv (barGamma.closedScalar_bijective 1 ℕ).2 3

/-- The closed morphism of `3`. -/
noncomputable abbrev threeCell :
    ((barNat.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌ :=
  (closedCells.toCell 1 barNat (zeroIndex 0)).app (op ⦋0⦌) three

/-- An arrow is the value of doubling at `3` exactly when it is `6`. -/
theorem isLoopValue_point_iff (g : ((barNat.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource (barNat.obj (1 : ℕ)).zeroSlice g =
      (barNat.obj (1 : ℕ)).objZero (HigherCat.gammaBase barNat unitObj (1 : ℕ)))
    (ht : edgeTarget (barNat.obj (1 : ℕ)).zeroSlice g =
      (barNat.obj (1 : ℕ)).objZero (HigherCat.gammaBase barNat unitObj (1 : ℕ))) :
    symmMonoidalFun.IsLoopValue 1 doubling threeCell unitObj
        (mapSpace.point (barNat.obj (1 : ℕ)).zeroSlice g hs ht) ↔ cellScalar g = 6 := by
  refine (symmMonoidalFun.isLoopValue_iff _ _ (barGamma.hasUnitFaces 1 ℕ _) _).trans ?_
  rw [barGamma.ofCell_toCell 1 ℕ three]
  refine (barGamma.π₀_mk_closedCellsMap_strictify_eq_iff 1 (AddMonoidHom.mulLeft (2 : ℕ)) three
    _).trans ?_
  rw [closedScalar_point, show barGamma.closedScalar 1 ℕ three = 3 from
    Function.surjInv_eq (barGamma.closedScalar_bijective 1 ℕ).2 3]
  rfl

end InfinityCat.BarTautological
