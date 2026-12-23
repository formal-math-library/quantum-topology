import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.TensorFamilySegal

/-!
# Endomorphisms of a unit object as closed cells and as loops

A functor `G` from Segal's category `Γ` to categories gives the functor `HigherCat.gammaNerve G`
to 1-uple simplicial spaces, by classification diagrams. A morphism `f` of a category is an
arrow of its classification diagram (`HigherCat.isoNerveEdge`); when `f` goes between the unit
objects of two objects of `G⟨0⟩`, the images under the functor of the morphism `⟨0⟩ ⟶ ⟨1⟩`, it
is a closed cell of dimension one (`HigherCat.gammaNerve.closedCell`), and when it is an
endomorphism of one unit object it is closed on the nose and is a loop at the unit object
(`HigherCat.gammaNerve.unitLoop`).

For the vector spaces over a field `K` under the tensor product (`HigherCat.vectGamma K`) the
endomorphism of the unit object that multiplies the unit line by a scalar `a`
(`HigherCat.TensorFamily.scalarEnd`) gives the closed cell and the loop of the scalar
(`HigherCat.vectGamma.scalarCell`, `HigherCat.vectGamma.scalarLoop`).
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Morphisms of a category as arrows of its classification diagram -/

section IsoNerve

variable {C : Type u} [Category.{v} C]

/-- The edge of the classification diagram of a category given by a morphism `f`: the chain
of length one with the single arrow `f`, a vertex of the space of chains of length one. -/
def isoNerveEdge {a b : C} (f : a ⟶ b) : ((isoNerve C) _⦋1⦌) _⦋0⦌ :=
  ((isoNerveIncl C).app (op ⦋1⦌)).app (op ⦋0⦌) (ComposableArrows.mk₁ f)

/-- The arrow of the homotopy category of the classification diagram of a category given by a
morphism `f`: the path component of the edge `isoNerveEdge f` in the space of maps from its
source to its target. -/
noncomputable def isoNerveArrow {a b : C} (f : a ⟶ b) : HoArrow (isoNerve C) :=
  HoArrow.ofEdge (isoNerveEdge f)

/-- The arrow of a morphism `f` is the image, under the inclusion of the discrete nerve into
the classification diagram, of the arrow that `f` gives in the nerve. -/
theorem isoNerveArrow_eq_map {a b : C} (f : a ⟶ b) :
    isoNerveArrow f = HoArrow.map (isoNerveIncl C)
      (HoArrow.ofEdge (X := nerve C ⋙ discrete) (ComposableArrows.mk₁ f)) :=
  (HoArrow.map_ofEdge (isoNerveIncl C) (ComposableArrows.mk₁ f)).symm

/-- The arrow of a morphism `f` from `a` to `b`, spelled out: its source is the point of `a`,
its target the point of `b`, and its class is the image of the class of `f` in the nerve. -/
theorem isoNerveArrow_eq_mk {a b : C} (f : a ⟶ b) :
    isoNerveArrow f = ⟨isoNervePoint a, isoNervePoint b,
      SSet.mapπ₀ (mapSpace.map (isoNerveIncl C) (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b))
        (SSet.π₀.mk (mapSpace.ofEdge (nerve C ⋙ discrete) (ComposableArrows.mk₁ f)))⟩ :=
  isoNerveArrow_eq_map f

/-- The arrow of a morphism from `a` to `b` starts at the point of `a`. -/
theorem isoNerveArrow_src {a b : C} (f : a ⟶ b) : (isoNerveArrow f).src = isoNervePoint a := by
  rw [isoNerveArrow_eq_mk]
  rfl

/-- The arrow of a morphism from `a` to `b` ends at the point of `b`. -/
theorem isoNerveArrow_tgt {a b : C} (f : a ⟶ b) : (isoNerveArrow f).tgt = isoNervePoint b := by
  rw [isoNerveArrow_eq_mk]
  rfl

/-- The source of the arrow of the classification diagram given by a morphism from `a` is the
point of `a`. -/
theorem edgeSource_isoNerveEdge {a b : C} (f : a ⟶ b) :
    edgeSource (isoNerve C) (isoNerveEdge f) = isoNervePoint a :=
  isoNerveArrow_src f

/-- The target of the arrow of the classification diagram given by a morphism to `b` is the
point of `b`. -/
theorem edgeTarget_isoNerveEdge {a b : C} (f : a ⟶ b) :
    edgeTarget (isoNerve C) (isoNerveEdge f) = isoNervePoint b :=
  isoNerveArrow_tgt f

end IsoNerve

/-! ### The closed cell of dimension one on an arrow -/

namespace NUpleSimplicialSpace

/-- The closed cell of dimension zero on a cell is the cell. -/
theorem relLooping.ofParallel_zero {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + 0)}
    (u : U ⟶ X) (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex 0 K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 0 K))) _⦋0⦌)
    (h : HaveSameFaces 0 X K p ((u.app (op (loopIndex 0 K))).app (op ⦋0⦌) e)) :
    relLooping.ofParallel 0 u K p e h = p :=
  rfl

/-- The closed cell of dimension `k + 1` on an arrow `p` with the faces of the image of an arrow
`e` of the source is the closed cell of dimension `k` on the arrow `p` with the ends of `e` and
constant paths. -/
theorem relLooping.ofParallel_succ (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{u} (n + k + 1)}
    (u : U ⟶ X) (K : Fin n → SimplexCategory) (p : (X.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (e : (U.obj (op (loopIndex (k + 1) K))) _⦋0⦌)
    (h : HaveSameFaces (k + 1) X K p ((u.app (op (loopIndex (k + 1) K))).app (op ⦋0⦌) e)) :
    relLooping.ofParallel (k + 1) u K p e h =
      relLooping.ofParallel k (relUnit u) K
        (hoPullback.vertex p ((U.ends.app (op (loopIndex k K))).app (op ⦋0⦌) e)
          (h.ends_app_eq_tensorHom u)) e (h.relHom u) :=
  rfl

end NUpleSimplicialSpace

/-! ### Closed cells of a functor from Segal's category to categories -/

namespace gammaNerve

variable (G : SegalGamma ⥤ Cat.{v, u})

/-- The functor from `G⟨0⟩` to `G⟨1⟩` of the morphism `⟨0⟩ ⟶ ⟨1⟩` of Segal's category: when
`G` satisfies Segal's condition its values are the unit objects of the symmetric monoidal
category `G⟨1⟩`. -/
abbrev unitFunctor : G.obj (0 : ℕ) ⥤ G.obj (1 : ℕ) :=
  (G.map (SegalGamma.unitHom (1 : ℕ))).toFunctor

/-- The image in `G⟨1⟩` of the point of an object `e` of `G⟨0⟩` is the point of the unit
object of `e`. -/
theorem objZero_objMap_isoNervePoint (e : G.obj (0 : ℕ)) :
    ((gammaNerve G).obj (1 : ℕ)).objZero
        (objMap ((gammaNerve G).map (SegalGamma.unitHom (1 : ℕ))) (isoNervePoint e)) =
      isoNervePoint ((unitFunctor G).obj e) :=
  (ofSimplicial_objZero (isoNerve (G.obj (1 : ℕ))) _).trans
    (isoNerveMap_app_isoNervePoint (unitFunctor G) e)

/-- The closed cell of dimension one of a morphism `f` between the unit objects of two objects
`e`, `e'` of `G⟨0⟩`: the arrow `f` of the classification diagram of `G⟨1⟩`, with the points
of `e` and `e'` on its two ends and constant paths. -/
noncomputable def closedCell {e e' : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e') :
    (closedCells (n := 0) 1 (gammaNerve G)).Obj :=
  objMap (homSpaceToRelHom ((gammaNerve G).map (SegalGamma.unitHom (1 : ℕ)))
      (isoNervePoint e) (isoNervePoint e'))
    (mapSpace.point (isoNerve (G.obj (1 : ℕ))) (isoNerveEdge f)
      ((isoNerveArrow_src f).trans (objZero_objMap_isoNervePoint G e).symm)
      ((isoNerveArrow_tgt f).trans (objZero_objMap_isoNervePoint G e').symm))

/-- The cell under the closed cell of a morphism `f` between unit objects is the arrow `f` of
the classification diagram of `G⟨1⟩`: the chain with the one arrow `f`. -/
theorem toCell_closedCell {e e' : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e') :
    (closedCells.toCell (n := 0) 1 (gammaNerve G) (zeroIndex 0)).app (op ⦋0⦌) (closedCell G f) =
      isoNerveEdge f := by
  have h₁ : (homSpaceToRelHom ((gammaNerve G).map (SegalGamma.unitHom (1 : ℕ)))
      (isoNervePoint e) (isoNervePoint e')).app (op (zeroIndex 0)) ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ 𝟙 _ := by
    dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  have h₂ := congrArg (fun φ => φ.app (op ⦋0⦌) (mapSpace.point (isoNerve (G.obj (1 : ℕ)))
    (isoNerveEdge f) ((isoNerveArrow_src f).trans (objZero_objMap_isoNervePoint G e).symm)
    ((isoNerveArrow_tgt f).trans (objZero_objMap_isoNervePoint G e').symm))) h₁
  refine Eq.trans h₂ ?_
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _ ≫ 𝟙 _)).symm.trans ?_
  rw [Category.comp_id]
  exact (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)

/-- An endomorphism `f` of the unit object of an object `e` of `G⟨0⟩`, as an arrow of the
classification diagram of `G⟨1⟩`, has the source and the target of the image of the identity
arrow of `e`: both are the point of the unit object of `e`. -/
theorem haveSameFaces_isoNerveEdge {e : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e) :
    HaveSameFaces 1 ((gammaNerve G).obj (1 : ℕ)) (zeroIndex 0) (isoNerveEdge f)
      ((((gammaNerve G).map (SegalGamma.unitHom (1 : ℕ))).app
        (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) (isoNerveEdge (𝟙 e))) := by
  refine (haveSameFaces_succ_iff (n := 0) (k := 0)).2
    ⟨?_, fun _ _ i hi _ => absurd hi (Nat.not_lt_zero _)⟩
  refine Prod.ext ?_ ?_
  · refine (edgeSource_isoNerveEdge f).trans ?_
    refine Eq.trans ?_ (edgeSource_map (isoNerveMap (unitFunctor G)) (isoNerveEdge (𝟙 e))).symm
    rw [edgeSource_isoNerveEdge]
    exact (isoNerveMap_app_isoNervePoint (unitFunctor G) e).symm
  · refine (edgeTarget_isoNerveEdge f).trans ?_
    refine Eq.trans ?_ (edgeTarget_map (isoNerveMap (unitFunctor G)) (isoNerveEdge (𝟙 e))).symm
    rw [edgeTarget_isoNerveEdge]
    exact (isoNerveMap_app_isoNervePoint (unitFunctor G) e).symm

/-- An endomorphism of a unit object, as an arrow of the classification diagram of `G⟨1⟩`, is
closed on the nose: it has the faces of the unit cell under it. -/
theorem hasUnitFaces_isoNerveEdge {e : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e) :
    closedCells.HasUnitFaces 1 (gammaNerve G) (zeroIndex 0) (isoNerveEdge f) :=
  closedCells.hasUnitFaces_of_haveSameFaces 1 (gammaNerve G) (zeroIndex 0) _ _
    (haveSameFaces_isoNerveEdge G f)

/-- The closed cell on the arrow of an endomorphism `f` of the unit object of `e`, with the ends
of the identity arrow of `e` and constant paths, is the closed cell of `f`. -/
theorem ofParallel_isoNerveEdge {e : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e) :
    closedCells.ofParallel 1 (gammaNerve G) (zeroIndex 0) (isoNerveEdge f) (isoNerveEdge (𝟙 e))
      (haveSameFaces_isoNerveEdge G f) = closedCell G f := by
  refine (relLooping.ofParallel_succ 0 ((gammaNerve G).map (SegalGamma.unitHom (1 : ℕ)))
    (zeroIndex 0) (isoNerveEdge f) (isoNerveEdge (𝟙 e)) (haveSameFaces_isoNerveEdge G f)).trans ?_
  refine (relLooping.ofParallel_zero _ (zeroIndex 0) _ _ _).trans ?_
  unfold closedCell mapSpace.point
  refine Eq.trans ?_ (congrArg (objMap (homSpaceToRelHom ((gammaNerve G).map
    (SegalGamma.unitHom (1 : ℕ))) (isoNervePoint e) (isoNervePoint e)))
    (hoPullback.lift_app_eq_vertex _ (SSet.yonedaEquiv (𝟙 Δ[0])) rfl rfl ?_)).symm
  · refine Eq.trans ?_ (hoPullbackFunctor.map_app_app_vertex _ _ _ _ _ (op (zeroIndex 0)) _ _ _
      rfl rfl ?_).symm
    refine hoPullback.vertex_congr _ rfl (Prod.ext ?_ ?_)
    · refine (edgeSource_isoNerveEdge (𝟙 e)).trans ?_
      change isoNervePoint e = ((gammaNerve G).obj (0 : ℕ)).objZero (isoNervePoint e)
      exact (ofSimplicial_objZero (isoNerve (G.obj (0 : ℕ))) (isoNervePoint e)).symm
    · refine (edgeTarget_isoNerveEdge (𝟙 e)).trans ?_
      change isoNervePoint e = ((gammaNerve G).obj (0 : ℕ)).objZero (isoNervePoint e)
      exact (ofSimplicial_objZero (isoNerve (G.obj (0 : ℕ))) (isoNervePoint e)).symm
  · refine Prod.ext ?_ ?_
    · exact (edgeSource_isoNerveEdge f).trans (objZero_objMap_isoNervePoint G e).symm
    · exact (edgeTarget_isoNerveEdge f).trans (objZero_objMap_isoNervePoint G e).symm

/-- The closed cell on the arrow of an endomorphism `f` of a unit object is the closed cell of
`f`. -/
theorem ofCell_isoNerveEdge {e : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e) :
    closedCells.ofCell 1 (gammaNerve G) (zeroIndex 0) (isoNerveEdge f)
      (hasUnitFaces_isoNerveEdge G f) = closedCell G f :=
  (closedCells.ofParallel_eq_ofCell 1 (gammaNerve G) (zeroIndex 0) _ _
    (haveSameFaces_isoNerveEdge G f)).symm.trans (ofParallel_isoNerveEdge G f)

/-- The loop at the unit object of `e` given by an endomorphism `f` of it: the chain with the
one arrow `f`, with constant paths. -/
noncomputable def unitLoop {e : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e) :
    (iteratedLooping 1 ((gammaNerve G).obj (1 : ℕ))
      (gammaBase (gammaNerve G) (isoNervePoint e) (1 : ℕ))).Obj :=
  mapSpace.point (isoNerve (G.obj (1 : ℕ))) (isoNerveEdge f)
    ((isoNerveArrow_src f).trans (objZero_objMap_isoNervePoint G e).symm)
    ((isoNerveArrow_tgt f).trans (objZero_objMap_isoNervePoint G e).symm)

/-- The closed cell of the loop of an endomorphism `f` of a unit object is the closed cell of
`f`. -/
theorem objMap_ofLoop_unitLoop {e : G.obj (0 : ℕ)}
    (f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e) :
    objMap (closedCells.ofLoop 1 (gammaNerve G) (isoNervePoint e)) (unitLoop G f) =
      closedCell G f :=
  rfl

end gammaNerve

/-! ### Vector spaces: multiplication of the unit line by a scalar -/

section Vect

variable (K : Type u) [Field K]

/-- The functor from Segal's category to categories of the vector spaces over `K` under the
tensor product: `⟨m⟩` goes to the category of `m`-tuples of vector spaces with all their tensor
products, and a map of pointed sets to the functor tensoring the spaces of each fibre. -/
def tensorFamilyGamma : SegalGamma ⥤ Cat.{u, u + 1} where
  obj m := Cat.of (TensorFamily K (m : ℕ))
  map φ := (TensorFamily.push φ.hom.toFun φ.hom.map_point).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The symmetric monoidal category of vector spaces over `K` under the tensor product, as a
functor from Segal's category to 1-uple simplicial spaces. -/
def vectGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 1 :=
  gammaNerve (tensorFamilyGamma K)

end Vect

namespace TensorFamily

variable {K : Type u} [Field K]

/-- The unit object given by a `0`-tuple `E`: the `1`-tuple whose factor is the empty tensor
product of `E`, the image of `E` under the functor of the morphism `⟨0⟩ ⟶ ⟨1⟩`. -/
abbrev unitObj (E : TensorFamily K 0) : TensorFamily K 1 :=
  (push (fun _ : Fin (0 + 1) => (0 : Fin (1 + 1))) rfl).obj E

/-- The unit object of `E` is its image under the functor of the morphism `⟨0⟩ ⟶ ⟨1⟩` of the
functor from Segal's category to categories of the vector spaces. -/
theorem unitFunctor_obj (E : TensorFamily K 0) :
    (gammaNerve.unitFunctor (tensorFamilyGamma K)).obj E = unitObj E :=
  rfl

/-- The factor of the unit object of a `0`-tuple `E` is the line spanned by `1` in the ambient
algebra of `E`. -/
theorem V_unitObj (E : TensorFamily K 0) : (unitObj E).V {1} = 1 :=
  (congrArg E.V (Set.preimage_const_of_notMem (by decide))).trans E.V_empty

/-- The unit of the ambient algebra lies in the factor of the unit object. -/
theorem one_mem_V_unitObj (E : TensorFamily K 0) : (1 : (unitObj E).R) ∈ (unitObj E).V {1} := by
  rw [V_unitObj]
  exact Submodule.one_le.mp le_rfl

/-- The endomorphism of the unit object of a `0`-tuple `E` that multiplies the unit line by
the scalar `a`: the morphism whose component at the factor is multiplication by `a`. -/
noncomputable def scalarEnd (E : TensorFamily K 0) (a : K) : unitObj E ⟶ unitObj E :=
  (exists_hom_app_atoms (X := unitObj E) (Y := unitObj E) (fun _ : Fin 1 => {1})
    singleton_one_eq fun _ => a • LinearMap.id).choose

/-- The component of `scalarEnd E a` at the factor is multiplication by `a`. -/
theorem scalarEnd_app (E : TensorFamily K 0) (a : K) :
    (scalarEnd E a).app {1} = a • LinearMap.id :=
  (exists_hom_app_atoms (X := unitObj E) (Y := unitObj E) (fun _ : Fin 1 => {1})
    singleton_one_eq fun _ => a • LinearMap.id).choose_spec 0

end TensorFamily

namespace vectGamma

variable (K : Type u) [Field K]

/-- The closed cell of dimension one of the vector spaces over `K` given by a scalar `a`: the
closed cell of the endomorphism of the unit object of a `0`-tuple `E` that multiplies the
unit line by `a`. -/
noncomputable def scalarCell (E : TensorFamily K 0) (a : K) :
    (closedCells (n := 0) 1 (vectGamma K)).Obj :=
  gammaNerve.closedCell (tensorFamilyGamma K) (e := E) (e' := E) (TensorFamily.scalarEnd E a)

/-- The loop at the unit object of a `0`-tuple `E` given by a scalar `a`: the loop of the
endomorphism of the unit object that multiplies the unit line by `a`. -/
noncomputable def scalarLoop (E : TensorFamily K 0) (a : K) :
    (iteratedLooping 1 ((vectGamma K).obj (1 : ℕ))
      (gammaBase (vectGamma K) (isoNervePoint E) (1 : ℕ))).Obj :=
  gammaNerve.unitLoop (tensorFamilyGamma K) (TensorFamily.scalarEnd E a)

end vectGamma

end HigherCat
