import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.HoArrow
import Canon.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Closed cells of dimension one joined by paths

A path of arrows of `A⟨1⟩` whose ends are images of paths in `A⟨0⟩` joins the closed cell on a
closed arrow to the loop at an object of the unit part given by the end of the path.

## Main results

* `HigherCat.hoPullback.π₀_mk_vertex_eq`: paths of vertices with constant paths.
* `HigherCat.closedCells.π₀_mk_ofCell_eq_ofLoop_point`: the statement above.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- Two vertices with constant paths are in one path component when their two components are
joined by paths with the same image. -/
theorem hoPullback.π₀_mk_vertex_eq {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {x x' : X _⦋0⦌}
    {y y' : Y _⦋0⦌} (σ : SSet.Edge x x') (γ : SSet.Edge y y')
    (hσ : f.app (op ⦋1⦌) σ.edge = g.app (op ⦋1⦌) γ.edge)
    (h : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) y) (h' : f.app (op ⦋0⦌) x' = g.app (op ⦋0⦌) y') :
    SSet.π₀.mk (hoPullback.vertex x y h) = SSet.π₀.mk (hoPullback.vertex x' y' h') := by
  have hw : SSet.yonedaEquiv.symm σ.edge ≫ f = SSet.yonedaEquiv.symm γ.edge ≫ g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hσ]
  have e : ∀ {W : SSet.{u}} (t : W _⦋1⦌) (i : Fin 2),
      (SSet.yonedaEquiv.symm t).app (op ⦋0⦌)
        ((Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1]))) = W.δ i t := fun t i => by
    rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact SSet.π₀.sound (SSet.Edge.mk
    ((hoPullback.lift hw).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])))
    ((SSet.δ_naturality_apply _ _ _).symm.trans (hoPullback.lift_app_eq_vertex hw _
      ((e σ.edge 1).trans σ.src_eq) ((e γ.edge 1).trans γ.src_eq) h))
    ((SSet.δ_naturality_apply _ _ _).symm.trans (hoPullback.lift_app_eq_vertex hw _
      ((e σ.edge 0).trans σ.tgt_eq) ((e γ.edge 0).trans γ.tgt_eq) h')))

/-- Looping once at the image of an object of the source is taking the arrows between its
images, as arrows with both ends in the source. -/
theorem NUpleSimplicialSpace.loopToRel_one {U X : NUpleSimplicialSpace.{u} (0 + 1)} (v : U ⟶ X)
    (o : U.Obj) : loopToRel 1 v o = homSpaceToRelHom v o o := by
  unfold loopToRel
  exact Category.comp_id (homSpaceToRelHom v o o)

/-- The loop given by an arrow with constant paths, as a closed cell, is the arrow with the two
copies of the base object and constant paths. -/
theorem NUpleSimplicialSpace.objMap_loopToRel_point {U X : NUpleSimplicialSpace.{u} (0 + 1)}
    (v : U ⟶ X) (o : U.Obj) (g : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice g = X.objZero (objMap v o))
    (ht : edgeTarget X.zeroSlice g = X.objZero (objMap v o))
    (h : ((X.ends).app (op (zeroIndex 0))).app (op ⦋0⦌) g =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app (op (zeroIndex 0))).app
        (op ⦋0⦌) (U.objZero o, U.objZero o)) :
    objMap (loopToRel 1 v o) (mapSpace.point X.zeroSlice g hs ht) =
      hoPullback.vertex g (U.objZero o, U.objZero o) h := by
  rw [loopToRel_one]
  unfold objMap
  unfold mapSpace.point hoPullback.vertex
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  congr 1
  dsimp only [homSpaceToRelHom, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  apply hoPullback.lift_congr
  · exact Category.comp_id _
  · apply SSet.yonedaEquiv.injective
    rw [Category.id_comp]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    exact Prod.ext (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _)

/-- The closed cell on a closed arrow is the arrow with the ends of the unit cell under it and
constant paths. -/
theorem closedCells.ofCell_one {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (g : ((A.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
    (hg : closedCells.HasUnitFaces 1 A (zeroIndex 0) g) :
    closedCells.ofCell 1 A (zeroIndex 0) g hg =
      hoPullback.vertex g (((A.obj (0 : ℕ)).ends.app (op (zeroIndex 0))).app (op ⦋0⦌)
        (closedCells.unitCell A (loopIndex 1 (zeroIndex 0)) g))
        (HaveSameFaces.ends_app_eq_tensorHom (k := 0) (K := zeroIndex 0)
          (A.map (SegalGamma.unitHom (1 : ℕ))) hg) :=
  (closedCells.ofCell_eq_ofParallel 1 A (zeroIndex 0) g hg).trans rfl

/-- The closed cell on a closed arrow `g` of `A⟨1⟩` and the loop at `o` of an arrow `g'` are in
one path component when a path from `g` to `g'` has as ends the images of paths in `A⟨0⟩` from
the ends of the unit cell under `g` to `o`. -/
theorem closedCells.π₀_mk_ofCell_eq_ofLoop_point
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {g g' : ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌} (o : (A.obj (0 : ℕ)).Obj)
    (hg : closedCells.HasUnitFaces 1 A (zeroIndex 0) g)
    (hs : edgeSource (A.obj (1 : ℕ)).zeroSlice g' =
      (A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))
    (ht : edgeTarget (A.obj (1 : ℕ)).zeroSlice g' =
      (A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))
    (σ : SSet.Edge g g')
    (γs : SSet.Edge (edgeSource (A.obj (0 : ℕ)).zeroSlice
      (closedCells.unitCell A (loopIndex 1 (zeroIndex 0)) g)) ((A.obj (0 : ℕ)).objZero o))
    (γt : SSet.Edge (edgeTarget (A.obj (0 : ℕ)).zeroSlice
      (closedCells.unitCell A (loopIndex 1 (zeroIndex 0)) g)) ((A.obj (0 : ℕ)).objZero o))
    (hσs : ((A.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌)
        σ.edge =
      ((zeroSliceHom (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).app (op ⦋1⦌) γs.edge)
    (hσt : ((A.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌)
        σ.edge =
      ((zeroSliceHom (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).app (op ⦋1⦌) γt.edge) :
    SSet.π₀.mk (closedCells.ofCell 1 A (zeroIndex 0) g hg) =
      SSet.π₀.mk (objMap (closedCells.ofLoop 1 A o)
        (mapSpace.point (A.obj (1 : ℕ)).zeroSlice g' hs ht)) := by
  let v := A.map (SegalGamma.unitHom (1 : ℕ))
  have hγ : ((A.obj (1 : ℕ)).ends.app (op (zeroIndex 0))).app (op ⦋0⦌) g' =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app
        (op (zeroIndex 0))).app (op ⦋0⦌)
        ((A.obj (0 : ℕ)).objZero o, (A.obj (0 : ℕ)).objZero o) :=
    Prod.ext (hs.trans (zeroSliceHom_objZero v o).symm) (ht.trans (zeroSliceHom_objZero v o).symm)
  rw [closedCells.ofCell_one g hg]
  unfold closedCells.ofLoop
  refine Eq.trans ?_ (congrArg SSet.π₀.mk
    (objMap_loopToRel_point v o g' hs ht hγ)).symm
  exact hoPullback.π₀_mk_vertex_eq σ
    (SSet.Edge.mk (γs.edge, γt.edge) (Prod.ext γs.src_eq γt.src_eq)
      (Prod.ext γs.tgt_eq γt.tgt_eq))
    (Prod.ext hσs hσt) _ hγ

end HigherCat
