import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalModules

/-!
# Points in reductions along maps of prestacks

A map of prestacks in groupoids carries algebras with points in their reductions to such points,
and on dg points it is the map of de Rham prestacks.  So the values of the pullback of a crystal
at these points are its values at the images.

## Main definitions and results

* `LanglandsTheory.CrystalPoint.mapPoints`.
* `LanglandsTheory.CrystalPoint.valueTuple_pullback_deRhamMap`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k}
  (Φ : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- The image of an algebra with a point in its reduction. -/
@[simps]
def mapPoints : CrystalPoint X ⥤ CrystalPoint Y where
  obj z := ⟨z.alg, Φ.obj z.pt, (Φ.w_obj z.pt).trans z.p_pt⟩
  map {z w} f := ⟨f.alg, Φ.map f.pt, by
    have h := CategoryTheory.Functor.congr_hom Φ.w f.pt
    rw [Functor.comp_map] at h
    rw [h, f.p_pt]
    simp [Category.assoc]⟩
  map_id z := Hom.ext rfl (Φ.toFunctor.map_id z.pt)
  map_comp f g := Hom.ext rfl (Φ.toFunctor.map_comp f.pt g.pt)

/-- On dg points a map of prestacks is the map of de Rham prestacks. -/
theorem toDgPoints_mapPoints :
    toDgPoints X ≫ dgPointsMap (ClassicalPrestack.deRhamMap Φ) =
      nerveMap (mapPoints Φ) ≫ toDgPoints Y := by
  have hX := Prestack.isPullback_dgPoints X.deRham
  have hY := Prestack.isPullback_dgPoints Y.deRham
  refine hY.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (toDgPoints X ≫ ·)
      (show dgPointsMap (ClassicalPrestack.deRhamMap Φ) ≫ dgPoints.point Y.deRham =
          dgPoints.point X.deRham ≫ Hom.points (ClassicalPrestack.deRhamMap Φ) by
        simp only [dgPointsMap, dgPoints.point, Subcomplex.lift_ι_assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerRight_fst])).trans
      (Eq.trans ?_ (congrArg (nerveMap (mapPoints Φ) ≫ ·)
        (hY.lift_fst _ _ (toDeRham_proj Y))).symm)
    refine ((reassoc_of% hX.lift_fst _ _ (toDeRham_proj X))
      (Hom.points (ClassicalPrestack.deRhamMap Φ))).trans ?_
    refine (isPullback_fibreProduct Y.pointsProjection
      (animatedAlgebras.reducedPiZero k)).hom_ext ?_ ?_
    · refine Eq.trans ?_ (congrArg (nerveMap (mapPoints Φ) ≫ ·)
        ((isPullback_fibreProduct _ _).lift_fst _ _ (nerveMap_toPoint_proj Y))).symm
      exact congrArg (· ≫ ClassicalPrestack.pointsMap Φ)
        ((isPullback_fibreProduct _ _).lift_fst _ _ (nerveMap_toPoint_proj X))
    · exact (toDeRham_proj X).trans (congrArg (nerveMap (mapPoints Φ) ≫ ·)
        ((isPullback_fibreProduct _ _).lift_snd _ _ (nerveMap_toPoint_proj Y))).symm
  · rw [Category.assoc, Category.assoc]
    exact (hX.lift_snd _ _ (toDeRham_proj X)).trans (congrArg (nerveMap (mapPoints Φ) ≫ ·)
      (hY.lift_snd _ _ (toDeRham_proj Y))).symm

/-- The dg point of the image is the image of the dg point. -/
theorem dgPoint_mapPoints (z : CrystalPoint X) :
    (dgPointsMap (ClassicalPrestack.deRhamMap Φ)).app _ (dgPoint z) =
      dgPoint ((mapPoints Φ).obj z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (toDgPoints_mapPoints Φ) (op ⦋0⦌))
    (nerveEquiv.symm z)).trans (congrArg ((toDgPoints Y).app (op ⦋0⦌))
      (ComposableArrows.ext₀ (G := nerveEquiv.symm ((mapPoints Φ).obj z)) rfl))

/-- **The values of a pullback at a point are those at its image.** -/
theorem valueTuple_pullback_deRhamMap (F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (z : CrystalPoint X) :
    valueTuple X.deRham ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F)
        (dgPoint z) =
      valueTuple Y.deRham F (dgPoint ((mapPoints Φ).obj z)) := by
  rw [valueTuple_pullback, dgPoint_mapPoints]

/-- Where the values at the image have no homology in a degree neither has the pullback. -/
theorem homologyVanishes_pullback_deRhamMap {F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {z : CrystalPoint X} {n : ℤ}
    (h : ∀ a, ((valueTuple Y.deRham F (dgPoint ((mapPoints Φ).obj z))).obj
      a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple X.deRham ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F)
      (dgPoint z)).obj a).toDGModule.HomologyVanishes n := by
  rw [valueTuple_pullback_deRhamMap]
  exact h

/-- **A pullback is connective where the crystal is connective at the image.** -/
theorem isConnectiveAt_pullback_deRhamMap {F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    {z : CrystalPoint X} (h : IsConnectiveAt F ((mapPoints Φ).obj z)) :
    IsConnectiveAt ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) z :=
  fun a n hn => homologyVanishes_pullback_deRhamMap Φ (fun b => h b n hn) a

end LanglandsTheory.CrystalPoint

end
