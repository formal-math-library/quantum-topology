import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.PointPrestack
import Canon.LanglandsStatement.LocalSystem
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.MonoidalFunctorModuleObjects
import Canon.Lemmas.InfinityCat.TensorOfUnit

/-!
# The base scheme, its point and the trivial line bundle

The de Rham prestack of `Spec k` has a section, local systems with values in the point have one,
and the structure sheaf of a prestack is its own powers; the zero sheaf is connective.

## Main results

* `LanglandsStatement.BasePoint.baseSection`: the point of `(Spec k)_dR`.
* `LanglandsStatement.BasePoint.nonempty_point_localSystems`: a point of `LS` for the point.
* `LanglandsStatement.BasePoint.exists_object_pullback`: the sheaves pulled back from the point
  are sheaves of objects over the empty family.
* `LanglandsStatement.BasePoint.isTensorOf_structureSheaf`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack

namespace LanglandsStatement.BasePoint

variable {k : Type u} [CommRing k]

/-- The functor that gives each algebra its point of `Spec k`. -/
def pointFunctor (k : Type u) [CommRing k] :
    CommAlgCat.{u} k ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))).Elements where
  obj R := ⟨R, Over.mkIdTerminal.from _⟩
  map g := CategoryOfElements.homMk _ _ g (Over.mkIdTerminal.hom_ext _ _)
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

variable (k) in
/-- The point of the de Rham prestack of `Spec k`. -/
def baseSection : point k ⟶ schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (pointFunctor k)) (𝟙 _))
      (by rintro d _ ⟨a, rfl⟩; exact rfl))
    rfl)

/-- With values in the point there is a point of `LS`. -/
theorem nonempty_point_localSystems (X : Over (Spec (CommRingCat.of k))) :
    Nonempty (point k ⟶ localSystems X (point k)) := by
  have key : ∀ {U : Over (animatedAlgebras k)} (a b : U ⟶ (point k).obj), a = b :=
    fun a b => Over.OverMorphism.ext
      ((Category.comp_id a.left).symm.trans ((Over.w a).trans ((Over.w b).symm.trans
        (Category.comp_id b.left))))
  have : ∀ n, IsIso ((localSystems X (point k)).proj.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun (x : InfinityCat.MappingSimplex _ _ n)
        (y : InfinityCat.MappingSimplex _ _ n)
        (h : SSet.yonedaEquiv x.base = SSet.yonedaEquiv y.base) =>
      InfinityCat.MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective h) (key _ _),
      fun σ => ⟨InfinityCat.MappingSimplex.mk (SSet.yonedaEquiv.symm σ)
        (Over.homMk ((InfinityCat.arrowsOut _).obj _).hom (Category.comp_id _)),
        Equiv.apply_symm_apply _ _⟩⟩
  let e := @asIso _ _ _ _ (localSystems X (point k)).proj (NatIso.isIso_of_isIso_app _)
  exact ⟨ObjectProperty.homMk (Over.homMk e.inv e.inv_hom_id)⟩

variable [Algebra ℚ k]

/-- The zero sheaf is connective. -/
theorem isConnectiveSheaf_zeroSheaf (Y : Prestack k) : IsConnectiveSheaf Y (zeroSheaf Y) := by
  intro y a i _
  have he : tupleOf ((evaluation Y y ≫ (DerivedGeometry.Mod _).ι).app _ (zeroSheaf Y).1) =
      zeroSemifreeTuple (algebraOf ((dgPoints.algebra Y).app _ y)) :=
    congrArg tupleOf (evaluation_zeroSheaf Y y)
  revert a
  rw [he]
  intro a x _
  rw [show x = 0 from Finsupp.ext fun i : PEmpty => i.elim]
  exact zero_mem _

/-- A tensor product of copies of the structure sheaf is the structure sheaf. -/
theorem isTensorOf_structureSheaf (Y : Prestack k) {n : ℕ}
    (x : Fin n → (QCohTensor Y : SSet.{u + 1}) _⦋0⦌) (hx : ∀ i, x i = (structureSheaf Y).1) :
    InfinityCat.IsTensorOf (qcohProj Y) x (structureSheaf Y).1 := by
  have := quasicategory_dgAlgebra k
  refine (congrArg (fun y => InfinityCat.IsTensorOf (qcohProj Y) y _) ?_).mp
    ((isUnitVertex_structureSheaf Y).isTensorOf_const
      (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
        Y).isCoCartesianFibration n)
  exact funext fun i => (hx i).symm

/-- A sheaf pulled back from the point is the marked sheaf of an object over the empty family of
`QCoh(Y)`, as tensored over `QCoh(pt)`. -/
theorem exists_object_pullback (Y : Prestack k) (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    ∃ b : (tensoredUnderlying (associativeMonoidal (qcohProj (point k)))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcohProj Y))
          (monoidalPullback (toPoint Y))) : SSet.{u + 1}) _⦋0⦌,
      (leftModuleOfFunctor.source (associativeMonoidal (qcohProj Y)) (monoidalPullback (toPoint Y)) ≫
        Limits.pullback.fst _ _).app _ b.1 = (Prestack.pullback (toPoint Y)).app _ s.1 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := isSymmetricMonoidal_qcohProj hq (point k)
  have hp := (InfinityCat.isDeltaMonoidal_associativeMonoidal
    (qcohProj (point k))).isCoCartesianFibration
  obtain ⟨v, hv₁, hv₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (qcohProj (point k)) (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌) s.1
    (NDelta.corolla 1) (((vertex_mem_fibre_iff _ _ _).1 s.2).trans cut_corolla.symm)
  obtain ⟨b, hb⟩ := (isMonoidalFunctor_monoidalPullback hq
    (toPoint Y)).exists_tensoredUnderlying_object hp ⟨v, (vertex_mem_fibre_iff _ _ _).2 hv₂⟩
  refine ⟨b, (congrArg ((Limits.pullback.fst (qcohProj Y) (NDelta.cut.{u + 1} 1)).app _) hb).trans
    ?_⟩
  rw [← NatTrans.comp_app_apply, monoidalPullback_fst, NatTrans.comp_app_apply, hv₁]

end LanglandsStatement.BasePoint

end
