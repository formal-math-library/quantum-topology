import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.ModuleObjectSource

/-!
# A sheaf has an image under a map of sheaves tensored over the point

Every sheaf on a prestack is the sheaf of an object over the empty family of its quasi-coherent
sheaves as tensored over `QCoh(pt)`, so a functor linear over `QCoh(pt)` takes it to some sheaf.

## Main results

* `DerivedGeometry.Prestack.exists_tensoredUnderlying_sheaf_eq`: the object of a sheaf.
* `DerivedGeometry.Prestack.exists_isImageOf`: the image.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W : Prestack k}

/-- Every sheaf on `Y` is the sheaf of an object over the empty family. -/
theorem exists_tensoredUnderlying_sheaf_eq (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ b : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) _⦋0⦌,
      (tensoredQCoh.sheaf Y).app _ b.1 = s.1 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq (point k)
  obtain ⟨v, hv₁, hv₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (qcohProj Y) (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌) s.1
    (NDelta.corolla 1) (((vertex_mem_fibre_iff _ _ _).1 s.2).trans cut_corolla.symm)
  obtain ⟨b, hb⟩ := exists_tensoredUnderlying_source_eq
    (InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj (point k)))
    (InfinityCat.isDeltaMonoidal_associativeMonoidal (qcohProj Y))
    (isMonoidalFunctor_monoidalPullback hq (toPoint Y)).1 ⟨v, (vertex_mem_fibre_iff _ _ _).2 hv₂⟩
  exact ⟨b, (congrArg ((Limits.pullback.fst (qcohProj Y) (NDelta.cut.{u + 1} 1)).app _) hb).trans
    hv₁⟩

/-- The sheaf of an object lies over the cut of its base with the marked vertex added. -/
theorem sheaf_comp_qcohProj (Y : Prestack k) : tensoredQCoh.sheaf Y ≫ qcohProj Y =
    ((tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) ≫ NDelta.addMarked) ≫
        NDelta.cut.{u + 1} 1 := by
  have := quasicategory_dgAlgebra k
  have hf := (isMonoidalFunctor_monoidalPullback (isCoCartesianFamily_moduleFamilyProj k)
    (toPoint Y)).1
  have hb : leftModuleOfFunctor.source (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) ≫ associativeMonoidal (qcohProj Y) =
        (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) ≫ NDelta.addMarked := by
    rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp,
      selfTensored.toBase, Category.assoc, ← reassoc_of% Limits.pullback.condition,
      reassoc_of% hf]
    rfl
  exact (Category.assoc _ _ _).trans
    ((congrArg (leftModuleOfFunctor.source (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) ≫ ·) Limits.pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ NDelta.cut.{u + 1} 1) hb)))

/-- The sheaves of the objects over the empty family are sheaves on `Y`. -/
theorem range_sheaf_le (Y : Prestack k) :
    Subcomplex.range ((tensoredUnderlying (associativeMonoidal (pointMonoidal k))
        (tensoredQCohAlgebra Y)).ι ≫
      tensoredQCoh.sheaf Y) ≤ QCoh Y := by
  refine range_le_fibre _ _ _ ?_
  rw [Category.assoc, sheaf_comp_qcohProj]
  simp only [← Category.assoc]
  rw [show ((tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)).ι ≫
    tensoredQCohAlgebra Y) ≫ associativeMonoidal (pointMonoidal k) = SSet.const _ from
        (Category.assoc _ _ _).trans
      (fibre_ι_comp _ _)]
  rw [const_comp, const_comp]
  exact congrArg SSet.const
    ((congrArg ((NDelta.cut.{u + 1} 1).app _) (nerveMap_app_mk₀ _ _)).trans cut_corolla)

/-- The sheaf of an object over the empty family is a sheaf on `Y`. -/
theorem sheaf_mem_QCoh
    (b : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) _⦋0⦌) :
    (tensoredQCoh.sheaf Y).app _ b.1 ∈ (QCoh Y).obj (op ⦋0⦌) :=
  range_sheaf_le Y _ ⟨b, rfl⟩

/-- **A sheaf has an image** under a functor linear over `QCoh(pt)`. -/
theorem exists_isImageOf {F : tensoredQCoh Y ⟶ tensoredQCoh W}
    (hF : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
        (tensoredQCohAlgebra W) F)
    (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : ∃ d, IsImageOf F s d := by
  obtain ⟨b, hb⟩ := exists_tensoredUnderlying_sheaf_eq s
  exact ⟨⟨_, sheaf_mem_QCoh (hF.underlying.app _ b)⟩, hF, b, s, _, hb, rfl, ⟨Iso.refl _⟩,
    ⟨Iso.refl _⟩⟩

end DerivedGeometry.Prestack
