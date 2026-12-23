import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.LanglandsStatement.RankOne.ImageExists
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.EigenClause

/-!
# Points of local systems with affine diagonal

A point of a prestack with affine diagonal has affine path replacement, so it has a skyscraper,
and when the local systems have affine diagonal a Fourier transform sends the skyscraper at any
of their points to an eigen line bundle.

## Main results

* `DerivedGeometry.Prestack.isAffineMorphism_pathReplacement_proj_point`: affineness.
* `DerivedGeometry.Prestack.exists_isSkyscraper_of_hasAffineDiagonal`: the skyscraper.
* `LanglandsStatement.HasPoincareKernel.isEigenLineBundle_of_hasAffineDiagonal`: the eigen clause.
* `LanglandsStatement.HasPoincareKernel.pointClauses_of_hasAffineDiagonal`: all that the theorem on
  the transform in rank one says at a point.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- A point of a prestack with affine diagonal has affine path replacement. -/
theorem isAffineMorphism_pathReplacement_proj_point (hY : HasAffineDiagonal Y.proj)
    (σ : point k ⟶ Y) : IsAffineMorphism (dgPointsMap (pathReplacement.proj σ)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨o, ho⟩ := animatedAlgebras.exists_isStronglyInitial k
  exact isAffineMorphism_pathReplacement_proj σ (isEquivalence_toAnimated k) hY ⟨o, ho⟩

/-- Every point of a prestack with affine diagonal has a skyscraper. -/
theorem exists_isSkyscraper_of_hasAffineDiagonal (hY : HasAffineDiagonal Y.proj)
    (σ : point k ⟶ Y) : ∃ s, IsSkyscraper σ s :=
  exists_isSkyscraper_of_isAffineMorphism (isAffineMorphism_pathReplacement_proj_point hY σ)

end DerivedGeometry.Prestack

namespace LanglandsStatement

open ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- **Skyscrapers go to eigen line bundles** when the local systems have affine diagonal. -/
theorem HasPoincareKernel.isEigenLineBundle_of_hasAffineDiagonal
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) (hLS : HasAffineDiagonal (localSystems X Z).proj)
    {σ : Prestack.point k ⟶ localSystems X Z}
    {s : (Prestack.QCoh (localSystems X Z) : SSet.{u + 1}) _⦋0⦌} (hs : Prestack.IsSkyscraper σ s)
    {d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.IsImageOf F s d) : IsEigenLineBundle L a m σ d :=
  hF.isEigenLineBundle_of_isAffineMorphism
    (Prestack.isAffineMorphism_pathReplacement_proj_point hLS σ) hs h

/-- A Fourier transform is linear over the sheaves on the point. -/
theorem HasPoincareKernel.isLinearFunctor
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) :
    InfinityCat.IsLinearFunctor (InfinityCat.associativeMonoidal (Prestack.pointMonoidal k))
      (Prestack.tensoredQCohAlgebra (localSystems X Z))
      (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F := by
  obtain ⟨Φ, K, -, -, rfl⟩ := hF
  exact (InfinityCat.vertex_mem_linearFunctors_iff _).1 (Φ.app _ K).2.1

/-- **At a point of local systems with affine diagonal**: the skyscraper exists, a Fourier
transform has an image of it, and every image is an eigen line bundle. -/
theorem HasPoincareKernel.pointClauses_of_hasAffineDiagonal
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) (hLS : HasAffineDiagonal (localSystems X Z).proj)
    (σ : Prestack.point k ⟶ localSystems X Z) :
    (∃ s, Prestack.IsSkyscraper σ s) ∧
      ∀ s, Prestack.IsSkyscraper σ s →
        (∃ d, Prestack.IsImageOf F s d) ∧
          ∀ d, Prestack.IsImageOf F s d → IsEigenLineBundle L a m σ d :=
  ⟨Prestack.exists_isSkyscraper_of_hasAffineDiagonal hLS σ, fun s hs =>
    ⟨Prestack.exists_isImageOf hF.isLinearFunctor s,
      fun _ h => hF.isEigenLineBundle_of_hasAffineDiagonal hLS hs h⟩⟩

end LanglandsStatement

end
