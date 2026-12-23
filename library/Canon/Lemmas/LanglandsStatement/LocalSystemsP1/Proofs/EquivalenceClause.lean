import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TrivialisingCone
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.OverlapFamily
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedEquivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystemUnique

/-!
# The equivalence clause from the rigidified maps

The glued map out of the self-intersection of the origin is an equivalence once its rigidification
at the trivial torsor is one.  Its inverse then carries trivial local systems to the diagonal.

## Main result

* `LanglandsStatement.ProjectiveLine.exists_equivalence_trivialLocalSystem`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat InfinityCat.LeftLocalization Opposite

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The clause on the equivalence.**  The rigidified maps are those of all glued maps of
families on the overlap with the classical description of the universal connection. -/
theorem exists_equivalence_trivialLocalSystem (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG Q : Prestack k}
    {η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj}
    {η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj} {z : BG.obj ⟶ Q.obj}
    (hη : IsClassifyingStack k H η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hrig : ∀ (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k)
        (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
        (ε : Ψ ≅ CommAlgCat.nilradicalReduction k)
        (c : Q.obj ⟶ mappingFibration
          (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj BG.obj)
        (τ : BG.obj ⟶ (localSystems (projectiveLine k) BG).obj)
        (φ : pathFibreProduct z z ⟶ pathFibreProduct
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj)
          (mappingFibration.precomp
            (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) BG.obj)),
      AreNaturallyEquivalentOver BG.obj.hom (mappingFibration.uncurry (η' ≫ c)).left
        (chartConnection (Functor.whiskerRight ε.hom ((Scheme.schemePoints (CommRingCat.of k)).obj
          (pullback (chartIncl k 0) (chartIncl k 1))) ≫ overlapUnit k) hΨ ≫ η).left →
      (mappingFibration.uncurry τ).left =
        pullback.fst BG.obj.hom (schemeDeRham (projectiveLine k)).obj.hom →
      φ ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst z z ≫ τ ≫
        mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) BG.obj →
      φ ≫ pathFibreProduct.snd _ _ = pathFibreProduct.snd z z ≫ τ ≫
        mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) BG.obj →
      (∃ (F : BG.obj.left ⊗ Δ[1] ⟶ (mappingFibration
            (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj BG.obj).left)
        (L : (pathFibreProduct z z).left ⊗ Δ[1] ⟶ SSet.VerticalPath (mappingFibration
            (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj BG.obj).hom),
        SSet.ι₀ ≫ F = (z ≫ c).left ∧
          SSet.ι₁ ≫ F = ((τ ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k 0)) BG.obj) ≫
            mappingFibration.precomp
              (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj).left ∧
          F ≫ (mappingFibration (schemeDeRham (pullback (chartIncl k 0) (chartIncl k 1))).obj
            BG.obj).hom = fst _ _ ≫ BG.obj.hom ∧
          L ≫ SSet.VerticalPath.source _ = (pathFibreProduct.fst z z).left ▷ Δ[1] ≫ F ∧
          L ≫ SSet.VerticalPath.target _ = (pathFibreProduct.snd z z).left ▷ Δ[1] ≫ F ∧
          (SSet.ι₀ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev _ = pathFibreProduct.homotopy z z ≫ c.left ∧
          (SSet.ι₁ ≫ L) ▷ Δ[1] ≫ SSet.VerticalPath.ev _ =
            φ.left ▷ Δ[1] ≫ pathFibreProduct.homotopy _ _) →
      ∀ (m : pathFibreProduct (pathFibreProduct.fst z z)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj) ⟶
          pathFibreProduct
            (pathFibreProduct.fst
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.fst (chartIncl k 0) (chartIncl k 1))) BG.obj)
              (mappingFibration.precomp
                (chartDeRhamMap (pullback.snd (chartIncl k 0) (chartIncl k 1))) BG.obj) ≫
              mappingFibration.evalSection (pointSection (chartLineOne k)) BG.obj)
            (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
              Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj)),
      m ≫ pathFibreProduct.fst _ _ = pathFibreProduct.fst _ _ ≫ φ →
      m ≫ pathFibreProduct.snd _ _ = pathFibreProduct.snd _ _ →
      (m.left ▷ Δ[1]) ≫ pathFibreProduct.homotopy _ _ = pathFibreProduct.homotopy _ _ →
      IsEquivalenceOver (pathFibreProduct (pathFibreProduct.fst z z) _).hom
        (pathFibreProduct _ _).hom m.left) :
    ∃ e : (localSystems (projectiveLine k) BG).obj ⟶ pathFibreProduct z z,
      IsEquivalenceOver (localSystems (projectiveLine k) BG).obj.hom (pathFibreProduct z z).hom
        e.left ∧
      ∀ τ : BG.obj ⟶ (localSystems (projectiveLine k) BG).obj,
        AreNaturallyEquivalentOver BG.obj.hom
            (pullback.map BG.obj.hom (schemeDeRham (projectiveLine k)).obj.hom
              (localSystems (projectiveLine k) BG).obj.hom
              (schemeDeRham (projectiveLine k)).obj.hom τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
              (universalLocalSystem (projectiveLine k) BG).left)
            (pullback.fst BG.obj.hom (schemeDeRham (projectiveLine k)).obj.hom) →
          AreNaturallyEquivalentOver (pathFibreProduct z z).hom (τ ≫ e).left
            (pathFibreProduct.lift (𝟙 BG.obj) (𝟙 BG.obj) rfl).left := by
  have hBG : SSet.leftFibrations BG.obj.hom := BG.property
  have hQ : SSet.leftFibrations Q.obj.hom := Q.property
  obtain ⟨Ψ, hΨ, ε, c, hc, hc'⟩ := exists_overlapFamily k η η' z hη hη' hz
  obtain ⟨τ, φ, g, hτ, hφ₀, hφ₁, -, -, hg, hd, -, hdata⟩ :=
    exists_gluedMap (IsPullback.of_hasPullback (chartIncl k 0) (chartIncl k 1))
      (range_chartIncl_union k) BG (restricts_unitArrows_of_isDerivedStack hT hη.2.1) hQ z c hc
  refine exists_isEquivalenceOver_trivialLocalSystem (projectiveLine k) BG
    (pathFibreProduct.leftFibrations_hom _ _ hBG hBG hQ) g (hg ?_)
    (pathFibreProduct.lift (𝟙 BG.obj) (𝟙 BG.obj) rfl) hd
  exact isEquivalenceOver_of_rigidified_one hQ z η hτ φ hφ₀
    (fun w => exists_cone_of_descentCone hη.2.1 hη'.2.1
      (fun N hN => isDerivedStack_mappingFibration_of_isEquivalence hT hN hη.2.1)
      _ _ z η (fun w => exists_descentCone_torsor hT H hη w) w)
    (hrig Ψ hΨ ε c τ φ hc' hτ hφ₀ hφ₁ hdata)

end LanglandsStatement.ProjectiveLine
