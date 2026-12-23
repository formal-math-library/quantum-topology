import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibres
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ZeroFibre

/-!
# Deformations over the zero module

When `K ⊕ M ⟶ K` is an isomorphism, a point over `K` deforms uniquely over `M`; so the
deformations have sections.

## Main results

* `LanglandsSpectral.isWeakEquivalence_toUnit_moduleFibre_of_isIso`.
* `LanglandsSpectral.subsingleton_π₀_moduleFibre_of_isZero`.
* `LanglandsSpectral.exists_deformationsSection`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k}
  {σ : Y.points _⦋0⦌}

/-- The augmentation of an extension by a zero module is an isomorphism. -/
theorem isIso_simplicialAugmentation_app {M : SimplicialObject (ModuleCat.{u} K)}
    (hM : IsZero M) : IsIso ((simplicialAugmentation K).app M) := by
  have h : ∀ d, IsIso (((simplicialAugmentation K).app M).app d) := fun d => by
    have := ModuleCat.subsingleton_of_isZero (hM.obj d)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨fun x y e => TrivSqZeroExt.ext e (Subsingleton.elim _ _),
      fun a => ⟨TrivSqZeroExt.inl a, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The edge of the augmentation path is the edge of the augmentation. -/
theorem augmentationPath_edge (M : SimplicialObject (ModuleCat.{u} K)) :
    (augmentationPath M).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      ((nerve.edgeMk ((simplicialAugmentation K).app M)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  have h : lift (SSet.const (moduleVertex M)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      nerveHomotopy (simplicialAugmentation K) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k = augmentationPath M := by
    refine Eq.trans ?_ (congrArg (lift (𝟙 (Δ[1] : SSet.{u + 1}))
      (SSet.const (moduleVertex M)) ≫ ·) (MonoidalClosed.uncurry_curry
        ((β_ (Δ[1] : SSet.{u + 1}) (nerve (SimplicialObject (ModuleCat.{u} K)))).hom ≫
          nerveHomotopy (simplicialAugmentation K) ≫
            animatedAlgebras.ofSimplicialAlgebraFunctor k))).symm
    rw [← Category.assoc (lift _ _) (β_ _ _).hom]
    exact congrArg (· ≫ _) (hom_ext _ _ (by simp) (by simp))
  rw [← h, ← Category.assoc, SSet.yonedaEquiv_comp]
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
    (component_nerveHomotopy (simplicialAugmentation K) M)

/-- **Invertible augmentations deform uniquely.** -/
theorem isWeakEquivalence_toUnit_moduleFibre_of_isIso (hσ : Y.proj.app _ σ = pointVertex K)
    (M : SimplicialObject (ModuleCat.{u} K)) [IsIso ((simplicialAugmentation K).app M)] :
    HigherCat.IsWeakEquivalence (toUnit (moduleFibre (deformationsOver K Y σ) M)) := by
  have hY := Y.property
  have := animatedAlgebras.quasicategory k
  let e : SSet.Edge (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) :
      (Δ[1] : SSet.{u + 1}) _⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _))
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have := mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hY (augmentationPath_one M)
    e (leftAnodyne_vertexZero 1) (isInvertibleEdge_of_edge_eq
      (f := (nerve.edgeMk ((simplicialAugmentation K).app M)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)) ?_
      ((isInvertibleEdge_edgeMk_of_isIso _).map _))
  · exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
      (deformationFibreIso M hσ).hom)).2 (relFibre.isWeakEquivalence_toUnit
        (augmentationPath_one M) (deformationPoint hσ) hY this)
  · exact (augmentationPath_edge M).symm

/-- Over a zero module there is one class of deformations. -/
theorem subsingleton_π₀_moduleFibre_of_isZero (hσ : Y.proj.app _ σ = pointVertex K)
    {M : SimplicialObject (ModuleCat.{u} K)} (hM : IsZero M) :
    Subsingleton (SSet.π₀ (moduleFibre (deformationsOver K Y σ) M)) :=
  have := isIso_simplicialAugmentation_app hM
  have : Subsingleton (SSet.π₀ (𝟙_ SSet.{u + 1})) :=
    have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u + 1}
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.bijective_mapπ₀.2.subsingleton
  (isWeakEquivalence_toUnit_moduleFibre_of_isIso hσ M).bijective_mapπ₀.1.subsingleton

/-- **The deformations have a section.** -/
theorem exists_deformationsSection (hσ : Y.proj.app _ σ = pointVertex K) :
    Nonempty (Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶
      deformationsOver K Y σ) := by
  let M : SimplicialObject (ModuleCat.{u} K) :=
    (Functor.const _).obj (ModuleCat.of K PUnit.{u + 1})
  have hM : IsZero M := Functor.isZero _ fun _ =>
    ModuleCat.isZero_of_subsingleton (ModuleCat.of K PUnit.{u + 1})
  have := isIso_simplicialAugmentation_app hM
  obtain ⟨c, -⟩ := (isWeakEquivalence_toUnit_moduleFibre_of_isIso hσ M).bijective_mapπ₀.2
    (SSet.π₀.mk PUnit.unit)
  obtain ⟨y, -⟩ := SSet.π₀.mk_surjective c
  obtain ⟨s, -⟩ := exists_moduleSection (leftFibrations_deformationsOver hσ) hM y
  exact ⟨s⟩

end LanglandsSpectral

end
