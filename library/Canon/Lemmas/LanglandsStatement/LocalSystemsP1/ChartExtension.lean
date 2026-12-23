import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ProductUniversal
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartConnection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.GluedMap

/-!
# The family of local systems of the universal connection

Let `F` be a functor of points with a natural unit on reduced algebras, whose de Rham prestack is
the extension of a diagram of points over discrete algebras.  The universal connection extends
from the points of `[g/G]` to the stack quotient and, transposed, gives a family of local systems
on `F` parametrised by it.  Along the origin this family is trivial, as it is so on the points of
the classifying prestack.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_chartFamily`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry InfinityCat
open Simplicial Opposite SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T T' : Over S}

/-- The adjunct of a map restricted in the source is the restricted adjunct. -/
theorem uncurry_comp_left (g : T' ⟶ T) (f : T ⟶ mappingFibration N W) :
    (uncurry (g ≫ f)).left = pairsMap g.left (Over.w g) N.hom ≫ (uncurry f).left := by
  rw [← constTriple_adjunctMap, ← constTriple_adjunctMap, adjunctMap_comp, ← Category.assoc,
    constTriple_naturality, Category.assoc]

/-- When left fibrations are local along the constant triples, a map out of pairs is, up to
homotopy over the base, the adjunct of a map into the mapping object. -/
theorem exists_uncurry_areNaturallyEquivalentOver [SSet.Quasicategory S]
    (hT : SSet.leftFibrations T.hom) (hW : SSet.leftFibrations W.hom)
    (g : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ W) :
    ∃ f : T ⟶ mappingFibration N W,
      AreNaturallyEquivalentOver W.hom (uncurry f).left g.left := by
  let C : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ (arrowsOut N).obj T :=
    Over.homMk (constTriple T.hom N.hom) (constTriple_hom T.hom N.hom)
  have hC : SSet.IsLocalAlong C W := by
    have := hW.kanComplex_mapOver (Over.mk (pullback.snd T.hom N.hom ≫ N.hom)).hom
    have := hW.kanComplex_mapOver ((arrowsOut N).obj T).hom
    exact (SSet.isLocalAlong_iff_isEquivalence_precomp C W).2
      ((SSet.isEquivalence_iff_isWeakEquivalence _).2
        (isWeakEquivalence_precomp_constTriple T.hom hT N.hom W.hom))
  obtain ⟨a, ha⟩ := hC.exists_comp_areNaturallyEquivalentOver hW g
  refine ⟨ofAdjunct a, ?_⟩
  have : (uncurry (ofAdjunct a)).left = (C ≫ a).left := by
    rw [← constTriple_adjunctMap, adjunctMap_ofAdjunct]
    rfl
  rw [this]
  exact ha

end InfinityCat.mappingFibration

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
variable {F : CommAlgCat.{u} k ⥤ Type u} {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}

/-- **The family of the universal connection.** The universal connection gives a family of local
systems parametrised by the stack quotient of the Lie algebra, trivial along the origin and the
universal connection on the points of `[g/G]`. -/
theorem exists_chartFamily (φ : Ψ ⋙ F ⟶ reducedUnitsFunctor k)
    (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {BG Q : Prestack k}
    (η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj)
    (η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj)
    (hη : IsClassifyingStack k H η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hMaps : ∀ Y : Over (animatedAlgebras k : SSet.{u + 1}), SSet.leftFibrations Y.hom →
      IsDerivedStack (mappingFibration Y BG.obj))
    {D₀ : Over (animatedAlgebras k : SSet.{u + 1})}
    (i : D₀ ⟶ (ClassicalPrestack.ofFunctor F).deRham.obj)
    (hi : ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), SSet.leftFibrations V.hom →
      SSet.IsLocalAlong i V)
    (hd : ∀ d : D₀.left _⦋0⦌, ∃ A : CommAlgCat.{u} k, D₀.hom.app _ d =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)) :
    ∃ c : Q.obj ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj,
      AreNaturallyEquivalentOver BG.obj.hom (mappingFibration.uncurry (z ≫ c)).left
          (pullback.fst BG.obj.hom (ClassicalPrestack.ofFunctor F).deRham.obj.hom) ∧
        AreNaturallyEquivalentOver BG.obj.hom (mappingFibration.uncurry (η' ≫ c)).left
          (chartConnection φ hΨ ≫ η).left := by
  have := animatedAlgebras.quasicategory k
  let D := (ClassicalPrestack.ofFunctor F).deRham.obj
  have hD : SSet.leftFibrations D.hom := (ClassicalPrestack.ofFunctor F).deRham.property
  have hBG : SSet.leftFibrations BG.obj.hom := BG.property
  have hq := SSet.leftFibrations.isCoCartesianFibration hBG
  let ζ := ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H)
  have hloc' := (adjointQuotient k H).isLocalAlong_pairsMap_of_isUniversalMapTo hE
    (fun _ ↦ inferInstance) η' hη' hBG hMaps hD i hi hd
  have hloc := (ClassicalPrestack.classifying
    (affineGroupFunctor k H)).isLocalAlong_pairsMap_of_isUniversalMapTo hE
      (fun _ ↦ inferInstance) η hη hBG hMaps hD i hi hd
  obtain ⟨g, hg⟩ := hloc'.exists_comp_areNaturallyEquivalentOver hBG (chartConnection φ hΨ ≫ η)
  obtain ⟨c, hc⟩ := mappingFibration.exists_uncurry_areNaturallyEquivalentOver
    (N := D) Q.property hBG g
  -- on the points of the quotient prestack
  let P' := pairsMap η'.left (Over.w η') D.hom
  let P₀ := pairsMap ζ.left (Over.w ζ) D.hom
  let P := pairsMap η.left (Over.w η) D.hom
  have hconn : AreNaturallyEquivalentOver BG.obj.hom (mappingFibration.uncurry (η' ≫ c)).left
      (chartConnection φ hΨ ≫ η).left := by
    rw [mappingFibration.uncurry_comp_left]
    exact CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left P' hc) hg
  refine ⟨c, ?_, hconn⟩
  have hzero : P₀ ≫ (chartConnection φ hΨ).left = pullback.fst _ D.hom := by
    refine Eq.trans ?_ (zero_comp_chartConnection φ hΨ)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm).trans
        (pullback.lift_snd _ _ _).symm
  have h₀ : AreNaturallyEquivalentOver BG.obj.hom
      (mappingFibration.uncurry (ζ ≫ η' ≫ c)).left (pullback.fst _ D.hom ≫ η.left) := by
    rw [mappingFibration.uncurry_comp_left, ← hzero, Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left P₀ hconn
  have h₁ : AreNaturallyEquivalentOver BG.obj.hom
      (mappingFibration.uncurry (η ≫ z ≫ c)).left
      (mappingFibration.uncurry (ζ ≫ η' ≫ c)).left := by
    refine mappingFibration.areNaturallyEquivalentOver_uncurry hBG ?_
    exact areNaturallyEquivalentOver_comp_overHom (mappingFibration.leftFibrations_hom hBG) c hz
  let fst' : Over.mk (pullback.snd BG.obj.hom D.hom ≫ D.hom) ⟶ BG.obj :=
    Over.homMk (pullback.fst _ _) pullback.condition
  refine hloc.areNaturallyEquivalentOver hBG (f := mappingFibration.uncurry (z ≫ c))
    (f' := fst') ?_
  have hP : P ≫ pullback.fst BG.obj.hom D.hom = pullback.fst _ D.hom ≫ η.left :=
    pullback.lift_fst _ _ _
  change AreNaturallyEquivalentOver BG.obj.hom
    (P ≫ (mappingFibration.uncurry (z ≫ c)).left) (P ≫ pullback.fst BG.obj.hom D.hom)
  rw [hP, ← mappingFibration.uncurry_comp_left η (z ≫ c)]
  exact CatTransfer.areNaturallyEquivalentOver_trans hq h₁ h₀

end LanglandsStatement.ProjectiveLine
