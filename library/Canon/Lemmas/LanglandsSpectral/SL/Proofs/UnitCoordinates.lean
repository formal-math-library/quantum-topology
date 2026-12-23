import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleCoordinateCriterion
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleLoci
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ClassicalScalars
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LineBundleTrivialisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartCover
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSheaves

/-!
# Coordinates of the unit from functions with affine loci

Functions on the points of a prestack with affine diagonal and a finite affine cover, whose loci
among the classical points are affine and cover the field points, are ample coordinates of the
unit: on a quasi-affine scheme the structure sheaf is ample.

See more: Stacks Project, Tag 01QE.

## Main results

* `LanglandsSpectral.nonempty_ampleCoordinates_unit`: the coordinates.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations
open DerivedGeometry DerivedGeometry.PerfectStacks DerivedGeometry.Prestack
open scoped MonObj

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X))
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hdiag : HasAffineDiagonal X.proj)
  [Preadditive (HomotopyQCoh X hY)] [MonoidalPreadditive (HomotopyQCoh X hY)]
  [HasShift (HomotopyQCoh X hY) ℤ] [HasZeroObject (HomotopyQCoh X hY)]
  [∀ n : ℤ, (shiftFunctor (HomotopyQCoh X hY) n).Additive]
  [Pretriangulated (HomotopyQCoh X hY)]
  [∀ Z : HomotopyQCoh X hY, (tensorRight Z).CommShift ℤ]
  [∀ Z : HomotopyQCoh X hY, (tensorRight Z).IsTriangulated]
  [HasShift (hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))
  (LC : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ HomotopyQCoh X hY) [LC.CommShift ℤ]
  (hLC : LC = underlyingToColours (qcohTensorCategory X hY))

/-- **Functions with affine covering loci are ample coordinates of the unit.** -/
theorem nonempty_ampleCoordinates_unit
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj) {J : Type (u + 1)}
    (f : J → ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, schemeRing y)
    (hf : ∀ j {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y.1.1 z.1.1),
      edgeRes e (f j y) = f j z)
    (haff : ∀ j, IsAffineSubprestack
      {y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌ | IsUnit (f j y.1)})
    (hfield : ∀ y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌,
      IsField (algebraOf ((classicalDGPoints.algebra X).app _ y)).1.zeroHomology →
        ∃ j, IsUnit (f j y.1))
    {L : HomotopyQCoh X hY} (i : L ≅ 𝟙_ (HomotopyQCoh X hY)) :
    Nonempty (AmpleCoordinates (schemeChartSheaves hY hT hdiag φ LC hLC) L) := by
  let S := schemeChartSheaves hY hT hdiag φ LC hLC
  let P := fun j => {y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌ | IsUnit (f j y.1)}
  obtain ⟨t, -, hcover⟩ := exists_finset_chart_cover hT hdiag hcov (fun _ => True) fun y hy => by
    obtain ⟨n, c, hc, hfd⟩ := exists_dgPoints_cover hT hcov
    obtain ⟨l, e⟩ := hfd y.1.1 ((isField_schemeRing_iff y).1 hy.2)
    exact ⟨⟨c l, hc l⟩, trivial, e⟩
  choose o res hcomp hopen using fun j =>
    exists_classicalLocus_origin hT hdiag (P := P j) (haff j)
  let gen : ∀ a, 𝟙_ (HomotopyQCoh X hY) ⟶ L ⊗ S.obj a :=
    fun a => η[S.obj a] ≫ (λ_ (S.obj a)).inv ≫ i.inv ▷ S.obj a
  have hgen : ∀ a, generatorMap (gen a) = (λ_ (S.obj a)).inv ≫ i.inv ▷ S.obj a := fun a => by
    simp only [generatorMap, gen, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange, leftUnitor_inv_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, ← leftUnitor_inv_naturality_assoc, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  exact ⟨{
    cover := t
    exists_mem_cover := hcover
    gen := gen
    isIso_gen := fun a _ => by rw [hgen]; infer_instance
    Index := J
    locus := fun j => classicalLocus (P j)
    origin := o
    resOrigin := res
    locus_subset := fun j y h => h.1
    degree := fun _ => 1
    degree_pos := fun _ => one_pos
    coeff := fun j a => f j a.1
    mem_locus_iff := fun j a _ y hyc hy => by
      refine ⟨fun h => (congrArg IsUnit (hf j hy.some)).mpr h.2,
        fun h => ⟨hyc, (congrArg IsUnit (hf j hy.some)).mp h⟩⟩
    exists_mem_locus := exists_mem_classicalLocus hT hdiag hfield
    coeff_compat := fun j a _ b _ w ha hb ra rb hra hrb x h => by
      have e : ∀ (c : (schemeChartSystem hT hdiag).Chart) (r : S.obj c ⟶ S.obj w), η[S.obj c] ≫ r =
        η[S.obj w] →
          gen c ≫ L ◁ r = η[S.obj w] ≫ (λ_ (S.obj w)).inv ≫ i.inv ▷ S.obj w := by
        intro c r hr
        simp only [gen, Category.assoc]
        rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc, reassoc_of% hr]
      have h1 : gen a ≫ L ◁ (ra ≫ mulBy (show 𝟙_ _ ⟶ S.obj w from S.sectionsEquiv w x)) =
          (show 𝟙_ _ ⟶ S.obj w from S.sectionsEquiv w x) ≫
            (λ_ (S.obj w)).inv ≫ i.inv ▷ S.obj w := by
        have hη : η[S.obj w] ≫ mulBy (show 𝟙_ _ ⟶ S.obj w from S.sectionsEquiv w x) =
            (show 𝟙_ _ ⟶ S.obj w from S.sectionsEquiv w x) :=
          (comp_mulBy _ _).trans (mul_one (S.sectionsEquiv w x))
        rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (e a ra hra), ← whisker_exchange,
          ← leftUnitor_inv_naturality_assoc, reassoc_of% hη]
      have h2 : (S.sectionsEquiv w x : Sections (S.obj w)) = 1 := by
        have := (h1.symm.trans h.symm).trans (e b rb hrb)
        exact (cancel_mono ((λ_ (S.obj w)).inv ≫ i.inv ▷ S.obj w)).1 this
      have hx : x = 1 := (S.sectionsEquiv w).injective (h2.trans (map_one _).symm)
      rw [hx, one_pow, one_mul]
      exact (hf j ha.some).trans (hf j hb.some).symm
    resOrigin_comp := fun j => hcomp j
    exists_open_locus := fun j => hopen j }⟩

end LanglandsSpectral

end
