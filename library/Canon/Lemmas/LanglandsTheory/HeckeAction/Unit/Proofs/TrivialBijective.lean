import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.CurvePoints
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ProjectionDescent
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.SectorSheaves
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialGerbe
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.SectionBijective

/-!
# Pullback along trivial modifications on supported sheaves fixed by the sign

The chains over the projection are a section of the gerbe over them of roots at the start, and
this gerbe is the locus of trivial modifications.  So pullback along trivial modifications is
bijective on the maps out of a sheaf supported there into one, when the sign before all
modifications fixes both.

See more: Gaitsgory's outline for GL(2), the unit of the spherical category.

## Main results

* `LanglandsTheory.bijective_sheafPullback_trivialFibreMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad SSet LanglandsSpectral
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo valueTuple)

noncomputable section

namespace LanglandsTheory

open Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The chains on the curve over the Hecke map, among those of all outputs. -/
abbrev actedInclusion :=
  Hecke.curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (UnitLocus.actingOperation.{u} n)

/-- The morphism of the gerbe to the chains over the Hecke map. -/
abbrev trivialGerbeMap : (squareRootGerbe (lineAtCut (modifiedFunctor L n)
      (GlobalCut.start (UnitLocus.actingOperation.{u} n)))).toBasedCategory ⥤ᵇ
    (chainPrestack χ hχ hG (actedOperation.{u} n)).toBasedCategory :=
  (updatedModified L n).comp (actedInclusion χ hχ n hG)

omit [CharZero k] in
/-- It is full and faithful. -/
theorem bijective_map_trivialGerbeMap {P Q} :
    Function.Bijective ((trivialGerbeMap χ hχ n hG).map :
      (P ⟶ Q) → ((trivialGerbeMap χ hχ n hG).obj P ⟶ (trivialGerbeMap χ hχ n hG).obj Q)) := by
  refine Function.Bijective.comp (g := (actedInclusion χ hχ n hG).map)
    ⟨fun φ ψ h => ?_, fun m => ?_⟩
    (bijective_map_updatedModified L n)
  · exact Subtype.ext (congrArg Subtype.val h :)
  · let a := (updatedModified L n).obj P
    let b := (updatedModified L n).obj Q
    have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
    let m₀ : a.1 ⟶ b.1 := m.1
    have hop : ((rootedCurveBase L).map m₀).1 = eqToHom (a.2.trans b.2.symm) :=
      ModuleOperation.toOperation.map_injective ((fiber_map_fst (HeckeChain.toBase χ hχ) m).trans
        (eqToHom_map ModuleOperation.toOperation (a.2.trans b.2.symm)).symm)
    exact ⟨⟨m₀, IsHomLift.of_fac' _ _ _ a.2 b.2 (hop.trans (by simp))⟩, Subtype.ext rfl⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Its values have trivial modification. -/
theorem trivialGerbeMap_mem (P) :
    (trivialGerbeMap χ hχ n hG).obj P ∈ trivialLocus χ hχ n hG := by
  intro A hA
  change (Collage.left ((updatedModified L n).obj P).1 : HeckeChain χ hχ) = .left A at hA
  cases hA
  exact hasTrivialModification_updatedModified L n P

omit [CharZero k] in
/-- It covers them. -/
theorem exists_hom_trivialGerbeMap {b} (hb : b ∈ trivialLocus χ hχ n hG) :
    ∃ P, Nonempty ((trivialGerbeMap χ hχ n hG).obj P ⟶ b) := by
  obtain ⟨A, hAl, hA⟩ := exists_eq_left_of_acted χ hχ n hG b
  obtain ⟨P, ⟨φ⟩⟩ := exists_hom_updatedModified L n ⟨A, hA⟩ (hb A hAl)
  have e : (actedInclusion χ hχ n hG).obj ⟨A, hA⟩ = b := Subtype.ext hAl.symm
  exact ⟨P, ⟨(actedInclusion χ hχ n hG).map φ ≫ eqToHom e⟩⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The sign of the gerbe becomes the sign before all modifications. -/
theorem trivialGerbeMap_gerbeNeg (P) :
    (trivialGerbeMap χ hχ n hG).map ((gerbeCentre (lineAtCut (modifiedFunctor L n)
        (GlobalCut.start (UnitLocus.actingOperation.{u} n)))).1.app P) =
      (actedSign χ hχ n hG).1.app ((trivialGerbeMap χ hχ n hG).obj P) := by
  refine Subtype.ext (Eq.trans ?_ (signHom_neg_one_app
    (hn := fun φ => startSign_fibre_naturality χ hχ φ) ((trivialGerbeMap χ hχ n hG).obj P)).symm)
  refine congrArg (Collage.inclLeft (P := partMaps χ hχ)).map
    (map_gerbeNeg_updatedFunctor (modifiedFunctor L n) _ P (fun c => c.1.inputs = ∅) fun D => ?_)
  refine (lift_inputs_eq_empty_iff _ (operation_eq ((forgetCurveRoots L _).obj
    ((updatedModified L n).obj P))) rfl D).trans ⟨fun h => ?_, ?_⟩
  · exact Subtype.ext (GlobalNode.ext h D.2)
  · rintro rfl
    rfl

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Pullback along trivial modifications is bijective on the maps out of a sheaf supported on
the trivial modifications into one, both fixed by the sign before all modifications.** -/
theorem bijective_sheafPullback_trivialFibreMap (hH : HopfAlgebra.IsReductive k H)
    [Quasicategory (Prestack.QCoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham :
      SSet.{u + 1})]
    {M N : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)}
    (hM₀ : ∀ y, ClassicalPrestack.classicalPointAt y ∈
        Kashiwara.avoiding _ (trivialLocus χ hχ n hG) → ∀ (i : ℤ) a,
      ((valueTuple _ M.as.as y).obj a).toDGModule.HomologyVanishes i)
    (hM : ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ n hG)).app M = 𝟙 M)
    (hN : ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ n hG)).app N = 𝟙 N) :
    Function.Bijective ((sheafPullback
      (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG))).map : (M ⟶ N) → _) := by
  let F := modifiedFunctor L n
  let D₀ := GlobalCut.start (UnitLocus.actingOperation.{u} n)
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe (lineAtCut F D₀)).deRham).quasicategory
  have hσ : ClassicalPrestack.deRhamMap (ownSection F D₀) ≫
      ClassicalPrestack.deRhamMap (squareRootGerbeProj (lineAtCut F D₀)) = 𝟙 _ :=
    (deRhamMap_comp (ownSection F D₀) (squareRootGerbeProj (lineAtCut F D₀))).symm.trans
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))
  have hF : (ownSection F D₀).comp (trivialGerbeMap χ hχ n hG) =
      F.comp (actedInclusion χ hχ n hG) :=
    congrArg (fun T : (rootedCurveFibre L (projectionOperation.{u} n)).toBasedCategory ⥤ᵇ _ =>
      T.comp (actedInclusion χ hχ n hG)) (ownSection_comp_updatedFunctor F D₀)
  have h := bijective_map_sheafPullback_gerbeSection
    (fun x hx => exists_descended_projectionChain hH n x hx) (ownSection F D₀) hσ
    (cutOut_trivialLocus χ hχ n hG) (trivialGerbeMap χ hχ n hG)
    (fun z _ => trivialGerbeMap_mem χ hχ n hG z)
    (fun _ _ _ => bijective_map_trivialGerbeMap χ hχ n hG)
    (fun _ hb _ => exists_hom_trivialGerbeMap χ hχ n hG hb)
    (F.comp (actedInclusion χ hχ n hG)) hF (actedSign χ hχ n hG)
    (trivialGerbeMap_gerbeNeg χ hχ n hG) hM₀ hM hN
  let J := Hecke.curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (projectionOperation.{u} n)
  have e : ClassicalPrestack.deRhamMap J ≫
      ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG) =
        ClassicalPrestack.deRhamMap (F.comp (actedInclusion χ hχ n hG)) :=
    (deRhamMap_comp J _).symm.trans (congrArg ClassicalPrestack.deRhamMap
      (curveInclusion_comp_trivialFibreMap n χ hχ hG))
  refine ((bijective_map_sheafPullback_curveInclusion χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (projectionOperation.{u} n) _ _).of_comp_iff' _).1
    ?_
  exact bijective_map_of_eq
    (F := sheafPullback (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG)) ⋙
      sheafPullback (ClassicalPrestack.deRhamMap J))
    ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback e)) h

end LanglandsTheory

end
