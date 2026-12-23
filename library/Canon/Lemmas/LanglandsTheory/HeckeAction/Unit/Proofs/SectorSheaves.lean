import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.CentreColours
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalStep
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddleBijective
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.SectorFixed

/-!
# The sheaves fixed by the sign before all modifications

On the prestack of chains over the Hecke map a sheaf that receives a universal arrow from the
value at the start is fixed by the sign before all modifications where the start is half-twisted,
and so is a sheaf isomorphic to one pulled back from the end of the triangle of stages.

## Main results

* `LanglandsTheory.hoCentre_startHom_app_eq_id_of_universal`
* `LanglandsTheory.hoCentre_startHom_app_eq_id_of_pulled`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement LanglandsStatement.HeckeActionOperad SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

open Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  [Quasicategory (QCoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1})]

/-- The sign before all modifications, in the centre of the prestack over the Hecke map. -/
abbrev actedSign : (chainPrestack χ hχ hG (actedOperation.{u} n)).baseCenter :=
  startHom χ hχ (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (actedOperation.{u} n) ⟨-1⟩

/-- **The product at the start is fixed**, as a sheaf: where the start of the Hecke map is
half-twisted, a sheaf with a universal arrow from the value there is fixed by the sign. -/
theorem hoCentre_startHom_app_eq_id_of_universal
    {v : partPoints (globalOperations χ hχ) (actedChain.{u} n) ⟶ moduleFamily k}
    (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
      (actedChain.{u} n) v)
    (hcurve : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩))
    (hcolour : IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩)))
    {c : FinPtd.{u + 1}} {ψ : c ⟶ FinPtd.of.{u + 1} 1}
    (hψ : ∀ j, ((ψ : Fin _ → Option _) j).isSome)
    {M : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)}
    (w : (actedSheaves χ hχ n hG).obj (valueObj hv (actedStart.{u} n)) ⟶
      ((toSheafColours _).obj M).1)
    (hw : IsUniversalArrow (sectionsIndex (moduleFamilyProj k) _) w)
    (hψw : (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ w) :
    ((chainPrestack χ hχ hG (actedOperation.{u} n)).hoCentre (actedSign χ hχ n hG)).app M =
      𝟙 M := by
  have := quasicategory_dgAlgebra k
  have hc : c = FinPtd.of.{u + 1} (actedStart.{u} n).leaves.card := by
    have h := IsHomLift.domain_eq (sectionsIndex (moduleFamilyProj k) _) ψ w
    refine h.symm.trans ?_
    refine (Functor.congr_obj (sectionsFunctor_index (moduleFamilyProj k) _ _)
      (valueObj hv (actedStart.{u} n))).trans ?_
    exact index_valueObj hv (leftFibrations_globalOperations χ hχ hG) _
  subst hc
  refine hoCentre_app_eq_id_of_iso (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (actedOperation.{u} n)) ⟨-1⟩ M (Iso.refl _) ?_
  exact sectionsCentre_startHom_tensor_eq_id χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isCoCartesianFamily_moduleFamilyProj k) n hv
    hcurve hcolour (fun i => by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hψ i)
      exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0)))
    _ w hw hψw

/-- **What is pulled back from the end is fixed**, as a sheaf. -/
theorem hoCentre_startHom_app_eq_id_of_pulled
    (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
      (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).map
        (finalPush (π := (unitInsertion.{u + 1} n).positions)
          (σ := InsertionStage.triangle.{u + 1}) (unitSingle.{u + 1} n).output)))
    (b' : PartSections (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
      (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).obj
        (unitSingle.{u + 1} n).triangleEnd))
    {N : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)}
    (e : Nonempty (((toSheafColours _).obj N).1 ≅
      (actedSheaves χ hχ n hG).obj ((T.pullFunctor (moduleFamilyProj k)).obj b'))) :
    ((chainPrestack χ hχ hG (actedOperation.{u} n)).hoCentre (actedSign χ hχ n hG)).app N =
      𝟙 N := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e⟩ := e
  refine hoCentre_app_eq_id_of_iso (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (actedOperation.{u} n)) ⟨-1⟩ N e ?_
  exact sectionsCentre_startHom_pullFunctor_eq_id χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isCoCartesianFamily_moduleFamilyProj k)
    (leftFibrations_globalOperations χ hχ hG) T rfl rfl
    ⟨onlyColour.{u + 1} n, ⟨rfl, rfl⟩, rfl⟩ _ b'

end LanglandsTheory

end
