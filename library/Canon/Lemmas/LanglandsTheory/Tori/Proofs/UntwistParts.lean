import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FrameData
import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.CentrePullback
import Canon.Lemmas.LanglandsSpectral.TORI.RootFrames
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution

/-!
# The factors of pullback along the section of a trivialisation

The section of a trivialised line into its gerbe of square roots is the bundle of roots of the
trivialisation, forgotten into the points with a root and then into the gerbe.  Pullback of
D-modules along the outer two maps are equivalences, the last as roots exist étale locally, and
the middle one intertwines the actions of `-1`.

## Main results

* `LanglandsTheory.isEquivalence_dmodPullback_rootedInclusion`: the rooted points suffice;
* `LanglandsTheory.isEquivalence_dmodPullback_rootSection`: the bundle of roots is the prestack;
* `LanglandsTheory.isConservative_dmodPullback_sqrtSection`: the section detects isomorphisms;
* `LanglandsTheory.hoPullback_rootedInclusion_involutionClass`: the two involutions agree.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open LanglandsSpectral (hasTrivialisingRoot hasTrivialisingRoot_of_hom rootedGerbe rootBundle
  rootSection oneRoot exists_smooth_reach_hasTrivialisingRoot
  isEquivalence_inducedFunctor_rootSection)

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- The rooted points in the gerbe. -/
abbrev rootedInclusion : (rootedGerbe e).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  restrictPointsι _ _ (hasTrivialisingRoot_of_hom e)

omit [CharZero k] in
/-- The points with a root are those reached by the section. -/
theorem hasTrivialisingRoot_iff_reached (P : SquareRootPoint L) :
    hasTrivialisingRoot e P ↔ ∃ a : X.obj, Nonempty ((sqrtSection e).obj a ⟶ P) := by
  refine ⟨fun ⟨v⟩ => ?_, fun ⟨a, ⟨g⟩⟩ => hasTrivialisingRoot_of_hom e g ⟨oneRoot e a⟩⟩
  obtain ⟨f, -, -⟩ := exists_hom_sqrtSection e P v.1 v.2
  exact ⟨P.point, ⟨f⟩⟩

/-- Roots exist smooth locally, as the field has characteristic zero. -/
theorem exists_smooth_reach_sqrtSection (P : (squareRootGerbe L).obj)
    (_ : IsReduced ((squareRootGerbe L).p.obj P))
    (q : PrimeSpectrum ((squareRootGerbe L).p.obj P)) :
    ∃ (a : X.obj) (b : (squareRootGerbe L).obj) (m : P ⟶ b),
      Nonempty ((sqrtSection e).obj a ⟶ b) ∧
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) :=
  exists_smooth_reach_hasTrivialisingRoot e (isUnit_iff_ne_zero.2 two_ne_zero) P q

/-- **Pullback to the points with a root is an equivalence.** -/
theorem isEquivalence_dmodPullback_rootedInclusion :
    InfinityCat.IsEquivalence (dmodPullback (rootedInclusion e)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let di := Prestack.dgPointsMap (deRhamMap (rootedInclusion e))
  have : Mono di := mono_dgPointsMap_restrictPointsι _ (hasTrivialisingRoot_of_hom e)
  have hrange : Subcomplex.range di = InfinityCat.fullSubcomplex _
      ((squareRootGerbe L).reachedPoints (fun a : X.obj => (sqrtSection e).obj a)) :=
    (range_dgPointsMap_restrictPointsι _ (hasTrivialisingRoot_of_hom e)).trans
      (congrArg _ (Set.ext fun y => hasTrivialisingRoot_iff_reached e (classicalPointAt y)))
  refine (MarkedPair.Descends.iff_isEquivalence hq.1 rfl (dgPointsMap_comp_baseAt _).symm
    (Prestack.whiskerLeft_underlyingPullback_family _)).2 ?_
  rw [show Prestack.dgPointsMap (deRhamMap (rootedInclusion e)) =
    (Subcomplex.toRange di ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact ((squareRootGerbe L).descends_reachedPoints (fun a : X.obj => (sqrtSection e).obj a)
    (exists_smooth_reach_sqrtSection e)).comp (MarkedPair.descends_of_isIso hq.1 _)

/-- **The bundle of roots has the D-modules of the prestack.** -/
theorem isEquivalence_dmodPullback_rootSection :
    InfinityCat.IsEquivalence (dmodPullback (rootSection e)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact isEquivalence_pullback_deRhamMap (rootSection e)
    fun R _ => isEquivalence_inducedFunctor_rootSection e R

/-- Pullback along the section detects isomorphisms. -/
theorem isConservative_dmodPullback_sqrtSection : IsConservative (dmodPullback (sqrtSection e)) :=
  isConservative_dmodPullback_of_reached (sqrtSection e) (exists_smooth_reach_sqrtSection e)

/-- **Pullback to the rooted points takes the action of `-1` to the action of `-1`.** -/
theorem hoPullback_rootedInclusion_involutionClass
    (N : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    (hoPullback (rootedInclusion e)).map (involutionClass L N) =
      rootedInvolution e ((dmodPullback (rootedInclusion e)).app _ N) := by
  have := (Prestack.isStableCategory_qcoh (rootedGerbe e).deRham).quasicategory
  refine (hoFunctor_map_edgeHoClass (dmodPullback (rootedInclusion e)) _
    (MonoidAction.actEdge (rootedGerbe e).centreAction
      (rootedGerbe e).lift_basePoint_centreAction (rootedNeg e) _)
    (LanglandsSpectral.underlyingPullback_actEdge (rootedInclusion e) (rootedNeg e)
      (gerbeCentre L) (fun P => rfl) N)).trans ?_
  exact (congrArg₂ (· ≫ ·) (eqToHom_refl _ _) (congrArg (_ ≫ ·) (eqToHom_refl _ _))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end LanglandsTheory

end
