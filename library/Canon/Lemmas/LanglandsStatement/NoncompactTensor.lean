import Canon.Lemmas.DerivedGeometry.StableSheaves.PointGenerator
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.FurtherTheory.InfinityCat.InfiniteCopower
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.LanglandsTheory.RankOne.PointValueUnit
import Canon.Lemmas.LanglandsStatement.HalfTwistedTensor
import Canon.Lemmas.LanglandsStatement.TensorAdjoint
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable

/-!
# Tensoring complexes with a half-twisted D-module that is not compact

When half-twisted D-modules are equivalent to complexes, the sum `A` of countably many copies of a
generator is not compact.  Tensoring `A` with complexes then has a right adjoint that does not
preserve filtered colimits.

## Main result

* `LanglandsStatement.exists_isRightAdjointOn_not_preservesColimitsOfShape`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open LanglandsTheory.RankOne (isEquivalence_pointValue_groundPoint)
open scoped Cardinal

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- Some module over the ground ring is not compact. -/
theorem exists_not_isCardinalCompact_module :
    ∃ x : (moduleCategory (groundSemifree k)) _⦋0⦌, ¬ SSet.IsCardinalCompact.{u} ℵ₀ x := by
  have := FurtherNotions.PerfectModules.locallySmall_moduleCategory (groundSemifree k)
  obtain ⟨x, -, hx⟩ := FurtherTheory.exists_copower_not_isCardinalCompact
    (FurtherNotions.PerfectModules.isStableCategory_moduleCategory (groundSemifree k))
    (FurtherNotions.PerfectModules.isCocomplete_moduleCategory (groundSemifree k))
    (FurtherNotions.PerfectModules.factorsFiniteSums_unit (groundSemifree k))
    (fun _ hX => FurtherNotions.PerfectModules.isZero_of_forall_isShift_unit (groundSemifree k) hX)
    fun h => Prestack.ZeroOnPoint.not_subsingleton_end_ground (k := k) ⟨h.eq_of_src⟩
  exact ⟨x, hx⟩

variable {X : ClassicalPrestack k} {L : StackLine X}

/-- **Tensoring with an object that is not compact**: its right adjoint need not preserve filtered
colimits. -/
theorem exists_isRightAdjointOn_not_preservesColimitsOfShape
    {F : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hF : IsEquivalence F) :
    ∃ (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
      (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L)
      (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)),
      IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
          (Ψ ≫ (halfTwisted L).ι) ∧ IsRightAdjointOn Ψ (𝟙 _) c ∧
        ∃ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) ∧ SSet.IsCardinalFiltered.{u} ℵ₀ K ∧
          ¬ PreservesColimitsOfShape K c := by
  have := quasicategory_moduleCategory (groundSemifree k)
  have := Prestack.quasicategory_qcoh (Prestack.point k)
  have := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  have hE := hF.comp isEquivalence_pointValue_groundPoint
  let P : PresentableObj.{u, u + 1} := ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}),
    inferInstance, isEquivalence_pointValue_groundPoint.isPresentable_iff.2
      (StableSheaves.isPresentable_moduleCategory _)⟩
  let H : PresentableObj.{u, u + 1} := ⟨(halfTwisted L : SSet.{u + 1}), inferInstance,
    hE.isPresentable_iff.2 (StableSheaves.isPresentable_moduleCategory _)⟩
  obtain ⟨x, hx⟩ := exists_not_isCardinalCompact_module (k := k)
  obtain ⟨hH, hM, G, hEG, hGE⟩ := id hE
  have hG : IsEquivalence G := ⟨hM, hH, _, hGE.symm, hEG.symm⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isTensorWith_halfTwisted (G.app _ x)
  have hΨc : SSet.PreservesSmallColimits.{u} Ψ :=
    (preservesSmallColimits_fullSubcomplex_lift_iff (fun K hK => hasColimitsOfShape_of_isCocomplete
      (StableSheaves.exists_colimits_qcoh _).1 hK) _
      (fun K _ h y hh hk => (vertex_mem_fullSubcomplex_iff y).1
        (mem_halfTwisted_of_isColimitCocone L hh fun j =>
          (vertex_mem_fullSubcomplex_iff _).2 (hk j))) Ψ).2
      (hΨ.preservesSmallColimits
        (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback _))
  obtain ⟨c, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := P) (Y := H) Ψ).1 hΨc
  refine ⟨G.app _ x, Ψ, c.hom, hΨ, (isRightAdjointOn_id_iff _ c).2 ⟨adj⟩, ?_⟩
  by_contra! hc
  have hO := adj.isCardinalCompact_app (κ := ℵ₀) (fun K hK p d hfil hd =>
    (mapsToColimit_iff_isColimitCocone c.hom d).2 (hc K hK hfil _ _ (isColimitCocone_of_sset hd)))
    (StableSheaves.isCompactGenerator_structureSheaf_point (k := k)).1
  refine hx ((hG.isCardinalCompact_iff ℵ₀ x).1 ?_)
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hΨ
  obtain ⟨e', _⟩ := exists_isIso_homMk_halfTwisted
    (a := Ψ.app _ (Prestack.structureSheaf (Prestack.point k))) (b := G.app _ x) e he
  let i := asIso (Truncated.HomotopyCategory.homMk e'.toTruncated)
  exact isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ hO

end LanglandsStatement

end
