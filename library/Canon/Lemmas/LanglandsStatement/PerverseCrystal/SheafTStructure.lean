import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedTruncations
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafArrows
import Canon.Lemmas.InfinityCat.Stable.TruncatedValues
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.FlatArrows
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Crystals
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.ModuleTStructure

/-!
# t-structures on quasi-coherent sheaves seen at one dg point

Let a prestack have a dg point `y₀` with edges to dg points that detect sections, all of them flat.
The quasi-coherent sheaves whose value at `y₀` has no homology in negative degrees, and those whose
value there has none in positive degrees, form a t-structure.  The prestack need not be geometric:
for the de Rham prestack of affine space, `y₀` is the identity of affine space.

## Main results

* `DerivedGeometry.isTStructure_qcoh_of_detectsSections`: the t-structure.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The t-structure of sheaves seen at one dg point**, which has edges to dg points that detect
sections, all of them flat. -/
theorem isTStructure_qcoh_of_detectsSections {Y : Prestack k}
    {T : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)} (hT : DetectsSections T)
    {y₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy₀ : y₀ ∈ T) (hT₀ : ∀ y ∈ T, Nonempty (Edge y₀ y))
    (hflat : ∀ y ∈ T, ∀ e : Edge y₀ y,
      animatedAlgebras.IsFlat ((toAnimated k).app _ ((dgPoints.algebra Y).app _ e.edge))) :
    IsTStructure (QCoh Y : SSet.{u + 1})
      {F | ∀ m < 0, ∀ i, ((tupleOf (sectionValue Y F y₀)).obj i).toDGModule.HomologyVanishes m}
      {F | ∀ m > 0, ∀ i,
        ((tupleOf (sectionValue Y F y₀)).obj i).toDGModule.HomologyVanishes m} := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_dgPoints Y
  have := hq.1
  have := quasicategory_of_innerFibration (moduleOneProj k)
  let φ := sectionsIso hM Y
  let E := φ.inv ≫ sectionsOverValue (moduleOneProj k) (dgPoints.algebra Y) y₀
  have hE (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : sectionValue Y F y₀ = (E.app _ F).1.1 := by
    have : E = underlyingEvaluation Y y₀ ≫ (moduleFibreIso _).inv := by
      simp only [E]
      rw [sectionsOverValue_eq, Iso.inv_hom_id_assoc]
    rw [this, sectionValue_eq_underlyingEvaluation]
    rfl
  have hmem (p : ℤ → Prop) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
      (∀ m, p m → ∀ i, ((tupleOf (sectionValue Y F y₀)).obj i).toDGModule.HomologyVanishes m) ↔
        ∀ i m, p m → ((tupleOf (E.app _ F).1.1).obj i).toDGModule.HomologyVanishes m := by
    rw [hE]
    exact ⟨fun h i m hm => h m hm i, fun h m hm i => h i m hm⟩
  have h := (isTStructure_singleModules ((dgPoints.algebra Y).app _ y₀)).of_isTruncationArrow
    (SheafSuspensions.qcoh_stable_colimits Y).1 (E := E) (fun h x hx => ?_)
    (fun x hx => isZeroVertex_sectionsOverValue y₀ (isZeroVertex_app_iso φ.symm hx))
    (fun {F M M'} hF hM' hs => subsingleton_hom_of_detectsSections hT fun y hy => ?_) fun F => ?_
  · convert h using 1
    exacts [Set.ext (hmem (· < 0)), Set.ext (hmem (0 < ·))]
  · have := preservesColimitsOfShape_sectionsOverValue y₀ _ _
      ((isColimitCocone_comp_iso_iff φ.inv _ _).2 hx)
    rwa [Category.assoc] at this
  · obtain ⟨e⟩ := hT₀ y hy
    obtain ⟨_, _, _, hg, he⟩ := exists_isFlatMap_of_edge e (hflat y hy e)
    refine trivialFibrations_fibre_sheafArrows e hg he ((hmem (· < 0) F).2 hF) fun m hm => ?_
    have h := (hmem (0 < ·) M').2 hM' (m + 1) (by omega)
    rw [sectionValue_eq_underlyingEvaluation] at h ⊢
    exact (SheafSuspensions.homologyVanishes_iff_of_isSuspension
      (SheafSuspensions.isSuspension_underlyingEvaluation y₀ hs) m).1 h
  · obtain ⟨ε, hε, h⟩ := exists_truncation_of_detectsSections hq isTStructure_singleModules
      (connective_of_isCoCartesianEdge hM) (fun {s t} f => by
        obtain ⟨F, hF, hFc⟩ := FurtherTheory.SheafColimits.exists_transport_preservesColimits
          (K := (Λ[2, 0] : SSet.{u + 1})) (fun n => inferInstance) f
        refine ⟨F, hF, hFc, fun x hx => ?_⟩
        obtain ⟨e, h₁, hqe, he⟩ := hq.2 x.1 f.edge
          (f.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 x.2).symm)
        exact (hF.isFibreZero_iff hq x he hqe h₁).1
          (isFibreZero_moduleOne_target e he (h₁ ▸ ⟨_, x, hx, rfl⟩))) hT hT₀
      (fun y hy a e he hea => coconnective_of_isCoCartesianEdge hM e he (hea ▸ hflat y hy a))
      (φ.inv.app _ F)
    refine ⟨ε ≫ φ.hom, ?_, ?_⟩
    · rw [NatTrans.comp_app_apply, hε]
      exact Iso.inv_hom_id_app_apply φ (op ⦋0⦌) F
    · rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact h y₀ hy₀

end DerivedGeometry
