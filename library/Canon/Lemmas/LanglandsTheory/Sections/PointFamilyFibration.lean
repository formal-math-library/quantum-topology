import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.LanglandsStatement.PointFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration

/-!
# Complexes over the operations form a coCartesian fibration

The space over every operation is a point, so it depends only on the output and the family of
complexes over the operations of Hecke actions is a coCartesian fibration.  A map of spaces that
depend only on the output pulls coCartesian edges back to coCartesian edges: such an edge differs
by an invertible one from one whose section sends every edge to a coCartesian one.

## Main results

* `LanglandsTheory.Sections.isCoCartesianFibration_pointFamily`: the fibration.
* `LanglandsTheory.Sections.isCoCartesianEdge_pullback`: pullback keeps coCartesian edges.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.Sections

open LanglandsSpectral

section General

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]

/-- **Pullback keeps coCartesian edges** between families whose spaces depend only on the
output. -/
theorem isCoCartesianEdge_pullback (hW : leftFibrations (lift ω β))
    (hO : LiftsAlongOutputs ω β) (hW' : leftFibrations (lift ω' β'))
    (hO' : LiftsAlongOutputs ω' β') (hp : IsCoCartesianFibration p)
    (hpart : HasPartitionExtensions p) (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
    {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω' β' p)
      ((correspondenceFamily.pullback p g hω hβ).app _ e) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨σ, s, hs⟩ := e
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart σ
    (hs.restrict ω β p (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
  let w : (correspondenceFamily ω β p) _⦋1⦌ := ⟨σ, F, hFp, fun x _ => hFM x⟩
  refine isCoCartesianEdge_app_of_same_source
    (isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart)
    (innerFibration_proj_of_leftFibration ω' β' hW' hp hpart) he (w := w)
    (isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := w) hFM))
    (congrArg (Sigma.mk _) (Subtype.ext hF₀.symm)) rfl ?_
  exact isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW' hp hpart)
    (extendsFromEdge_of_coCartesian hW' hO' hp hpart
      (e := (correspondenceFamily.pullback p g hω hβ).app _ w)
      fun x => hFM ((partPoints.map g hω σ).app _ x))

end General

section Point

variable (k : Type u) [Field k] [CharZero k]

/-- The operations of the points with their dg algebras. -/
abbrev pointOperations :
    pullback (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ⟶
      nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ fst _ _

/-- The dg algebras of the points. -/
abbrev pointAlgebras :
    pullback (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ⟶ DGAlgebra k :=
  pullback.snd _ _

/-- The dg points of the point are all pairs of an operation and a dg algebra. -/
def pointPairsIso :
    pullback (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≅
      nerve HeckeOperation.{u} ⊗ DGAlgebra k where
  hom := lift (pointOperations k) (pointAlgebras k)
  inv := pullback.lift (_ ◁ toAnimated k) (snd _ _) (whiskerLeft_snd _ _)
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, lift_whiskerLeft, Category.id_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ?_
      rw [lift_snd, pointAlgebras, pullback.condition]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, pointOperations, pullback.lift_fst_assoc,
        whiskerLeft_fst, Category.id_comp]
    · simp only [Category.assoc, lift_snd, pointAlgebras, pullback.lift_snd, Category.id_comp]

omit [CharZero k] in
/-- The points form a left fibration over operations and dg algebras. -/
theorem leftFibrations_pointPairs :
    leftFibrations (lift (pointOperations k) (pointAlgebras k)) :=
  MorphismProperty.of_isIso (leftHornInclusions.{u + 1}.rlp) (pointPairsIso k).hom

omit [CharZero k] in
/-- The points depend only on the output. -/
theorem liftsAlongOutputs_pointPairs :
    LiftsAlongOutputs (pointOperations k) (pointAlgebras k) := by
  intro C θ _ A w hw hA
  let H := lift (nerveArrowCylinder θ) (fst C Δ[1] ≫ w ≫ pointAlgebras k)
  have hhom : (pointPairsIso k).hom = lift (pointOperations k) (pointAlgebras k) := rfl
  refine ⟨H ≫ (pointPairsIso k).inv, ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono (pointPairsIso k).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, comp_lift, hhom, comp_lift, ι₁_nerveArrowCylinder, ι₁_fst_assoc]
    exact congrArg (lift · _) hw.symm
  · rw [← cancel_mono (pointPairsIso k).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, comp_lift, hhom, Category.assoc, Category.assoc, comp_lift, comp_lift,
      comp_lift, whiskerRight_fst_assoc]
    exact congrArg (lift · _) hA
  · rw [← lift_fst (pointOperations k) (pointAlgebras k), ← hhom, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact lift_fst _ _
  · rw [← lift_snd (pointOperations k) (pointAlgebras k), ← hhom, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact (lift_snd _ _).trans (congrArg (fun f => fst C Δ[1] ≫ w ≫ f) (lift_snd _ _).symm)

/-- **Complexes over the operations form a coCartesian fibration** over the operators of Hecke
actions. -/
theorem isCoCartesianFibration_pointFamily :
    IsCoCartesianFibration (pointFamily.proj k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs (leftFibrations_pointPairs k)
    (liftsAlongOutputs_pointPairs k) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)

end Point

end LanglandsTheory.Sections

end
