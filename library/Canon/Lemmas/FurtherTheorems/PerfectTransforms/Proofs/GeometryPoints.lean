import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.IntegralTransform.TotalisationConservative
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryTransform

/-!
# Sheaves are determined over the points

Pullback of sheaves along maps of prestacks that together reach every point detects invertible
morphisms.  The slices under the points of one factor of a fibre product reach all of its points.

## Main results

* `FurtherTheorems.PerfectTransforms.isInvertibleEdge_of_forall_qcMonoidalPullback`
* `FurtherTheorems.PerfectTransforms.exists_mapRight_pointSlice`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
open InfinityCat DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k]

/-- **Maps that reach every point detect invertible morphisms** of sheaves. -/
theorem isInvertibleEdge_of_forall_qcMonoidalPullback {W : Prestack k} {I : Type*}
    {W' : I → Prestack k} (v : ∀ i, W' i ⟶ W)
    (hv : ∀ w : W.points _⦋0⦌, ∃ i w', (Hom.points (v i)).app _ w' = w)
    {c d : (associativeMonoidalTotal (qcProj W)) _⦋0⦌} (e : Edge c d)
    (he : (associativeMonoidal (qcProj W)).app _ e.edge = (Edge.id (NDelta.corolla 1)).edge)
    (h : ∀ i, InfinityCat.IsInvertibleEdge (e.map (qcMonoidalPullback (v i)))) :
    InfinityCat.IsInvertibleEdge e := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := hq.1.1
  have := quasicategory_nDelta_one.{u + 1}
  have := quasicategory_tensor_NFin (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1})
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have hc : InnerFibration (qcProj W) := (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have sq := IsPullback.of_hasPullback (qcProj W) (NDelta.cut.{u + 1} 1)
  have hinv : (QCTensor W : SSet.{u + 1}).IsInvertibleEdge
      (e.map (Limits.pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1))).edge := by
    refine isInvertibleEdge_coCartesianSections_of_forall _
      (z := (NDelta.cut.{u + 1} 1).app _ (NDelta.corolla 1)) ?_ fun y => ?_
    · have h₁ := congrArg (fun φ : (associativeMonoidalTotal (qcProj W) : SSet.{u + 1}) ⟶ _ =>
        φ.app _ e.edge) sq.w
      exact h₁.trans ((congrArg ((NDelta.cut.{u + 1} 1).app _) he).trans
        (σ_naturality_apply (NDelta.cut.{u + 1} 1) 0 _))
    · obtain ⟨⟨w, B⟩, hw⟩ := y
      obtain ⟨i, w', rfl⟩ := hv w
      let y' : (simplicialPointsOf (W' i) : SSet.{u + 1}) _⦋0⦌ := ⟨(w', B), by
        refine Eq.trans ?_ hw
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (v i)) _) w').symm⟩
      let E : (QCTensor W : SSet.{u + 1}) ⟶ simplicialModuleFamily k :=
        coCartesianSectionsEval (simplicialModuleFamilyProj k)
          (simplicialPointsOf.algebra W ▷ NFin.{u + 1}) ((simplicialPointsMap (v i)).app _ y')
      let E' : (QCTensor (W' i) : SSet.{u + 1}) ⟶ simplicialModuleFamily k :=
        coCartesianSectionsEval (simplicialModuleFamilyProj k)
          (simplicialPointsOf.algebra (W' i) ▷ NFin.{u + 1}) y'
      have h₁ : qcPullback (v i) ≫ E' = E := qcPullback_comp_eval (v i) y'
      have h₂ : qcMonoidalPullback (v i) ≫ Limits.pullback.fst (qcProj (W' i)) _ =
          Limits.pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1) ≫ qcPullback (v i) :=
        Limits.pullback.lift_fst _ _ _
      have h₃ : Limits.pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1) ≫ E =
          qcMonoidalPullback (v i) ≫ Limits.pullback.fst (qcProj (W' i)) _ ≫ E' := by
        rw [reassoc_of% h₂, h₁]
      exact (congrArg (simplicialModuleFamily k).IsInvertibleEdge (congrArg (fun φ :
        (associativeMonoidalTotal (qcProj W) : SSet.{u + 1}) ⟶ _ => φ.app _ e.edge) h₃)).mpr
          ((isInvertibleEdge_iff_edge _).1 ((h i).map (Limits.pullback.fst (qcProj (W' i)) _ ≫ E')))
  have hco := IsCoCartesianEdge.of_isPullback sq (isCoCartesianEdge_of_isInvertibleEdge hc
    (e.map (Limits.pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1))) hinv)
  have hi : InnerFibration (associativeMonoidal (qcProj W)) :=
    ⟨MorphismProperty.of_isPullback sq hc.mem⟩
  have := quasicategory_of_innerFibration (associativeMonoidal (qcProj W))
  refine (isInvertibleEdge_iff_edge _).2 (hco.isInvertibleEdge_of_base hi e ?_)
  exact (congrArg (NDelta.{u + 1} 1).IsInvertibleEdge he).mpr
    ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _))

/-- The slices under the points of a factor reach every point of a fibre product. -/
theorem exists_mapRight_pointSlice {X X' Y : Prestack k} (f : X ⟶ Y) (g : X' ⟶ Y)
    (w : (fibreProduct f g).points _⦋0⦌) : ∃ (x : X'.points _⦋0⦌) (w' : _),
      (Hom.points (fibreProduct.mapRight f (pointSlice.toBase X' x) rfl)).app _ w' = w := by
  obtain ⟨w', hw', -⟩ := exists_app_of_isPullback (fibreProduct.isPullback_mapRight_snd f g
    (pointSlice.toBase X' ((Hom.points (fibreProduct.snd f g)).app _ w))) w
    (pointSlice.identityPoint X' _) (pointSlice.toBase_identityPoint X' _).symm
  exact ⟨_, w', hw'⟩

end FurtherTheorems.PerfectTransforms
