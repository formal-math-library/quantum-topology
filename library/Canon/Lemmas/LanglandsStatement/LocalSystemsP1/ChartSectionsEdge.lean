import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsDeRham

/-!
# Sections of a chart over a path of models

Along a path of families of models the map to sections is a weak equivalence as soon as it is one
at the start, because the start of a cylinder is left anodyne.  With naturality in the family it
follows that a map of models, such as a split square-zero extension and its quotient, gives
equivalent restriction maps on maps into the mapping object and on sections.

## Main results

* `DerivedGeometry.Prestack.isWeakEquivalence_chartSections_cylinder`.
* `DerivedGeometry.Prestack.isWeakEquivalence_chartSections_fibre`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry.Prestack

open RanContractible CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)
  {D : Type (u + 1)} [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k)
  (hQ : ∀ d, IsSemifree (Q.obj d))
  (ρ : arrowTriples Y.proj (𝟙 _) ⟶ Y.points)
  (hρ : ρ ≫ Y.proj = arrowTriples.hom Y.proj (𝟙 _))

/-- The map to sections is a weak equivalence when it is one after restriction along a left
anodyne map of families whose product with the diagram is left anodyne. -/
theorem isWeakEquivalence_chartSections_of_leftAnodyne
    {T T' : Over (animatedAlgebras k : SSet.{u + 1})} (t : T.left ⟶ nerve D)
    (ht : t ≫ modelsPoints Q hQ = T.hom) (j : T' ⟶ T) (t' : T'.left ⟶ nerve D)
    (htj : j.left ≫ t = t') (ht' : t' ≫ modelsPoints Q hQ = T'.hom)
    (hj : SSet.leftAnodyne j.left)
    (hjK : SSet.leftAnodyne (j.left ▷ (resolvedDiagram Y).left))
    (W : Over (animatedAlgebras k : SSet.{u + 1})) (hW : SSet.leftFibrations W.hom)
    (h : HigherCat.IsWeakEquivalence (chartSections Y Q hQ ρ hρ t' ht' W)) :
    HigherCat.IsWeakEquivalence (chartSections Y Q hQ ρ hρ t ht W) := by
  subst htj
  have := animatedAlgebras.quasicategory k
  have hf : (j.left ▷ (resolvedDiagram Y).left) ≫
      tensorArrowLeft Q hQ t (resolvedDiagramBase Y) ≫ arrowTarget (animatedAlgebras k) =
      tensorArrowLeft Q hQ (j.left ≫ t) (resolvedDiagramBase Y) ≫
        arrowTarget (animatedAlgebras k) := by
    rw [← Category.assoc, tensorArrowLeft, tensorArrowLeft, whiskerRight_pairPoints_assoc]
  have h' := (isWeakEquivalence_precomp_leftAnodyne (mappingFibration.leftFibrations_hom hW)
    j.left hj (Over.w j)).comp h
  rw [chartSections_natural Y Q hQ ρ hρ t ht W j] at h'
  exact (isWeakEquivalence_precomp_leftAnodyne hW _ hjK hf).of_comp_right h'

/-- **The map to sections along a path of models.**  It is a weak equivalence over a cylinder when
it is one at the start. -/
theorem isWeakEquivalence_chartSections_cylinder {A : SSet.{u + 1}} (t : A ⊗ Δ[1] ⟶ nerve D)
    (W : Over (animatedAlgebras k : SSet.{u + 1})) (hW : SSet.leftFibrations W.hom)
    (h : HigherCat.IsWeakEquivalence
      (chartSections Y Q hQ ρ hρ (T := Over.mk ((SSet.ι₀ ≫ t) ≫ modelsPoints Q hQ))
        (SSet.ι₀ ≫ t) rfl W)) :
    HigherCat.IsWeakEquivalence
      (chartSections Y Q hQ ρ hρ (T := Over.mk (t ≫ modelsPoints Q hQ)) t rfl W) := by
  have := animatedAlgebras.quasicategory k
  let T₀ : Over (animatedAlgebras k : SSet.{u + 1}) :=
    Over.mk ((SSet.ι₀ ≫ t) ≫ modelsPoints Q hQ)
  let T : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (t ≫ modelsPoints Q hQ)
  let j : T₀ ⟶ T := Over.homMk SSet.ι₀ (Category.assoc _ _ _).symm
  let K := (resolvedDiagram Y).left
  let e : (A ⊗ K) ⊗ Δ[1] ≅ (A ⊗ Δ[1]) ⊗ K :=
    { hom := lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
      inv := lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
      hom_inv_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          ?_ <;> simp
      inv_hom_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          ?_ <;> simp }
  have hj : SSet.leftAnodyne ((SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ▷ K) := by
    have he : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ▷ K = SSet.ι₀ ≫ e.hom := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        ?_
      · simp [e]
      · simp [e]
      · simp [e]
    rw [he]
    have : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 (leftAnodyne_ι₀ _)
  exact isWeakEquivalence_chartSections_of_leftAnodyne Y Q hQ ρ hρ (T := T) (T' := T₀) t rfl j
    (SSet.ι₀ ≫ t) rfl rfl (leftAnodyne_ι₀ _) hj W hW h

/-- The ends of the sections restrict along a map of families of models. -/
theorem whiskerRight_sectionsBase {T T' : Over (animatedAlgebras k : SSet.{u + 1})}
    (t : T.left ⟶ nerve D) (j : T'.left ⟶ T.left) (t' : T'.left ⟶ nerve D) (htj : j ≫ t = t') :
    (j ▷ (resolvedDiagram Y).left) ≫
        tensorArrowLeft Q hQ t (resolvedDiagramBase Y) ≫ arrowTarget (animatedAlgebras k) =
      tensorArrowLeft Q hQ t' (resolvedDiagramBase Y) ≫ arrowTarget (animatedAlgebras k) := by
  rw [← Category.assoc, tensorArrowLeft, tensorArrowLeft, whiskerRight_pairPoints_assoc, htj]

/-- **Fibres of restriction.**  For a monomorphism of families of models over both of which the
map to sections is a weak equivalence, it is one on the fibres of restriction over any point. -/
theorem isWeakEquivalence_chartSections_fibre
    {T T' : Over (animatedAlgebras k : SSet.{u + 1})} (t : T.left ⟶ nerve D)
    (ht : t ≫ modelsPoints Q hQ = T.hom) (j : T' ⟶ T) [Mono j.left] (t' : T'.left ⟶ nerve D)
    (htj : j.left ≫ t = t') (ht' : t' ≫ modelsPoints Q hQ = T'.hom)
    (W : Over (animatedAlgebras k : SSet.{u + 1})) (hW : SSet.leftFibrations W.hom)
    (h : HigherCat.IsWeakEquivalence (chartSections Y Q hQ ρ hρ t ht W))
    (h' : HigherCat.IsWeakEquivalence (chartSections Y Q hQ ρ hρ t' ht' W))
    (x : Δ[0] ⟶ mapOver T'.hom (mappingFibration Y.obj W).hom) :
    HigherCat.IsWeakEquivalence
      (pullback.map (mapOver.precomp j.left (Over.w j) (mappingFibration Y.obj W).hom) x
        (mapOver.precomp (j.left ▷ (resolvedDiagram Y).left)
          (whiskerRight_sectionsBase Y Q hQ t j.left t' htj) W.hom)
        (x ≫ chartSections Y Q hQ ρ hρ t' ht' W)
        (chartSections Y Q hQ ρ hρ t ht W) (𝟙 _) (chartSections Y Q hQ ρ hρ t' ht' W)
        (by subst htj; exact chartSections_natural Y Q hQ ρ hρ t ht W j)
        (Category.id_comp _).symm) := by
  have := animatedAlgebras.quasicategory k
  have hM : SSet.leftFibrations (mappingFibration Y.obj W).hom :=
    mappingFibration.leftFibrations_hom hW
  have := hM.kanComplex_mapOver T.hom
  have := hM.kanComplex_mapOver T'.hom
  have := hW.kanComplex_mapOver
    (tensorArrowLeft Q hQ t (resolvedDiagramBase Y) ≫ arrowTarget (animatedAlgebras k))
  have := hW.kanComplex_mapOver
    (tensorArrowLeft Q hQ t' (resolvedDiagramBase Y) ≫ arrowTarget (animatedAlgebras k))
  have : Mono (j.left ▷ (resolvedDiagram Y).left) := (NatTrans.mono_iff_mono_app _).2 fun d ↦
    (mono_iff_injective _).2 fun x y e ↦ Prod.ext
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j.left).1 inferInstance d)
        (congrArg Prod.fst e :))
      (congrArg Prod.snd e :)
  have := hM.fibration_precomp j.left (Over.w j)
  have := hW.fibration_precomp (j.left ▷ (resolvedDiagram Y).left)
    (whiskerRight_sectionsBase Y Q hQ t j.left t' htj)
  have : SSet.KanComplex (Δ[0] : SSet.{u + 1}) := HigherCat.kanComplex_stdSimplex_zero
  exact Export.isWeakEquivalence_pullback_map h (HigherCat.isWeakEquivalence_id _) h' _ _

end DerivedGeometry.Prestack

end
