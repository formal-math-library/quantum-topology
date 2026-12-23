import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelEdges
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues

/-!
# Universal colours of sheaves on local systems along maps of labels

Let the spectral family be embedded in the sections of colours by restriction to tuples of points.
Then the universal colours keep coCartesian edges along maps that identify new labels of a module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_adjoint_spectralFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {B : Prestack k} {col : plainPart (spectralFamily.proj X B) ⟶ representationFamily X B}
  {Y : ColourEmbedding (plainProj (spectralFamily.proj X B)) (representationFamily.proj X B) col}

/-- **Universal colours of sheaves on local systems** keep coCartesian edges that identify new
labels. -/
theorem isCoCartesianEdge_adjoint_spectralFamily
    (hY : HasRestrictionValues (fromTupleSheaves X B) Y) {s t m n : ℕ}
    {a : Fin s → Fin (m + 1)} {b : Fin t → Fin (n + 1)}
    (f : (⟨PlainOperator.moduleObject s, m, a⟩ : LabelledOperator.{u + 1}) ⟶
      ⟨PlainOperator.moduleObject t, n, b⟩)
    {e} (he : IsCoCartesianEdge (pullback.snd (plainProj (spectralFamily.proj X B))
      (nerveMap LabelledOperator.relabel)) e)
    (hef : (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
      ComposableArrows.mk₁ f) :
    IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e) := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X B
  have := quasicategory_dgAlgebra k
  have hC (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  obtain ⟨V, hV, hVs⟩ := exists_newColours_of_spreadSheaves X B a
  obtain ⟨V', hV', hVs'⟩ := exists_newColours_of_spreadSheaves X B b
  obtain ⟨M, hM, hMD⟩ := exists_relabelled
    (⟨PlainOperator.moduleObject s, m, a⟩ : LabelledOperator.{u + 1})
    (isEquivalence_fromTupleSheaves X B (m + 1))
  obtain ⟨M', hM', hMD'⟩ := exists_relabelled
    (⟨PlainOperator.moduleObject t, n, b⟩ : LabelledOperator.{u + 1})
    (isEquivalence_fromTupleSheaves X B (n + 1))
  let φ : Labels.{u} m → Labels.{u} n := fun i => ⟨LabelledOperator.Hom.label f i.down⟩
  have hφ : Function.Surjective φ := fun ⟨j⟩ =>
    have ⟨i, hi⟩ := LabelledOperator.Hom.surjective f j
    ⟨⟨i⟩, congrArg ULift.up hi⟩
  -- the structure sheaf of the diagonal
  obtain ⟨o, ho⟩ := exists_sheafClass_eq (1 : SheafClasses (tuplesDeRham X (Labels.{u} n)))
  obtain ⟨C, hC, ⟨iC⟩⟩ := exists_acyclicOver_sheafPullback_iso hφ
    (p := 𝟙 (tuplesDeRham X _)) (f := 𝟙 _) (b := tuplesDiagonal X φ)
    (IsPullback.id_vert _) (hoObj o)
  replace hC := (congrArg (AcyclicOver · _ C)
    (Category.id_comp (tuplesToPower X (Labels.{u} m)))).mp hC
  obtain ⟨C, rfl⟩ := HomotopyCategory.mk_surjective C
  have hC₁ : pullbackClass (tuplesDiagonal X φ) (sheafClass C) = 1 :=
    (pullbackClass_sheafClass _ _).trans ((sheafClass_eq_iff.2 ⟨iC⟩).trans ho)
  let z (c : SheafClasses (spreadPrestack X B (Labels.{u} m))) :=
    (sheafPullback (spreadProj X B _) ⋙ Tori.tensorClass c).obj (hoObj C)
  have hz (c) := acyclicOver_twist (p := spreadProj X B _) (cutOut_constantOn _) c hC
  have := hM.2.1
  obtain ⟨i⟩ := (hY a hVs hMD).nonempty_iso_hoFunctor
  refine isCoCartesianEdge_rightAdjoint_of_carries Y.isOver
    (.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_representationFamily X B))
    (.of_isPullback (IsPullback.of_hasPullback _ _)
      (.of_isPullback (IsPullback.of_hasPullback _ _) hQ)) hV hV' (carries_newLabels f hVs hVs')
    hM hM' (s := underlyingPullback (tupleChange X B φ))
    (.relabelled hQ hMD ?_ (Tori.carries_fromTupleSheaves X B _)) (z := z)
    (w := fun c => (sheafPullback (restrictToTuple X B _)).obj (z c)) (fun c => ?_) (fun c v => ?_)
    (fun c v => ?_) (fun t ht => ?_) he hef
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMD').trans (Category.assoc _ _ _).symm)
  · exact ⟨(i.app (z c)).symm ≪≫ eqToIso (Functor.congr_obj (mapHo_comp _ _) _)⟩
  · exact (hz c).bijective_map_sheafPullback hφ (isPullback_spreadDiagonal X B hφ) v
  · refine AcyclicOver.bijective_map_sheafPullback hφ (isPullback_tupleChange X B φ)
      (p := prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} m)))
      (f := prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} n))) ?_ v
    have w : restrictToTuple X B (Labels.{u} m) ≫ spreadProj X B _ ≫ tuplesToPower X _ =
        prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} m)) ≫ tuplesToPower X _ :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (restrictToTuple_comp_spreadProj X B (Labels.{u} m)))
    exact w ▸ (hz c).sheafPullback_obj (restrictToTuple X B _)
  · refine (isIso_iff_yoneda_map_bijective t).2 fun K => ?_
    obtain ⟨K, rfl⟩ := HomotopyCategory.mk_surjective K
    obtain ⟨N, -, ⟨i⟩⟩ := exists_acyclicOver_sheafPullback_iso hφ
      (isPullback_spreadDiagonal X B hφ) (hoObj K)
    obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
    obtain ⟨Z, hZ⟩ := exists_sheafClass_eq
      (pullbackClass (spreadProj X B _) (sheafClass C) * sheafClass N)
    obtain ⟨j⟩ := nonempty_tensorClass_iso _ _ hZ
    have w : spreadDiagonal X B φ ≫ spreadProj X B _ = spreadProj X B _ ≫ tuplesDiagonal X φ :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_spreadDiagonal X B hφ).w)
    have hK : pullbackClass (spreadDiagonal X B φ) (sheafClass N) = sheafClass K :=
      (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 ⟨i⟩)
    have hr : sheafClass ((underlyingPullback (spreadDiagonal X B φ)).app _ Z) = sheafClass K := by
      rw [← pullbackClass_sheafClass, hZ, map_mul, hK, pullbackClass_pullbackClass, w,
        ← pullbackClass_pullbackClass, hC₁, map_one, one_mul]
    obtain ⟨i'⟩ := sheafClass_eq_iff.1 hr
    exact bijective_comp_of_iso
      ((mapHo (underlyingPullback (spreadDiagonal X B φ))).mapIso j ≪≫ i') t (ht (sheafClass N))

end SatakeTheory.CoarseFunctor

end
