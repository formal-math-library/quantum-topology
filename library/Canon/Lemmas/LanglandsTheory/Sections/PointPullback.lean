import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.Sections.FibrewiseIsofibration
import Canon.Lemmas.LanglandsTheory.Sections.Frame
import Canon.Lemmas.LanglandsTheory.Sections.PointFamilyFibration
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepIsofibration

/-!
# Pullback from the point over the scalars

Pullback from the point keeps the coCartesian edges of the families over the operators, and
followed by keeping the scalars it is the restriction of the family of complexes to the colours of
scalars, so that it is an isofibration over the scalars.

## Main results

* `LanglandsTheory.Sections.isCoCartesianEdge_toLocalSystems`: pullback keeps coCartesian edges.
* `LanglandsTheory.Sections.isIsofibration_toLocalSystems_toScalarBase`: the isofibration.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Sections

open LanglandsSpectral

section Keep

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W₁ W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω₁ : W₁ ⟶ nerve (Operation π)} {β₁ : W₁ ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})

/-- Pullback followed by restriction to kept colours is restriction along the composite map of
points. -/
theorem pullback_comp_keep (g : W₁ ⟶ W) (hω : g ≫ ω = ω₁) (hβ : g ≫ β = β₁)
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W₁)
    (hαω : α ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hαβ : α ≫ β₁ = pullback.snd _ _ ≫ β') :
    correspondenceFamily.pullback p g hω hβ ≫ correspondenceFamily.keep ι p α hαω hαβ =
      correspondenceFamily.keep ι p (α ≫ g) (by rw [Category.assoc, hω, hαω])
        (by rw [Category.assoc, hβ, hαβ]) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.1) ?_)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (partPoints.keep_fst _ _ _ _).trans (partPoints.keep_fst _ _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) (partPoints.keep_snd _ _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans (partPoints.keep_snd _ _ _ _).symm

end Keep

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Pullback from the point keeps coCartesian edges.** -/
theorem isCoCartesianEdge_toLocalSystems {e : (pointFamily k) _⦋1⦌}
    (he : IsCoCartesianEdge (pointFamily.proj k) e) :
    IsCoCartesianEdge (spectralFamily.proj X W)
      ((pointFamily.toLocalSystems X W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_pullback (leftFibrations_pointPairs k) (liftsAlongOutputs_pointPairs k)
    (SpectralFibration.leftFibrations_dgPointsOver X W)
    (SpectralFibration.liftsAlongOutputs_localSystemPoints X W) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) _ _ _ he

/-- The points over operations with scalar output among those of the point. -/
abbrev scalarPointMap :
    pullback (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
      (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _) ⟶
      pullback (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) :=
  spectralFamily.scalarColourPoints X W ≫
    dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
      (localSystemPoints.toPointSpaces X W) (lift_snd _ _)

omit [CharZero k] in
/-- They lie over the operations. -/
theorem scalarPointMap_operations :
    scalarPointMap X W ≫ pointOperations k =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1}) := by
  rw [← spectralFamily.scalarColourPoints_toOperation X W, scalarPointMap, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [dgPointsOverMap, pointOperations, pullback.lift_fst_assoc, Category.assoc, lift_fst]

omit [CharZero k] in
/-- They keep the dg algebras. -/
theorem scalarPointMap_algebras :
    scalarPointMap X W ≫ pointAlgebras k = pullback.snd _ _ ≫ pullback.snd _ _ := by
  rw [scalarPointMap, Category.assoc, dgPointsOverMap, pointAlgebras, pullback.lift_snd,
    spectralFamily.scalarColourPoints, pullback.lift_snd]

omit [CharZero k] in
/-- Such a point is given by its operation and its dg algebra. -/
theorem mono_scalarPointMap : Mono (scalarPointMap X W) := by
  have : (KeptOperation.toWhole scalarEmbedding.{u + 1}).Faithful := ⟨fun h => h⟩
  have : Mono (nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1})) :=
    mono_nerveMap_of_faithful _ fun ρ ρ' h => by
      obtain ⟨s, t, f, r⟩ := ρ
      obtain ⟨s', t', f', r'⟩ := ρ'
      injection h with hs ht hf hr
      subst hs ht
      obtain rfl := eq_of_heq hf
      obtain rfl := (scalarEmbedding.strictMono _).injective (eq_of_heq hr)
      rfl
  refine ⟨fun a b h => ?_⟩
  have hN : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _ := by
    rw [← cancel_mono (nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1})),
      Category.assoc, Category.assoc, ← scalarPointMap_operations X W, ← Category.assoc, h,
      Category.assoc]
  have hD : (a ≫ pullback.snd _ _) ≫ pullback.snd _ _ =
      (b ≫ pullback.snd _ _) ≫ pullback.snd _ _ := by
    rw [Category.assoc, Category.assoc, ← scalarPointMap_algebras X W, ← Category.assoc, h,
      Category.assoc]
  refine pullback.hom_ext hN (pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) hD)
  · have hc := pullback.condition (f := nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
      (g := pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _)
    simp only [Category.assoc, ← hc]
    rw [← Category.assoc, hN, Category.assoc]
  · have hc := pullback.condition
      (f := snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) (g := toAnimated k)
    simp only [Category.assoc, hc] at hD ⊢
    rw [reassoc_of% hD]

/-- The scalar families over the operators are an inner fibration. -/
theorem innerFibration_scalarBaseProj : InnerFibration (scalarBaseProj k) :=
  have := innerFibration_scalarFamily_proj k
  ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) InnerFibration.mem⟩

/-- The scalar families over the operators form a quasicategory. -/
theorem quasicategory_scalarBase : Quasicategory (scalarBase k) :=
  have := innerFibration_scalarBaseProj (k := k)
  quasicategory_of_innerFibration (scalarBaseProj k)

/-- Restriction of the complexes to the colours of scalars, over the operators. -/
abbrev pointToScalarBase : pointFamily k ⟶ scalarBase k :=
  pullback.lift
    (correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k) (scalarPointMap X W)
      (scalarPointMap_operations X W) (scalarPointMap_algebras X W))
    (pointFamily.proj k) (correspondenceFamily.keep_proj _ _ _ _ _)

/-- Pullback from the point followed by keeping the scalars is restriction to their colours. -/
theorem toLocalSystems_toScalarBase :
    pointFamily.toLocalSystems X W ≫ toScalarBase X W = pointToScalarBase X W := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (pointFamily.toLocalSystems X W ≫ ·)
      (pullback.lift_fst _ _ _)).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    exact pullback_comp_keep scalarEmbedding (moduleFamilyProj k)
      (dgPointsOverMap (a := (snd _ _ : pointSpaces k ⟶ animatedAlgebras k))
        (localSystemPoints.toPointSpaces X W) (lift_snd _ _)) _ _ _ _ _
  · exact (Category.assoc _ _ _).trans ((congrArg (pointFamily.toLocalSystems X W ≫ ·)
      (pullback.lift_snd _ _ _)).trans
        ((pointFamily.toLocalSystems_proj X W).trans (pullback.lift_snd _ _ _).symm))

/-- **Pullback from the point followed by keeping the scalars is an isofibration** over the
scalars. -/
theorem isIsofibration_toLocalSystems_toScalarBase :
    InfinityCat.IsIsofibration (pointFamily.toLocalSystems X W ≫ toScalarBase X W) := by
  rw [toLocalSystems_toScalarBase]
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := mono_scalarPointMap X W
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have : InnerFibration (pullback.lift
      (correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k) (scalarPointMap X W)
        (scalarPointMap_operations X W) (scalarPointMap_algebras X W))
      (correspondenceFamily.proj (pointOperations k) (pointAlgebras k) (moduleFamilyProj k))
      (correspondenceFamily.keep_proj _ _ _ _ _)) :=
    innerFibration_keep scalarEmbedding (moduleFamilyProj k) (scalarPointMap X W)
      (scalarPointMap_operations X W) (scalarPointMap_algebras X W) hp
      (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ (leftFibrations_pointPairs k) hp hpart h₀ hn)
      (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ leftFibrations_scalarPairs hp hpart h₀ hn)
  have := innerFibration_scalarBaseProj (k := k)
  have : InnerFibration
      (correspondenceFamily.proj (pointOperations k) (pointAlgebras k) (moduleFamilyProj k)) :=
    (isCoCartesianFibration_pointFamily k).1
  have := innerFibration_scalarFamily_proj k
  have : InnerFibration (pointToScalarBase X W) := ‹_›
  exact isIsofibration_of_fibrewise (pointToScalarBase X W) (pullback.lift_snd _ _ _)
    (isCoCartesianFibration_pointFamily k)
    (isIsofibration_fibreMap_keep scalarEmbedding (moduleFamilyProj k) (scalarPointMap X W)
      (scalarPointMap_operations X W) (scalarPointMap_algebras X W) hp)

end LanglandsTheory.Sections

end
