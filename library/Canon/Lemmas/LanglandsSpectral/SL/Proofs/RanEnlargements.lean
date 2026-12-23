import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FunctorTimes
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanIncidence

/-!
# Contractibility for pairs and enlargements of finite subsets

Over any base, pullback from pairs of finite subsets to their enlargements along the smaller end is
full, the pairs have the sheaves of the fibre product over the base, and pullback
from the marked points to the incidence over the Ran space is fully faithful (Gaitsgory, *Outline
of the proof of the geometric Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.full_sheafPullback_srcPair`
* `LanglandsSpectral.isEquivalence_sheafPullback_lift_pairs`
* `LanglandsSpectral.full_and_faithful_sheafPullback_markedInGraphs`
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack
open AlgebraicGeometry (IsSeparated LocallyOfFiniteType QuasiCompact GeometricallyConnected)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- An enlargement is the enlargement of its smaller end to the union of its ends. -/
theorem ι_subsetToUnion {C : Type*} [Category* C] (P : C ⥤ Type u) :
    (subsetEnlargements P).ι ≫ subsetToUnion P = 𝟙 _ := by
  ext R p
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Set.union_eq_self_of_subset_left p.2)))

section

variable [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [GeometricallyConnected X.hom] (S : Prestack k)

/-- Pullback along the smaller end of enlargements of pairs is full. -/
theorem full_sheafPullback_srcPair :
    (sheafPullback (ranEnlargements S X).srcPair).Full := by
  let P := algebraPoints X
  let R := finiteSubsets P
  let N := FunctorToTypes.prod (FunctorToTypes.prod (subsetPairs P) R) R
  let E := finiteSubsetsEnlargements P
  let Φ := (timesDeRham S).op ⋙ qcohHo
  let u : N ⟶ E.enlargedPairs := FunctorToTypes.prod.lift
    (FunctorToTypes.prod.lift
        (FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.fst)
        (FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.snd) ≫ subsetToUnion P)
    (FunctorToTypes.prod.lift
        (FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.fst ≫ FunctorToTypes.prod.snd)
        FunctorToTypes.prod.snd ≫ subsetToUnion P)
  let v : E.enlargedPairs ⟶ N := FunctorToTypes.prod.lift
    (FunctorToTypes.prod.lift E.srcPair (FunctorToTypes.prod.fst ≫ subsetTgt P))
    (FunctorToTypes.prod.snd ≫ subsetTgt P)
  have hv : v ≫ u = 𝟙 _ := by
    have e : v ≫ u = FunctorToTypes.prod.lift
        (FunctorToTypes.prod.fst ≫ (subsetEnlargements P).ι ≫ subsetToUnion P)
        (FunctorToTypes.prod.snd ≫ (subsetEnlargements P).ι ≫ subsetToUnion P) := rfl
    rw [e, ι_subsetToUnion P]
    rfl
  have := faithful_map_op_of_section Φ u v hv
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodMap_fst X S (subsetPairs P)
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodMap_fst X S
    (FunctorToTypes.prod (subsetPairs P) R)
  have h : (Φ.map (u ≫ E.srcPair).op).toFunctor.Full := by
    let a : N ⟶ FunctorToTypes.prod (subsetPairs P) R := FunctorToTypes.prod.fst
    let b : FunctorToTypes.prod (subsetPairs P) R ⟶ subsetPairs P := FunctorToTypes.prod.fst
    have : (Φ.map a.op).toFunctor.Full := ‹_›
    have : (Φ.map b.op).toFunctor.Full := ‹_›
    refine (congrArg Functor.Full (map_op_comp_toFunctor Φ a b)).mpr ?_
    exact Functor.Full.comp _ _
  rw [map_op_comp_toFunctor] at h
  exact Functor.Full.of_comp_faithful (Φ.map E.srcPair.op).toFunctor (Φ.map u.op).toFunctor

/-- **Marked contractibility for the incidence**: over any base, pullback from the points of `X`
to finite subsets with a point in the union of their graphs is fully faithful. -/
theorem full_and_faithful_sheafPullback_markedInGraphs :
    (sheafPullback ((timesDeRham S).map
        ((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd))).Full ∧
      (sheafPullback ((timesDeRham S).map
        ((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd))).Faithful :=
  full_and_faithful_sheafPullback_prodMap_markedSubsets X S (markedInGraphs X)
    (fun _ _ h _ => ⟨⟨_, h ⟨PUnit.unit, rfl⟩⟩, rfl⟩)
    (fun _ _ _ hT hy hp t => by
      obtain ⟨x, hx⟩ := hp t
      exact ⟨⟨x.1, hT x.2⟩, hy ▸ hx⟩)

end

variable (S : Prestack k)

omit [CharZero k] in
/-- The pairs times the base are the product over the base. -/
theorem isPullback_timesDeRham_prod (F G : CommAlgCat.{u} k ⥤ Type u) :
    IsPullback
      (Hom.points ((timesDeRham S).map (FunctorToTypes.prod.snd (F := F) (G := G))))
      (Hom.points ((timesDeRham S).map (FunctorToTypes.prod.fst (F := F) (G := G))))
      (Hom.points (prod.fst S ((functorDeRham k).obj G)))
      (Hom.points (prod.fst S ((functorDeRham k).obj F))) := by
  let D := (functorDeRham k).obj (FunctorToTypes.prod F G)
  let f := (functorDeRham k).map (FunctorToTypes.prod.fst (F := F) (G := G))
  let g := (functorDeRham k).map (FunctorToTypes.prod.snd (F := F) (G := G))
  let m := (timesDeRham S).map (FunctorToTypes.prod.fst (F := F) (G := G))
  let n := (timesDeRham S).map (FunctorToTypes.prod.snd (F := F) (G := G))
  have hm₁ : m ≫ prod.fst S _ = prod.fst S D := timesDeRham_map_fst S _
  have hn₁ : n ≫ prod.fst S _ = prod.fst S D := timesDeRham_map_fst S _
  have hm₂ : m ≫ prod.snd S _ = prod.snd S D ≫ f := Prestack.prod.map_snd _ _
  have hn₂ : n ≫ prod.snd S _ = prod.snd S D ≫ g := Prestack.prod.map_snd _ _
  have h₁ : IsPullback (Hom.points (prod.snd S D)) (Hom.points m) (Hom.points f)
      (Hom.points (prod.snd S ((functorDeRham k).obj F))) := by
    refine IsPullback.of_bot ?_ (congrArg Hom.points hm₂).symm
      (IsPullback.of_hasPullback S.proj ((functorDeRham k).obj F).proj).flip
    rw [Hom.points_proj f]
    refine (congrArg (fun w => IsPullback (Hom.points (prod.snd S D)) w D.proj S.proj) ?_).mp
      (IsPullback.of_hasPullback S.proj D.proj).flip
    exact (congrArg Hom.points hm₁).symm
  refine IsPullback.of_right ?_ (congrArg Hom.points (hn₁.trans hm₁.symm) :)
    (IsPullback.of_hasPullback S.proj ((functorDeRham k).obj G).proj).flip
  refine (?_ : IsPullback _ _ _ (pullback.fst S.proj ((functorDeRham k).obj F).proj ≫ S.proj))
  rw [pullback.condition]
  refine (congrArg (fun w => IsPullback w (Hom.points m) ((functorDeRham k).obj G).proj
    (Prestack.prod S ((functorDeRham k).obj F)).proj) (congrArg Hom.points hn₂).symm).mp ?_
  have h := h₁.paste_horiz (isPullback_functorDeRham_prod F G).flip
  exact (congrArg (IsPullback _ (Hom.points m) _)
    (Hom.points_proj (prod.snd S ((functorDeRham k).obj F)))).mp h

/-- **The pairs have the sheaves of the fibre product over the base.** -/
theorem isEquivalence_sheafPullback_lift_pairs :
    (sheafPullback (fibreProduct.lift (ranEnlargements S X).snd (ranEnlargements S X).fst
      (ranEnlargements S X).fst_comp)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hR : leftFibrations (Hom.points (prod.fst S (ranSpace X))) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) S.proj (ranSpace X).proj
      (ranSpace X).property
  exact isEquivalence_qcohHo_map_lift_right _ _ hR
    (isPullback_timesDeRham_prod S (finiteSubsets (algebraPoints X))
      (finiteSubsets (algebraPoints X))) _

end LanglandsSpectral

end
