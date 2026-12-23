import Canon.DerivedGeometry.PointsFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.ClusterColours
import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Points

/-!
# The sheaves over a colour of Hecke kind

The family of representations has over a colour of Hecke kind the quasi-coherent sheaves on a
prestack: on the maps to `W` from the de Rham stacks of formal neighbourhoods, over the locus in a
power of the curve where points of different clusters are disjoint.

## Main definitions and results

* `LanglandsTheory.fromClusterSheaves X W I`: the sheaves as objects of the fibre, an equivalence by
  `LanglandsTheory.isEquivalence_fromClusterSheaves`.
* `LanglandsTheory.exists_isEquivalence_fibre`: the same for any presentation of the locus.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  FurtherNotions SatakeTheory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

section Clusters

variable {m : ℕ} (I : ClusterSet.{u} m)

omit [CharZero k] in
/-- The maps from neighbourhoods over the identity operation keep their algebras. -/
theorem toDgPoints_cluster_algebra :
    ((clusterTuplesAt I X).toDgPoints W ≫
        Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W)) ≫
      Prestack.dgPoints.algebra _ = TuplesAt.toDGAlgebra W := by
  rw [Category.assoc, Prestack.dgPointsMap_algebra, TuplesAt.toDgPoints_algebra]

/-- The sheaves on the maps from neighbourhoods over the disjoint locus, as objects over the colour
with these labels and clusters. -/
def fromClusterSheaves :
    (Prestack.QCoh (spreadOver X W (clusterOverRan I X).toRan) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm I.colour) :=
  correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := I.colour) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _
    (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (spreadOver X W (clusterOverRan I X).toRan))
    ((clusterTuplesAt I X).toDgPoints W ≫
      Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W))
    (toDgPoints_cluster_algebra X W I)

/-- **The objects over a colour of Hecke kind are sheaves.** -/
theorem isEquivalence_fromClusterSheaves : IsEquivalence (fromClusterSheaves X W I) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have := (isCoCartesianFibration_representationFamily X W).1
  have : SSet.Quasicategory (tupleFibre
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)
      (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k))
      (moduleFamilyProj k) (ComposableArrows.mk₀ I.colour)) :=
    quasicategory_fibre (representationFamily.proj X W) (nerveEquiv.symm I.colour)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := (clusterOverRan I X).isIso_toSpreadOver W
  have : IsIso (Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W)) :=
    inferInstanceAs (IsIso ((Prestack.dgPointsFunctor k).map _))
  have h := (clusterTuplesAt I X).descends_toDgPoints W hq (lift (𝟙 _) (SSet.const (NFin.pt 1)))
  rw [← Prestack.dgPointsMap_algebra ((clusterOverRan I X).toSpreadOver W), Category.assoc] at h
  have h' := MarkedPair.Descends.comp (MarkedPair.descends_of_isIso hq
    (Prestack.dgPointsMap ((clusterOverRan I X).toSpreadOver W))) h
  rw [comp_lift, Category.comp_id, SSet.comp_const] at h'
  exact LevelFibre.isEquivalence_sectionsToFibre (π := FactorisationOperad.toFinPtd)
    (X := I.colour) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _ _ _ _
    (toDgPoints_cluster_algebra X W I) (isCoCartesianFamily_moduleFamilyProj k).1 h'

end Clusters

/-- A colour of Hecke kind has the labels and clusters of a set. -/
theorem exists_clusterSet (c : FactorisationColour.{u + 1}) (hc : c.isHecke = true) :
    ∃ (m : ℕ) (I : ClusterSet.{u} m), c = ⟨I.last, Setoid.ker I.cluster, true⟩ := by
  obtain ⟨n, s, _⟩ := c
  obtain rfl := hc
  have : Finite (Quotient s) := Quotient.finite s
  have : Nonempty (Quotient s) := ⟨⟦0⟧⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Quotient s)).ne'
  let e : Quotient s ≃ Fin (m + 1) := (Finite.equivFin _).trans (finCongr hm)
  refine ⟨m, ⟨n, e ∘ Quotient.mk s, e.surjective.comp Quotient.mk_surjective⟩, ?_⟩
  congr
  ext i j
  exact (Quotient.eq (r := s)).symm.trans e.injective.eq_iff.symm

omit [CharZero k] in
/-- The tuples of points with disjoint clusters, in the two presentations, have the same sets of
entries. -/
theorem exists_iso_clusterTuples {m : ℕ} (I : ClusterSet.{u} m)
    (M : Subfunctor (tupleFunctor X (Labels.{u} I.last)))
    (hM : ∀ R x, x ∈ M.obj R ↔
      IsClusterDisjoint X ⟨I.last, Setoid.ker I.cluster, true⟩ fun i => x.down ⟨i⟩) :
    ∃ e : nerveElements (animatedAlgebras.reducedPiZero k) M.toFunctor ≅ (clusterTuples X I).obj,
      e.hom.left ≫ Prestack.Hom.points (clusterOverRan I X).toRan =
        (elementsOverMap _ M.ι).left ≫ Prestack.Hom.points (tupleRange X _) := by
  let δ : M.toFunctor ⟶ (disjointMarks X I).toFunctor ⋙ uliftFunctor.{u + 1} :=
    { app R := ↾fun x => ⟨⟨x.1.down, fun i j h => (hM R x.1).1 x.2 i.down j.down h⟩⟩
      naturality _ _ _ := rfl }
  have : IsIso δ := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ δ fun R => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro x y h
      exact Subtype.ext (ULift.ext _ _ (congrArg (fun z => z.down.1) h))
    · intro x
      exact ⟨⟨⟨x.down.1⟩, (hM R _).2 fun i j h => x.down.2 ⟨i⟩ ⟨j⟩ h⟩, rfl⟩
  have : IsIso ((Over.forget _).map (elementsToDeRham δ)) := isIso_elementsToDeRham δ
  have hδ : IsIso (elementsToDeRham δ) := isIso_of_reflects_iso _ (Over.forget _)
  refine ⟨@asIso _ _ _ _ _ hδ, ?_⟩
  have h := elementsToDeRham_naturality δ (tupleMarks X _).hom M.ι (disjointMarks X I).ι rfl
  have e : (clusterOverRan I X).toRan = (functorDeRham k).map ((disjointMarks X I).ι) ≫
      (functorDeRham k).map (rangeMarks X _) := by
    refine ((functorDeRham k).map_comp _ _).symm.trans
      ((congrArg (functorDeRham k).map (disjointMarks.entries_union X I)).trans ?_)
    exact (functorDeRham k).map_comp _ _
  rw [e]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (congrArg CommaMorphism.left h).symm).trans ?_)
  exact Category.assoc _ _ _

/-- The fibre over the colour of labels with clusters, for any presentation of the locus. -/
theorem exists_isEquivalence_clusterFibre {m : ℕ} (I : ClusterSet.{u} m)
    (M : Subfunctor (tupleFunctor X (Labels.{u} I.last)))
    (hM : ∀ R x, x ∈ M.obj R ↔
      IsClusterDisjoint X ⟨I.last, Setoid.ker I.cluster, true⟩ fun i => x.down ⟨i⟩)
    {T : Prestack k} (j : T ⟶ spreadPrestack X W (Labels.{u} I.last))
    (q : T.points ⟶ (nerveElements (animatedAlgebras.reducedPiZero k) M.toFunctor).left)
    (sq : IsPullback (Prestack.Hom.points j) q (Prestack.Hom.points (spreadProj X W _))
      (elementsOverMap _ M.ι).left) :
    ∃ F : (Prestack.QCoh T : SSet.{u + 1}) ⟶
        fibre (representationFamily.proj X W) (nerveEquiv.symm I.colour), IsEquivalence F := by
  obtain ⟨e, he⟩ := exists_iso_clusterTuples X I M hM
  have sq' : IsPullback (Prestack.Hom.points j ≫ Prestack.Hom.points (spreadRange X W _))
      (q ≫ e.hom.left) (Prestack.Hom.points (ranSpreadProj X W))
      (Prestack.Hom.points (clusterOverRan I X).toRan) :=
    (sq.paste_horiz (isPullback_spreadRange X W (Labels.{u} I.last))).of_iso (Iso.refl _)
      (Iso.refl _) ((Over.forget _).mapIso e) (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans he.symm)
  let E : T ≅ spreadOver X W (clusterOverRan I X).toRan :=
    ObjectProperty.isoMk _ (Over.isoMk (sq'.isoIsPullback _ _ (spreadOver.isPullback X W _)) (by
      refine (congrArg (_ ≫ ·) (Prestack.Hom.points_proj (spreadOver.toRan X W _)).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (IsPullback.isoIsPullback_hom_fst _ _ sq' _)).trans ?_)
      exact Prestack.Hom.points_proj (j ≫ spreadRange X W _)))
  have h₁ : Prestack.underlyingPullback E.hom ≫ Prestack.underlyingPullback E.inv = 𝟙 _ := by
    rw [← Prestack.underlyingPullback_comp, E.inv_hom_id, Prestack.underlyingPullback_id]
  have : IsIso (Prestack.underlyingPullback E.hom) := ⟨Prestack.underlyingPullback E.inv, h₁, by
    rw [← Prestack.underlyingPullback_comp, E.hom_inv_id, Prestack.underlyingPullback_id]⟩
  have hF := isEquivalence_fromClusterSheaves X W I
  have := hF.1
  refine ⟨Prestack.underlyingPullback E.inv ≫ fromClusterSheaves X W I,
    (isEquivalence_of_isIso (Prestack.underlyingPullback E.hom)).of_comp_left ?_⟩
  rwa [reassoc_of% h₁]

/-- **The objects over a colour of Hecke kind are the sheaves on the maps from neighbourhoods**
over the locus `M` of tuples with disjoint clusters in the power of the curve. -/
theorem exists_isEquivalence_fibre (c : FactorisationColour.{u + 1}) (hc : c.isHecke = true)
    (M : Subfunctor (tupleFunctor X (Labels.{u} c.size)))
    (hM : ∀ R x, x ∈ M.obj R ↔ IsClusterDisjoint X c fun i => x.down ⟨i⟩) {T : Prestack k}
    (j : T ⟶ spreadPrestack X W (Labels.{u} c.size))
    (q : T.points ⟶ (nerveElements (animatedAlgebras.reducedPiZero k) M.toFunctor).left)
    (sq : IsPullback (Prestack.Hom.points j) q (Prestack.Hom.points (spreadProj X W _))
      (elementsOverMap _ M.ι).left) :
    ∃ F : (Prestack.QCoh T : SSet.{u + 1}) ⟶
        fibre (representationFamily.proj X W) (nerveEquiv.symm ⟨FinPtd.of 1, fun _ => c⟩),
      IsEquivalence F := by
  obtain ⟨m, I, rfl⟩ := exists_clusterSet c hc
  exact exists_isEquivalence_clusterFibre X W I M hM j q sq

end LanglandsTheory

end
