import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientProjection
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PerfectEquivalences
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LeftAdjointColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PerfectFibresBaseChange
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# The round trip of an evaluation map

Let `ev : L × T ⟶ W` have perfect fibres over affines and `Z` be its fibre product with itself.
Pushing forward along `ev` what is pulled back from `L`, pulling it back again and applying the
left adjoint of pullback to `L` is, by base change, commutation with pushforward and the
projection formulas, a transform with kernel on `L × L` the pushforward of the unit of `Z`.  So it
is the identity as soon as some isomorphism makes that kernel the one of the identity.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.nonempty_evaluationRoundTrip_iso_id`: the criterion.
* `LanglandsSpectral.exists_adjunction_iso_tensorLeft`: a map with affine path replacement, as
  the map to the pairs of points is for affine diagonal, is such that `r_* r^*` is tensoring with
  `r_* 𝟙`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal MonoidalCategory

noncomputable section

namespace LanglandsSpectral

/-- A pair of points with equal values of `ev` goes to the two points of `L` and the parameter
of the first. -/
def evaluationPairMap {k : Type u} [CommRing k] {L T W : Prestack k} (ev : prod L T ⟶ W) :
    fibreProduct ev ev ⟶ prod (prod L L) T :=
  prod.lift (prod.lift (fibreProduct.snd ev ev ≫ prod.fst L T)
    (fibreProduct.fst ev ev ≫ prod.fst L T)) (fibreProduct.fst ev ev ≫ prod.snd L T)

/-- The product with `T` of the second projection of `L × L` is a strict pullback. -/
theorem isPullback_prodMap_snd {k : Type u} [CommRing k] (L T : Prestack k) :
    IsPullback (prod.map (prod.snd L L) (𝟙 T)).hom.left (prod.fst (prod L L) T).hom.left
      (prod.fst L T).hom.left (prod.snd L L).hom.left := by
  have hA : IsPullback (Hom.points (prod.fst (prod L L) T)) (Hom.points (prod.snd (prod L L) T))
      (prod L L).proj T.proj := IsPullback.of_hasPullback _ _
  have hB : IsPullback (Hom.points (prod.fst L T)) (Hom.points (prod.snd L T)) L.proj T.proj :=
    IsPullback.of_hasPullback _ _
  refine (IsPullback.of_bot (h₁₁ := Hom.points (prod.fst (prod L L) T))
    (v₁₁ := Hom.points (prod.map (prod.snd L L) (𝟙 T))) ?_ ?_ hB).flip
  · have e : Hom.points (prod.map (prod.snd L L) (𝟙 T)) ≫ Hom.points (prod.snd L T) =
        Hom.points (prod.snd (prod L L) T) :=
      congrArg (fun m : prod (prod L L) T ⟶ T => Hom.points m)
        ((prod.map_snd _ _).trans (Category.comp_id _))
    rw [e, Hom.points_proj]
    exact hA
  · exact (congrArg (fun m : prod (prod L L) T ⟶ L => Hom.points m) (prod.map_fst _ _)).symm

/-- A map affine on dg points is affine on points, dg algebras modelling animated algebras. -/
theorem isAffineMorphism_points_of_dgPointsMap {k : Type u} [Field k] [CharZero k]
    {Y Z : Prestack k} (g : Y ⟶ Z) (h : IsAffineMorphism (dgPointsMap g)) :
      IsAffineMorphism (Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints Z
  have hT := isEquivalence_toAnimated k
  have h' := h.comp (isAffineMorphism_of_isEquivalence (isEquivalence_dgPoints_fst hT Z))
  rw [← (isPullback_dgPointsMap g).w] at h'
  exact IsAffineMorphism.of_isEquivalence_comp h' (isEquivalence_dgPoints_fst hT Y)

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {L T W : Prestack k}

/-- **Along a map with affine path replacement a pull-push is tensoring with the pushforward of
the unit.** -/
theorem exists_adjunction_iso_tensorLeft {Y Z : Prestack k} (r : Y ⟶ Z)
    (hr : IsAffineMorphism (dgPointsMap (pathReplacement.proj r))) :
    ∃ (Γ : _) (_ : colourPullback hq r ⊣ Γ),
      Nonempty (colourPullback hq r ⋙ Γ ≅ MonoidalCategory.tensorLeft (Γ.obj (𝟙_ _))) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨Γ, adj, ⟨i⟩⟩ := exists_iso_tensorRight_of_affine hq (pathReplacement.proj r)
    (pathReplacement.leftFibrations_points r) (isAffineMorphism_points_of_dgPointsMap _ hr)
  have := isEquivalence_qcohHo_map_incl r
  have := isEquivalence_colourPullback hq (pathReplacement.incl r)
  let E := (colourPullback hq (pathReplacement.incl r)).asEquivalence
  let c : colourPullback hq (pathReplacement.proj r) ⋙ E.functor ≅ colourPullback hq r :=
    colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq r)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback (pathReplacement.incl_proj r)))
  refine ⟨E.inverse ⋙ Γ, (adj.comp E.toAdjunction).ofNatIsoLeft c, ⟨?_⟩⟩
  exact Functor.isoWhiskerRight c.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm Γ ≪≫ Γ.leftUnitor) ≪≫ i ≪≫
    (MonoidalCategory.tensoringRight _).mapIso (Γ.mapIso (E.unitIso.app _ ≪≫ E.inverse.mapIso
      (Functor.Monoidal.εIso (colourPullback hq (pathReplacement.incl r))).symm)) ≪≫
    (BraidedCategory.tensorLeftIsoTensorRight _).symm

variable (hL : IsPerfectArtinStack L) (hT : IsUniversallyLeftAdjointable (prod.fst L T))
  (ev : prod L T ⟶ W) (hev : ∀ (A : Prestack k) (a : A ⟶ W),
    (∃ y : (dgPoints A : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct a ev) : SSet.{u + 1}) ∧
        ∀ x : (QCoh (fibreProduct a ev) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
          InfinityCat.IsDualisable (qcohProj (fibreProduct a ev)) x)

include hL hT hev in
/-- **The round trip of evaluation is the identity**, as soon as its kernel is that of the
identity. -/
theorem nonempty_evaluationRoundTrip_iso_id {G} (adj : colourPullback hq ev ⊣ G) {push}
    (adjp : push ⊣ colourPullback hq (prod.fst L T)) {Γ}
    (adjr : colourPullback hq (evaluationPairMap ev) ⊣ Γ)
    (hr : Nonempty (colourPullback hq (evaluationPairMap ev) ⋙ Γ ≅
      MonoidalCategory.tensorLeft (Γ.obj (𝟙_ _)))) {push'}
    (adjb : push' ⊣ colourPullback hq (prod.fst (prod L L) T)) {Δ}
    (adjΔ : colourPullback hq (prod.lift (𝟙 L) (𝟙 L)) ⊣ Δ)
    (hK : push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _)) :
    Nonempty ((colourPullback hq (prod.fst L T) ⋙ G) ⋙ (colourPullback hq ev ⋙ push) ≅ 𝟭 _) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hLL := isPerfectArtinStack_prod_of_perfect hL hL
  have hπl : SSet.leftFibrations (prod.fst L T).hom.left := leftFibrations_points_prodFst L T
  have h := isPullback_prodMap_snd L T
  have := isLeftAdjoint_colourPullback_of_isPullback hq _ hLL hL _ hπl _ _ h
  let adjR' := Adjunction.ofIsLeftAdjoint (colourPullback hq (prod.map (prod.snd L L) (𝟙 T)))
  obtain ⟨Gf, ⟨af⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange (prod.snd L L)
    (underlyingQCat (qcohMonoidal hq (prod L L))).property
    (underlyingQCat (qcohMonoidal hq L)).property hLL hL
  let af' : InfinityCat.Adjunction (qcatPullback hq (prod.snd L L)) Gf := af
  have := isLeftAdjoint_colourFunctor
    (isSymmetricMonoidalFunctor_pullback hq (prod.snd L L)) af'
  let adjR := Adjunction.ofIsLeftAdjoint (colourPullback hq (prod.snd L L))
  obtain ⟨swap⟩ := nonempty_pushforward_swap hq _ hLL hL _ hπl hT _ _ h adjR adjR' adjp adjb
  -- base change along `ev` and the transform with kernel `Γ 1`
  obtain ⟨G', ⟨adj'⟩⟩ := exists_adjunction_colourPullback hq ev hev ev
  obtain ⟨bc⟩ := nonempty_baseChange_of_perfect_fibres hq ev hev ev adj adj'
  have hfst : evaluationPairMap ev ≫ prod.map (prod.snd L L) (𝟙 T) = fibreProduct.fst ev ev := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, ← Category.assoc, evaluationPairMap, prod.lift_fst,
        prod.lift_snd]
    · rw [Category.assoc, prod.map_snd, Category.comp_id, evaluationPairMap, prod.lift_snd]
  have hsnd : evaluationPairMap ev ≫ prod.fst (prod L L) T ≫ prod.fst L L =
      fibreProduct.snd ev ev ≫ prod.fst L T := by
    rw [evaluationPairMap, ← Category.assoc, prod.lift_fst, prod.lift_fst]
  let i : G' ≅ Γ ⋙ _ := adj'.rightAdjointUniq ((adjR'.comp adjr).ofNatIsoLeft
    (colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst ev ev))
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback hfst))))
  obtain ⟨ker⟩ := hr
  let sq : colourPullback hq (prod.fst L T) ⋙ colourPullback hq (fibreProduct.snd ev ev) ≅
      colourPullback hq (prod.fst L L) ⋙ colourPullback hq (prod.fst (prod L L) T) ⋙
        colourPullback hq (evaluationPairMap ev) :=
    colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq _)
        ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback hsnd.symm)) ≪≫
      (colourMapComp _ _ _ (pullback_comp _ _).symm).symm ≪≫
        Functor.isoWhiskerRight (colourMapComp _ _
          (isSymmetricMonoidalFunctor_pullback hq _) (pullback_comp _ _).symm).symm _ ≪≫
          Functor.associator _ _ _
  have hE : colourPullback hq (prod.fst L T) ⋙ G ⋙ colourPullback hq ev ≅
      colourPullback hq (prod.fst L L) ⋙ colourPullback hq (prod.fst (prod L L) T) ⋙
        MonoidalCategory.tensorLeft (Γ.obj (𝟙_ _)) ⋙ _ :=
    Functor.isoWhiskerLeft _ bc ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight sq G' ≪≫ Functor.isoWhiskerLeft _ i ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
          ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ker _))
  -- the diagonal is a section of both projections
  obtain ⟨Gd, ⟨ad⟩⟩ := exists_adjunction_underlyingPullback hq exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange (prod.lift (𝟙 L) (𝟙 L))
    (underlyingQCat (qcohMonoidal hq L)).property
    (underlyingQCat (qcohMonoidal hq (prod L L))).property hL hLL
  let ad' : InfinityCat.Adjunction (qcatPullback hq (prod.lift (𝟙 L) (𝟙 L))) Gd := ad
  have hpf := satisfiesProjectionFormula_pullback hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory isStableCategory_moduleCategory
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
    (prod.lift (𝟙 L) (𝟙 L)) hL hLL ad
  obtain ⟨hs⟩ := nonempty_colourPullback_section hq (g := prod.lift (𝟙 L) (𝟙 L))
    (prod.lift_fst (𝟙 L) (𝟙 L))
  obtain ⟨hd⟩ := nonempty_colourPullback_section hq (g := prod.lift (𝟙 L) (𝟙 L))
    (prod.lift_snd (𝟙 L) (𝟙 L))
  obtain ⟨hD⟩ := nonempty_iso_id_of_diagonal adjΔ
    (fun X => Operators.isIso_projectionMapRight
      (isSymmetricMonoidalFunctor_pullback hq (prod.lift (𝟙 L) (𝟙 L))) ad' hpf adjΔ _ X) hs adjR hd
  have hTb := hT.of_isPullback hπl h
  obtain ⟨e⟩ := nonempty_roundTrip_iso_id adjb swap
    (fun N η hη X => isUniversalArrowTo_whiskerRight_colourPullback hq hTb hη X) hE hK hD
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫ e⟩

end LanglandsSpectral
