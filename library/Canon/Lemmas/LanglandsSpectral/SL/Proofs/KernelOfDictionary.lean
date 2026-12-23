import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffinePushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.HomologyConnective
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelSwap
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEvaluationFibres
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanLiftsDgBijective
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitAlgebraConservative

/-!
# The kernel over the Ran space from the dictionary of algebras

For local systems with affine fibres of evaluation and affine diagonal, the homology of the
kernel of evaluation over the Ran space is the pushforward of the unit along the diagonal, given
that connective algebras are affine and that left adjoints of pullback along `U × Ran ⟶ U` keep
connective sheaves for affine `U` (Gaitsgory, *Outline of the proof of the geometric Langlands
conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.full_and_faithful_sheafPullback_incidenceTimes`;
* `LanglandsSpectral.isAffineMorphism_pathsEnds`, `LanglandsSpectral.isAffineMorphism_ranPathsEnds`;
* `LanglandsSpectral.nonempty_ranKernel_iso_of_dictionary`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry (GeometricallyConnected IsProper IsSeparated LocallyOfFiniteType
    QuasiCompact)
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

section

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [IsSeparated X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [GeometricallyConnected X.hom]

/-- **The incidence has the sheaves of the curve**: pullback along `T × incidence ⟶ T × X_dR` is
fully faithful. -/
theorem full_and_faithful_sheafPullback_incidenceTimes (T : Prestack k) :
    (sheafPullback (incidenceTimes X T)).Full ∧ (sheafPullback (incidenceTimes X T)).Faithful := by
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_markedInGraphs X T
  let e : marks (algebraPoints X) PUnit.{u + 1} ≅ algebraPoints X :=
    NatIso.ofComponents (fun _ => Equiv.toIso (Equiv.funUnique _ _)) fun _ => rfl
  let Φ := (timesDeRham T).op ⋙ qcohHo
  have hmap : incidenceTimes X T =
      (timesDeRham T).map (((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd) ≫ e.hom) := rfl
  have he : (Φ.map e.hom.op).toFunctor.IsEquivalence :=
    (Cat.equivOfIso (Φ.mapIso e.op)).isEquivalence_functor
  rw [hmap]
  change (Φ.map (((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd) ≫ e.hom).op).toFunctor.Full ∧
    (Φ.map (((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd) ≫ e.hom).op).toFunctor.Faithful
  rw [map_op_comp_toFunctor]
  have hf : (Φ.map ((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd).op).toFunctor.Full := ‹_›
  have hf' : (Φ.map ((markedInGraphs X).ι ≫ FunctorToTypes.prod.snd).op).toFunctor.Faithful :=
    ‹_›
  exact ⟨Functor.Full.comp _ _, Functor.Faithful.comp _ _⟩

end

omit [CharZero k] in
/-- **Paths are affine over their ends** when the diagonal is affine. -/
theorem isAffineMorphism_pathsEnds {W : Prestack k} (h : HasAffineDiagonal W.proj) :
    IsAffineMorphism (Hom.points (pathsEnds W)) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base W
  have := pointSlice.quasicategory_base (fibreProduct (𝟙 W) (𝟙 W))
  have := pointSlice.quasicategory_base (Prestack.prod W W)
  have hi : InfinityCat.IsEquivalence (Hom.points (pathReplacement.incl (𝟙 W))) :=
    isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_section
      (pathReplacement.incl_snd (𝟙 W))
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id (𝟙 W : W ⟶ W).hom W.property))
  refine IsAffineMorphism.of_isEquivalence_comp (i := Hom.points (pathReplacement.incl (𝟙 W))) ?_ hi
  have e : Hom.points (pathReplacement.incl (𝟙 W)) ≫ Hom.points (pathsEnds W) =
      pullback.diagonal W.proj := by
    refine (congrArg (fun m : W ⟶ Prestack.prod W W => Hom.points m) (incl_pathsEnds W)).trans
      (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (pullback.diagonal_fst _).symm
    · exact (pullback.lift_snd _ _ _).trans (pullback.diagonal_snd _).symm
  rw [e]
  exact (hasAffineDiagonal_iff W.property).1 h

variable (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Pairs with paths near a finite subset are affine over their ends**, when restriction to
tuples has affine fibres. -/
theorem isAffineMorphism_ranPathsEnds
    (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (dgPointsMap (pathReplacement.proj
          (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
            (restrictToTuple X W (ULift.down I).carrier))))) :
    IsAffineMorphism (Hom.points (ranPathsEnds X W)) := by
  have := animatedAlgebras.quasicategory k
  let L := localSystems X W
  let σT := Prestack.prod.map (pairsExchange L) (𝟙 (ranSpace X))
  have h := (isAffineMorphism_pathReplacement_iff _).1
    (isAffineMorphism_evaluationPairMap (ranEvaluation X W)
      (isAffineMorphism_points_fibreToProd_ranEvaluation X W haff))
  have := pointSlice.quasicategory_base (Prestack.prod (Prestack.prod L L) (ranSpace X))
  have hσ : Hom.points σT ≫ Hom.points σT = 𝟙 _ :=
    congrArg (fun m : Prestack.prod (Prestack.prod L L) (ranSpace X) ⟶ _ => Hom.points m)
      (pairsExchangeTimes_involution L (ranSpace X))
  rw [← show Hom.points (evaluationPairMap (ranEvaluation X W)) ≫ Hom.points σT =
      Hom.points (ranPathsEnds X W) from
    congrArg (fun m : ranPaths X W ⟶ _ => Hom.points m) (evaluationPairMap_exchange X W)]
  exact h.comp (isAffineMorphism_of_iso ⟨Hom.points σT, Hom.points σT, hσ, hσ⟩)

set_option maxHeartbeats 800000 in
/-- **The kernel of evaluation over the Ran space is that of the identity**, from the dictionary
of algebras and connectivity over affines. -/
theorem nonempty_ranKernel_iso_of_dictionary [GeometricallyConnected X.hom] [IsProper X.hom]
    [SSet.Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (hW : HasAffineDiagonal W.proj) (hL : HasAffineDiagonal (localSystems X W).proj)
    (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        IsAffineMorphism (dgPointsMap (pathReplacement.proj
          (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
            (restrictToTuple X W (ULift.down I).carrier)))))
    (hdict : ∀ B ∈ connectiveAlgebras k, ∃ (A : (DGAlgebra k) _⦋0⦌)
      (η : Edge B ((unitAlgebras k).app _ A)), IsUniversalArrow (unitAlgebras k) η ∧
        IsQuasiIsoEdge ((algebraFamilyForget k).app _ η.edge))
    (hconn : ∀ (U : Prestack k), (∃ w : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w) →
      ∀ (N : qcohHo.obj (op (Prestack.prod U (ranSpace X)))) (A : qcohHo.obj (op U))
        (a : N ⟶ (sheafPullback (Prestack.prod.fst U (ranSpace X))).obj A), connectiveHo _ N →
          (sheafPullback (Prestack.prod.fst U (ranSpace X))).IsUniversalArrowTo a →
            connectiveHo U A)
    {Γ} (adjr : Prestack.colourPullback hq (evaluationPairMap (ranEvaluation X W)) ⊣ Γ) {push'}
    (adjb : push' ⊣ Prestack.colourPullback hq (Prestack.prod.fst
      (Prestack.prod (localSystems X W) (localSystems X W)) (ranSpace X))) {Δ}
    (adjΔ : Prestack.colourPullback hq
      (Prestack.prod.lift (𝟙 (localSystems X W)) (𝟙 (localSystems X W))) ⊣ Δ) :
    Nonempty (push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _)) := by
  have hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e) :=
    fun _ he => isCartesianEdge_algebraFamilyForget k he
  have hcons : ∀ {A A' : (DGAlgebra k) _⦋0⦌} (g : Edge A A'),
      SSet.IsCartesianEdge (algebraFamilyProj k) ((unitAlgebras k).app _ g.edge) →
        IsInvertibleEdge g := fun g => isInvertibleEdge_of_isCartesianEdge_unitAlgebras g
  have hr := leftFibrations_ranPathsEnds X W
  have hhr := isAffineMorphism_ranPathsEnds X W haff
  obtain ⟨b, mB, hmB, hyB, -⟩ := exists_affineDictionary hdict hcons (ranPathsEnds X W) hr hhr
  refine nonempty_ranKernel_iso_diagonal hq X W (fun adjr' _ adjp _ adjq => ?_) adjr adjb adjΔ
  refine nonempty_ranKernel_iso_paths X W (isAffineMorphism_pathsEnds hL) hhr
    (fun g hg ha => exists_affineDictionary hdict hcons g hg ha)
    (fun C hC => exists_point_connectiveFamily hdict (systemsPairs X W) C hC) hcart
    (fun C _ adj u hu y => mem_connectiveAlgebras_of_isUniversalArrowTo
      (isUniversallyLeftAdjointable_prodFst_ranSpace X _) hconn (ranPathsEnds X W) mB hmB hyB
      hcart adj C u hu y)
    (fun z hz => ?_) adjr' adjp adjq
  refine bijective_mapπ₀_liftsAlong_ranConstantPaths X W (isAffineMorphism_pathsEnds hW)
    (fun T _ q hq' ha => ?_) (isPullback_systemsPaths X W) (dgPointsMap_ranConstantPaths X W) z hz
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_incidenceTimes X T
  exact bijective_mapπ₀_precomp_of_isAffineMorphism hdict hcons (incidenceTimes X T) q hq' ha

end LanglandsSpectral

end
