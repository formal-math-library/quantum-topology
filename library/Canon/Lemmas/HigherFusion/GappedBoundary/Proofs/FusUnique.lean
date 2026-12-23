import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.FusDuals.Main
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentRetract
import Canon.Lemmas.FusionFieldTheory.Converse.Proofs.DualPartSemisimple
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors
import Canon.Lemmas.HigherCat.SegalVertexLift
import Canon.Lemmas.TensorCat.TC.Proofs.Source

/-!
# `Fus` does not depend on the presentation

`Fus` is defined inside a presented 3-category of finite tensor categories, by the labels of the
presentation.  It is the part on the nonzero fully dualizable objects and on the 1-morphisms between
these that have adjoints, so any other presentation gives the same cells.

## Main results

* `HigherFusion.fusGamma_eq`: two presentations of one 3-category give the same `Fus`.
* `HigherFusion.exists_span_fusGamma`: presentations of any two 3-categories give equivalent ones.
* `HigherFusion.FusEmbedding.nonempty_fullEmbeddingInto`: an embedding of one `Fus` in a fully
  dualizable part gives one of any other.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CobordismLow CobordismLow.DualLink TensorCat FusionFieldTheory FusionFieldTheory.Dualizable
open ComparisonTheorems.TCPresentation (exists_span_trans)

namespace HigherFusion

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

section Same

variable (P P' : TCPresentation ℂ A)

/-- The object of a fusion category in one presentation is that of a fusion category in any
other. -/
theorem exists_isFusionCat_of_presentations {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ Φ', IsFusionCat Φ' ∧ SSet.π₀.mk (P'.obj Φ') = SSet.π₀.mk (P.obj Φ) := by
  have hE := isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete
  obtain ⟨Φ', h⟩ := P'.obj_essSurj (P.obj Φ)
  refine ⟨Φ', ⟨?_, fun h₀ => ?_⟩, (hE _ _).1 h⟩
  · obtain ⟨D, F, d, hD, hd, e⟩ :=
      isFullyDualizable_obj_of_isSeparable P P.monoidal hΦ.isSplitSeparable.separable
    exact (isSeparable_of_isFullyDualizable P' Φ'
      ⟨D, F, d, hD, hd, (hE _ _).2 (((hE _ _).1 e).trans ((hE _ _).1 h).symm)⟩).2.1
  · have hz : ∀ M : FinBimodCat ℂ Φ' Φ', oneClass P' M = oneClass P' (FinBimodCat.zero Φ' Φ') := by
      intro M
      have hM : ∀ m : M.carrier, IsZero m := fun m => by
        have := (M.leftAction_bilinear.2 m).1
        exact (((MonoidalLeftAction.curriedAction Φ'.carrier M.carrier).flip.obj m).map_isZero
          h₀).of_iso (MonoidalLeftAction.actionUnitIso m).symm
      obtain ⟨η⟩ := FinBimodCat.nonempty_iso_of_isZero hM (𝟙 M)
        (FinBimodCat.toZero M ≫ FinBimodCat.ofZero M)
      obtain ⟨ε⟩ := FinBimodCat.nonempty_iso_of_isZero FinBimodCat.zero_isZero
        (FinBimodCat.ofZero M ≫ FinBimodCat.toZero M) (𝟙 _)
      exact (oneClass_eq_iff P').2 ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩
    obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq ((hE _ _).1 h)
    have key : ∀ φ ψ : (hoCat.mk (P.obj Φ) : hoCat (A.obj (1 : ℕ))) ⟶ hoCat.mk (P.obj Φ),
        φ = ψ := fun φ ψ => by
      obtain ⟨M, hM⟩ := exists_oneClass_eq P' (i.hom ≫ φ ≫ i.inv)
      obtain ⟨N, hN⟩ := exists_oneClass_eq P' (i.hom ≫ ψ ≫ i.inv)
      have e := hM.symm.trans (((hz M).trans (hz N).symm).trans hN)
      simpa using e
    exact (isEmpty_equivalence_regular_zero hΦ.2).elim ((oneClass_eq_iff P).1 (key _ _)).some

variable {P} in
/-- The classes of 1-morphisms of `Fus` lie in the fully dualizable part. -/
theorem mem_range_of_mem_fusEdges {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}
    (hι : IsFullyDualizablePart ι) {c : EdgeClasses A} (hc : c ∈ fusEdges P) :
    c ∈ Set.range (SSet.mapπ₀ ((ι.app (1 : ℕ)).app (op edgeIndex))) := by
  obtain ⟨κ, hκ⟩ := exists_comp_eq_of_isFullyDualizablePart hι
    (isFullyDualizableCategory_fusGamma P) (fusGamma.ι P)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨w, rfl⟩ := (mem_range_fusGamma_iff P (1 : ℕ) (op edgeIndex) z).2
    (hasEdgesIn_edge (isClosedEdges_fusEdges P) z fun β => by
      rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
        edgeClass, A.map_id, op_id, (A.obj (1 : ℕ)).map_id]
      exact hc)
  exact ⟨SSet.π₀.mk (((κ.app (1 : ℕ)).app (op edgeIndex)).app (op ⦋0⦌) w),
    (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (congrArg
      (fun t => ((t.app (1 : ℕ)).app (op edgeIndex)).app (op ⦋0⦌) w) hκ))⟩

/-- The class of a semisimple bimodule category between fusion categories in one presentation is one
in any other. -/
theorem fusEdges_subset_of_presentations : fusEdges P ⊆ fusEdges P' := by
  obtain ⟨D, ι, hι⟩ := exists_isFullyDualizablePart A P.monoidal
  have hD := (isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).1 hι.2.1.2
  have hι' := isComponentInclusion_of_isFullyDualizablePart hι
  rintro _ ⟨C, E, M, hC, hE, hM, rfl⟩
  obtain ⟨C', hC', eC⟩ := exists_isFusionCat_of_presentations P P' hC
  obtain ⟨E', hE', eE⟩ := exists_isFusionCat_of_presentations P P' hE
  obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq eC
  obtain ⟨j⟩ := nonempty_hoCat_iso_of_π₀_mk_eq eE.symm
  obtain ⟨M', hM'⟩ := exists_oneClass_eq P' (i.hom ≫ oneClass P M ≫ j.hom)
  have e : labelEdge P' M' = labelEdge P M := by
    rw [labelEdge, hM', edgeClassOf_comp_left, edgeClassOf_comp_right]
    rfl
  have hR : labelEdge P' (vectRegular C') ∈ fusEdges P' :=
    ⟨FinTensorCat.vect ℂ, C', vectRegular C',
      ⟨fgModuleCat_isMultifusion, TensorCat.Witnesses.fgModuleCat_not_isZero_unit⟩, hC',
      hC'.1.toIsSemisimple, rfl⟩
  obtain ⟨U, ⟨c⟩⟩ := FinBimodCat.exists_composite (vectRegular C') M'
  have : IsSemisimple U.carrier := isSemisimple_of_isImageClass P' hι' hD.1 hD.2 U (by
    rw [oneClass_comp P' c]
    exact isImageClass_comp (hD.1.2 _) P'.complete (hι' _) (mem_range_of_mem_fusEdges hι hR)
      (mem_range_of_mem_fusEdges hι (P := P) ⟨C, E, M, hC, hE, hM, e.symm⟩))
  obtain ⟨Ψ, -⟩ := exists_equivalence_composite_vectRegular c
  exact ⟨C', E', M', hC', hE', (isSemisimple_congr Ψ).2 this, e⟩

/-- Two presentations have the same classes of semisimple bimodule categories between fusion
categories. -/
theorem fusEdges_eq : fusEdges P = fusEdges P' :=
  (fusEdges_subset_of_presentations P P').antisymm (fusEdges_subset_of_presentations P' P)

/-- **`Fus` does not depend on the presentation.**  Two presentations of a 3-category of finite
tensor categories give the same sub-3-category of fusion categories. -/
theorem fusGamma_eq : fusGamma P = fusGamma P' := by
  have h := fusEdges_eq P P'
  have h₀ : fusLabelObjects P.obj = fusLabelObjects P'.obj := Set.ext fun x =>
    (mem_fusObjects_iff P x).trans (h ▸ (mem_fusObjects_iff P' x).symm)
  have h₁ : fusArrows P = fusArrows P' := Set.ext fun a =>
    (mem_fusArrows_iff P a).trans (h ▸ (mem_fusArrows_iff P' a).symm)
  rw [fusGamma, fusGamma, h₀, h₁]

end Same

variable (P : TCPresentation ℂ A) (P' : TCPresentation ℂ A')

/-- The class of a labelled 1-morphism under a map that preserves the labels. -/
theorem labelEdge_of_preservesLabels {P : TCPresentation ℂ A} {P' : TCPresentation ℂ A'}
    {φ : A ⟶ A'} (h : P.PreservesLabels P' φ) {C D : FinTensorCat.{0, 0, 1} ℂ}
    (M : FinBimodCat ℂ C D) :
    SSet.mapπ₀ ((φ.app (1 : ℕ)).app (op edgeIndex)) (labelEdge P M) = labelEdge P' M := by
  have key : ∀ {x y : (A.obj (1 : ℕ)).Obj} {x' y' : (A'.obj (1 : ℕ)).Obj}
      (hx : objMap (φ.app (1 : ℕ)) x = x') (hy : objMap (φ.app (1 : ℕ)) y = y')
      (a : ((A.obj (1 : ℕ)).homSpace x y).Obj),
      SSet.mapπ₀ ((φ.app (1 : ℕ)).app (op edgeIndex)) (edgeClassOf P.complete (hoCat.homMk a)) =
        edgeClassOf P'.complete (hoCat.homMk
          (objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) hx hy) a)) := by
    rintro x y _ _ rfl rfl a
    exact (edgeClassOf_map P.complete P'.complete (φ.app (1 : ℕ)) (hoCat.homMk a)).symm.trans
      (congrArg (edgeClassOf P'.complete) (hoCat.map_map_homMk _ a))
  rw [labelEdge, oneClass, key (h.obj C) (h.obj D), h.one]
  rfl

/-- **An equivalence of 3-categories of finite tensor categories restricts to their
3-categories of fusion categories.** -/
theorem exists_hom_fusGamma {φ : A ⟶ A'} (hφ : ∀ m K, IsWeakEquivalence ((φ.app m).app K)) :
    ∃ g : fusGamma P ⟶ fusGamma P', g ≫ fusGamma.ι P' = fusGamma.ι P ≫ φ ∧
      ∀ m K, IsWeakEquivalence ((g.app m).app K) := by
  obtain ⟨P'', h⟩ := (P.isWeakEquivalence_iff P'.monoidal φ).1 hφ
  have hc : ∀ c, SSet.mapπ₀ ((φ.app (1 : ℕ)).app (op edgeIndex)) c ∈ fusEdges P' ↔
      c ∈ fusEdges P := fun c => by
    rw [fusEdges_eq P' P'']
    constructor
    · rintro ⟨C, D, M, hC, hD, hM, e⟩
      exact ⟨C, D, M, hC, hD, hM, (hφ (1 : ℕ) _).bijective_mapπ₀.1
        ((labelEdge_of_preservesLabels h M).trans e)⟩
    · rintro ⟨C, D, M, hC, hD, hM, rfl⟩
      exact ⟨C, D, M, hC, hD, hM, (labelEdge_of_preservesLabels h M).symm⟩
  have hmem : ∀ m K (z : ((A.obj m).obj K) _⦋0⦌), ((φ.app m).app K).app (op ⦋0⦌) z ∈
      Set.range ((((fusGamma.ι P').app m).app K).app (op ⦋0⦌)) ↔
        z ∈ Set.range ((((fusGamma.ι P).app m).app K).app (op ⦋0⦌)) := fun m K z => by
    rw [mem_range_fusGamma_iff, mem_range_fusGamma_iff]
    refine forall_congr' fun g => forall_congr' fun v => ?_
    rw [← hc, edgeClass, edgeClass, SSet.mapπ₀_mk]
    refine iff_of_eq (congrArg (fun w => SSet.π₀.mk w ∈ fusEdges P') ?_)
    refine (congrArg (((A'.map g).app (op edgeIndex)).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) z) ((φ.app m).naturality v.op)).symm).trans ?_
    exact congrArg (fun t => (t.app (op edgeIndex)).app (op ⦋0⦌)
      (((A.obj m).map v.op).app (op ⦋0⦌) z)) (φ.naturality g).symm
  obtain ⟨g, hg⟩ := exists_hom_lift (isComponentInclusion_fusGamma P') (fusGamma.ι P ≫ φ)
    fun m K b => (hmem m K _).2 ⟨b, rfl⟩
  refine ⟨g, hg, fun m K => ?_⟩
  obtain ⟨a, -⟩ := (isFullyDualizableCategory_fusGamma P).1.1.exists_vertex_segal 0 K
    fun β => β.elim0
  exact (isComponentInclusion_fusGamma P m K).isWeakEquivalence_restrict
    (isComponentInclusion_fusGamma P' m K)
    (congrArg (fun t : fusGamma P ⟶ A' => (t.app m).app K) hg) (fun z => (hmem m K z).1)
    ((((fusGamma P).map (SegalGamma.unitHom m)).app K).app (op ⦋0⦌) a) (hφ m K)

/-- **The 3-category of fusion categories is unique.**  The 3-categories `Fus` of any two
presentations are equivalent, as the ends of a span of equivalences from a third one. -/
theorem exists_span_fusGamma :
    ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (a : E ⟶ fusGamma P) (b : E ⟶ fusGamma P'),
      IsFullyDualizableCategory E ∧ (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((b.app m).app K) := by
  obtain ⟨P'', E, Q, a, b, ha, hb⟩ := P.exists_isJoined P'.isTC
  obtain ⟨a', -, ha'⟩ := exists_hom_fusGamma Q P ha.isWeakEquivalence
  obtain ⟨b', -, hb'⟩ := exists_hom_fusGamma Q P' hb.isWeakEquivalence
  exact ⟨fusGamma Q, a', b', isFullyDualizableCategory_fusGamma Q, ha', hb'⟩

/-- **An embedding of `Fus` serves every presentation.**  If the fully dualizable part of a
symmetric monoidal 3-category has the 3-category `Fus` of one presentation as a full
sub-3-category, it has that of every other one. -/
theorem FusEmbedding.nonempty_fullEmbeddingInto {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) : Nonempty (FullEmbeddingInto E.partι (fusGamma P)) := by
  have hD : IsSymmetricMonoidalComplete E.part := E.isPart.2.1.2.1
  obtain ⟨B, a, b, hB, ha, hb⟩ := exists_span_fusGamma E.pres P
  have kB := fun m => (hB.1.2 m).1.kanComplex_level
  have kF := fun m => ((isFullyDualizableCategory_fusGamma E.pres).1.2 m).1.kanComplex_level
  have kE := fun m => (E.model_complete.2 m).1.kanComplex_level
  obtain ⟨M, s, t, kM, hs, ht⟩ := exists_span_trans (X := Functor.uncurry.obj E.model)
    (Y := Functor.uncurry.obj (fusGamma E.pres)) (Z := Functor.uncurry.obj (fusGamma P))
    (fun j => kF j.1 j.2) (fun j => kE j.1 j.2) (fun j => kB j.1 j.2) (𝟙 _)
    (Functor.uncurry.map E.toFus) (Functor.uncurry.map a) (Functor.uncurry.map b)
    (fun _ => isWeakEquivalence_id _) (fun j => E.toFus_weakEquivalence j.1 j.2)
    (fun j => ha j.1 j.2) fun j => hb j.1 j.2
  let s' : Functor.curry.obj M ⟶ E.model :=
    Functor.curry.map s ≫ (Functor.currying.unitIso.app E.model).inv
  have hs' : ∀ m K, IsWeakEquivalence ((s'.app m).app K) := fun m K =>
    (hs (m, K)).comp (isWeakEquivalence_of_isIso _)
  have hM := BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise s'
    (fun m K => kM (m, K)) hs' E.model_complete
  exact ⟨{
    model := Functor.curry.obj M
    model_complete := hM
    toBase := Functor.curry.map t ≫ (Functor.currying.unitIso.app (fusGamma P)).inv
    toBase_weakEquivalence := fun m K => (ht (m, K)).comp (isWeakEquivalence_of_isIso _)
    incl := s' ≫ E.incl
    fullyFaithful := fun x y => (isDwyerKanEquivalence_homSpaceMapOfEq_iff_of
      isDwyerKanEquivalence_iff_of_levelwise (f := (s' ≫ E.incl).app (1 : ℕ))
      (f' := E.incl.app (1 : ℕ)) (a := s'.app (1 : ℕ)) (b := 𝟙 _) (Category.comp_id _) (hM.2 _).1
      (hD.2 _).1 (E.model_complete.2 _).1 (hD.2 _).1 (hs' _) (fun _ => isWeakEquivalence_id _)
      rfl rfl rfl rfl rfl rfl rfl rfl).2 (E.fullyFaithful _ _) }⟩

end HigherFusion
