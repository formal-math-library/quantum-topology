import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.ComapEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.LanglandsSpectral.SL.AlongTriples
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TowerAffine

/-!
# Affineness of restriction under changes of the base

Let `u : S' ⟶ S` be a map of quasicategories.  Restriction of mapping objects into a left
fibration commutes with restriction along `u`, and the latter is an equivalence when `u` is an
equivalence or a left fibration.  So affineness of restriction is transported along equivalences
of bases and may be tested locally for left fibrations.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.9; Gaitsgory–Rozenblyum, *A study in
derived algebraic geometry I*, Ch. 2, §1.1.6.

## Main results

* `LanglandsSpectral.isEquivalenceOver_comap_of_leftFibrations`: along a left fibration.
* `LanglandsSpectral.isAffineMorphism_precomp_of_isEquivalence`: transport to an equivalent base.
* `LanglandsSpectral.isAffineMorphism_precomp_of_leftFibrations`: the local test.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration DerivedGeometry
open InfinityCat.LeftLocalization (sliceMap sliceEnd leftFibrations_sliceEnd sliceMap_sliceEnd
  rlp_sliceMap)

noncomputable section

namespace LanglandsSpectral

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N N' W : Over S} {N₁ N₁' : Over S'}
  (g : (Over.map s).obj N₁ ⟶ N) (g' : (Over.map s).obj N₁' ⟶ N') (j : N ⟶ N') (j₁ : N₁ ⟶ N₁')

/-- The square of the triples of a square of ends. -/
theorem endMap_alongTriples (hj : g.left ≫ j.left = j₁.left ≫ g'.left) {K : SSet.{u}} (σ : K ⟶ S')
    (τ : K ⟶ S) (h : σ ≫ s = τ) :
    endMap σ j₁.left (Over.w j₁) ≫ alongTriples s g' σ τ h =
      alongTriples s g σ τ h ≫ endMap τ j.left (Over.w j) := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, alongTriples_point, endMap_point, endMap_point,
      alongTriples_point]
  · rw [Category.assoc, Category.assoc, alongTriples_arrow, endMap_arrow, alongTriples_arrow,
      ← Category.assoc, endMap_arrow]
  · rw [Category.assoc, Category.assoc, alongTriples_end, endMap_end, ← Category.assoc, endMap_end,
      ← Category.assoc, alongTriples_end, Category.assoc, Category.assoc, hj]

/-- Restriction of mapping objects commutes with restriction to a new base. -/
theorem precomp_comap (hj : g.left ≫ j.left = j₁.left ≫ g'.left) :
    (Over.pullback s).map (precomp j W) ≫ comap s g W =
      comap s g' W ≫ precomp j₁ ((Over.pullback s).obj W) := by
  refine hom_ext_adjunctMap ?_
  rw [adjunctMap_comap, ← Category.id_comp (comap s g' W ≫ _), ← Category.assoc,
    adjunctMap_precomp, adjunctMap_comap]
  refine pullback.hom_ext ?_ ?_
  · let f' : (Over.map s).obj _ ⟶ mappingFibration N' W :=
      overOld s (𝟙 ((Over.pullback s).obj (mappingFibration N' W)))
    have hf : overOld s ((Over.pullback s).map (precomp j W)) = f' ≫ precomp j W := by
      refine Over.OverMorphism.ext ?_
      change ((Over.pullback s).map (precomp j W)).left ≫ pullback.fst _ _ =
        (𝟙 _ ≫ pullback.fst _ _) ≫ (precomp j W).left
      rw [Category.id_comp]
      exact pullback.lift_fst _ _ _
    simp only [Category.assoc, comapAdjunct, Over.homMk_left, pullback.lift_fst, oldAdjunct, hf,
      adjunctMap_precomp]
    simp only [← Category.assoc]
    exact congrArg (· ≫ adjunctMap f') (endMap_alongTriples s g g' j j₁ hj _ _ rfl).symm
  · simp only [Category.assoc, comapAdjunct, Over.homMk_left, pullback.lift_snd]
    exact (endMap_hom _ j₁.left (Over.w j₁)).symm

variable {s g}

/-- **Triples along a left fibration.** -/
theorem isEquivalence_alongTriples_of_leftFibrations [Quasicategory S] [Quasicategory S']
    (hs : leftFibrations s) (hN : leftFibrations N.hom) (hg : IsPullback g.left N₁.hom N.hom s)
    (b : S' _⦋0⦌) {τ : (Δ[0] : SSet.{u}) ⟶ S} (h : SSet.const b ≫ s = τ) :
    InfinityCat.IsEquivalence (alongTriples s g (SSet.const b) τ h) := by
  obtain rfl : τ = SSet.const (s.app _ b) := h.symm.trans (SSet.const_comp b s)
  have hJ : leftFibrations (pullback.fst (sliceEnd (s.app _ b)) N.hom) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _).flip hN
  let j : pullback (sliceEnd b) N₁.hom ⟶ pullback (sliceEnd (s.app _ b)) N.hom :=
    alongTriples s g (SSet.const b) (SSet.const (s.app _ b)) h
  have hj₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g.left := pullback.lift_snd _ _ _
  have sq : IsPullback j (pullback.fst (sliceEnd b) N₁.hom)
      (pullback.fst (sliceEnd (s.app _ b)) N.hom) (sliceMap s b) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
    rw [sliceMap_sliceEnd, hj₂]
    exact (IsPullback.of_hasPullback (sliceEnd b) N₁.hom).flip.paste_horiz hg
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp j :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) sq.flip
      (rlp_sliceMap hs b)
  have : Quasicategory (pullback (sliceEnd (s.app _ b)) N.hom : SSet.{u}) :=
    have := quasicategory_of_leftFibrations (leftFibrations_sliceEnd (s.app _ b))
    quasicategory_of_leftFibrations hJ
  have : Quasicategory (pullback (sliceEnd b) N₁.hom : SSet.{u}) :=
    quasicategory_of_leftFibrations (.of_rlp_monomorphisms hrlp)
  exact isEquivalence_of_trivialFibration j fun n =>
    hrlp _ (MorphismProperty.monomorphisms.infer_property _)

/-- **Mapping objects along a left fibration** of bases pull back, up to equivalence. -/
theorem isEquivalenceOver_comap_of_leftFibrations [Quasicategory S] [Quasicategory S']
    (hs : leftFibrations s) (hN : leftFibrations N.hom) (hW : leftFibrations W.hom)
    (hg : IsPullback g.left N₁.hom N.hom s) :
    IsEquivalenceOver ((Over.pullback s).obj (mappingFibration N W)).hom
      (mappingFibration N₁ ((Over.pullback s).obj W)).hom (comap s g W).left := by
  refine SSet.leftFibrations.isEquivalenceOver_of_fibrewise
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left s _)
      (leftFibrations_hom hW))
    (leftFibrations_hom (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (isPullback_left s W) hW)) _ (Over.w (comap s g W)) fun b ↦ ?_
  let D : Over S' := Over.mk (SSet.const b : Δ[0] ⟶ S')
  have hpre : HigherCat.IsWeakEquivalence (mapOver.precomp
      (alongTriples s g D.hom (D.hom ≫ s) rfl) (alongTriples_hom s g D.hom) W.hom) :=
    mapOver.isWeakEquivalence_precomp_of_isEquivalence hW
      (isEquivalence_alongTriples_of_leftFibrations hs hN hg b rfl) _
  have hmaps : HigherCat.IsWeakEquivalence
      (mapOver.postcomp D.hom (comap s g W).left (Over.w (comap s g W))) := by
    refine (HigherCat.isWeakEquivalence_of_isIso
      (curriedMap D N₁ ((Over.pullback s).obj W) ≫
        (mapOverIsoOfIsPullback (isPullback_left s W)
          (arrowTriples.hom D.hom N₁.hom)).hom)).of_comp_right ?_
    rw [postcomp_comap_curriedMap]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp hpre)
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mapOver.pointIso ((Over.pullback s).obj (mappingFibration N W)).hom b).hom).of_comp_left ?_
  rw [← mapOver.pointIso_hom_naturality]
  exact hmaps.comp (HigherCat.isWeakEquivalence_of_isIso _)

variable {g'} [Quasicategory S] [Quasicategory S']

/-- If restriction to a new base is an equivalence, restriction there is affine exactly when the
pulled back restriction is. -/
theorem isAffineMorphism_pullback_precomp_iff (hj : g.left ≫ j.left = j₁.left ≫ g'.left)
    (hW : leftFibrations W.hom)
    (hg : IsEquivalenceOver ((Over.pullback s).obj (mappingFibration N W)).hom
      (mappingFibration N₁ ((Over.pullback s).obj W)).hom (comap s g W).left)
    (hg' : IsEquivalenceOver ((Over.pullback s).obj (mappingFibration N' W)).hom
      (mappingFibration N₁' ((Over.pullback s).obj W)).hom (comap s g' W).left) :
    IsAffineMorphism ((Over.pullback s).map (precomp j W)).left ↔
      IsAffineMorphism (precomp j₁ ((Over.pullback s).obj W)).left := by
  have hP : ∀ M : Over S, Quasicategory ((Over.pullback s).obj (mappingFibration M W)).left :=
    fun M => quasicategory_of_leftFibrations (MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) (isPullback_left s _) (leftFibrations_hom hW))
  have hM : ∀ M : Over S', Quasicategory (mappingFibration M ((Over.pullback s).obj W)).left :=
    fun M => quasicategory_of_leftFibrations (leftFibrations_hom
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_left s W) hW))
  have e : ((Over.pullback s).map (precomp j W)).left ≫ (comap s g W).left =
      (comap s g' W).left ≫ (precomp j₁ ((Over.pullback s).obj W)).left :=
    congrArg CommaMorphism.left (precomp_comap (W := W) s g g' j j₁ hj)
  constructor
  · intro h
    refine isAffineMorphism_of_isEquivalence_comp hg'.isEquivalence ?_
    rw [← e]
    exact h.comp (isAffineMorphism_of_isEquivalence hg.isEquivalence)
  · intro h
    refine IsAffineMorphism.of_comp_isEquivalence ?_ hg.isEquivalence
    rw [e]
    exact (isAffineMorphism_of_isEquivalence hg'.isEquivalence).comp h

/-- **Restriction is affine if it is on an equivalent base.** -/
theorem isAffineMorphism_precomp_of_isEquivalence (hs : InfinityCat.IsEquivalence s)
    (hj : g.left ≫ j.left = j₁.left ≫ g'.left) (hN : leftFibrations N.hom)
    (hN' : leftFibrations N'.hom) (hW : leftFibrations W.hom)
    (hg : IsPullback g.left N₁.hom N.hom s) (hg' : IsPullback g'.left N₁'.hom N'.hom s)
    (h : IsAffineMorphism (precomp j₁ ((Over.pullback s).obj W)).left) :
    IsAffineMorphism (precomp j W).left := by
  have hP : ∀ M : Over S, InfinityCat.IsEquivalence (pullback.fst (mappingFibration M W).hom s) :=
    fun M => by
      obtain ⟨-, -, G, -, hG⟩ := id hs
      exact ((SSet.leftFibrations.isCoCartesianFibration
        (leftFibrations_hom (N := M) hW)).exists_isEquivalence_lift_of_isPullback
          (isPullback_left s _) hs hG.symm).1
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := N) hW)
  have : Quasicategory ((Over.pullback s).obj (mappingFibration N W)).left :=
    quasicategory_of_leftFibrations (MorphismProperty.of_isPullback
      (P := leftHornInclusions.rlp) (isPullback_left s _) (leftFibrations_hom hW))
  have h' := (isAffineMorphism_pullback_precomp_iff j j₁ hj hW
    (isEquivalenceOver_comap hs hN hW hg) (isEquivalenceOver_comap hs hN' hW hg')).2 h
  refine isAffineMorphism_of_isEquivalence_comp (hP N') ?_
  have e : pullback.fst (mappingFibration N' W).hom s ≫ (precomp j W).left =
      ((Over.pullback s).map (precomp j W)).left ≫ pullback.fst (mappingFibration N W).hom s :=
    (pullback.lift_fst _ _ _).symm
  rw [e]
  exact h'.comp (isAffineMorphism_of_isEquivalence (hP N))

omit g g' j₁ N₁ N₁' S' s [Quasicategory S'] in
/-- **The local test.** Restriction is affine if around every vertex of the base it is after base
change along a left fibration. -/
theorem isAffineMorphism_precomp_of_leftFibrations (hN : leftFibrations N.hom)
    (hN' : leftFibrations N'.hom) (hW : leftFibrations W.hom)
    (h : ∀ y : S _⦋0⦌, ∃ (S' : SSet.{u}) (_ : Quasicategory S') (s : S' ⟶ S)
      (N₁ N₁' : Over S') (g : (Over.map s).obj N₁ ⟶ N) (g' : (Over.map s).obj N₁' ⟶ N')
      (j₁ : N₁ ⟶ N₁') (y' : S' _⦋0⦌), leftFibrations s ∧ s.app _ y' = y ∧
        IsPullback g.left N₁.hom N.hom s ∧ IsPullback g'.left N₁'.hom N'.hom s ∧
        g.left ≫ j.left = j₁.left ≫ g'.left ∧
        IsAffineMorphism (precomp j₁ ((Over.pullback s).obj W)).left) :
    IsAffineMorphism (precomp j W).left := by
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := N) hW)
  refine isAffineMorphism_of_forall_lift fun b => ?_
  obtain ⟨S', _, s, N₁, N₁', g, g', j₁, y', hs, hy, hg, hg', hj, haff⟩ :=
    h ((mappingFibration N W).hom.app _ b)
  have h' := (isAffineMorphism_pullback_precomp_iff j j₁ hj hW
    (isEquivalenceOver_comap_of_leftFibrations hs hN hW hg)
    (isEquivalenceOver_comap_of_leftFibrations hs hN' hW hg')).2 haff
  let l := pullback.fst (mappingFibration N W).hom s
  have hl : leftFibrations l := MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hs
  have hQ : Quasicategory ((Over.pullback s).obj (mappingFibration N W)).left :=
    quasicategory_of_leftFibrations hl
  obtain ⟨b', hb', -⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback (mappingFibration N W).hom s).map ((evaluation _ _).obj (op ⦋0⦌)))
    b y' hy.symm
  refine ⟨_, ((Over.pullback s).obj (mappingFibration N W)).left, hQ,
    pullback.fst (mappingFibration N' W).hom s, ((Over.pullback s).map (precomp j W)).left, l,
    ?_, hl, b', hb', isAffineMorphism_iff_forall_underObjects.1 h' _⟩
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ s)
  rw [Over.w (precomp j W)]
  have e : ((Over.pullback s).map (precomp j W)).left ≫
      pullback.snd (mappingFibration N W).hom s = pullback.snd (mappingFibration N' W).hom s :=
    pullback.lift_snd _ _ _
  rw [e]
  exact IsPullback.of_hasPullback _ s

end LanglandsSpectral

end
