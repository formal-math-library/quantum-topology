import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineAdjoints
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.Proofs.FreeResolution
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ComponentEquivalence
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ComponentNegative
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ComponentPoints
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DerivedPointModel.Splitting
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SkyscraperExists

/-!
# One component over the sheaves on the universal extension

Let `U` have presentable sheaves, as the universal extension of the Jacobian, and let `O` be a
derived point.  The sheaves on `U × O` lie over those on `U` by pushforward, which is conservative,
has both adjoints and a split monad.  So a left adjoint out of them, compatible with a comonadic
functor to the sheaves on `U` with comonad split by the shift by minus one, is an equivalence as
soon as the skyscrapers are simple, without negative self-extensions, and the image of the unit
does not split over their shifts.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5; Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsStatement.RankOne.isEquivalence_of_derivedPoint`
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks InfinityCat InfinityCat.Operators InfinityFoundations
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace LanglandsStatement.RankOne

attribute [local instance] DivisionRing.toRatAlgebra InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **One component is an equivalence**, for the derived point `O`: what is asked beyond the
geometry of `U` are the comonadic functor with split comonad, the square, and the behaviour of the
skyscrapers. -/
theorem isEquivalence_of_derivedPoint (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {U O X : Prestack k} {π : U ⟶ X} (hU : IsSymmetricMonoidal (qcohProj U))
    (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    {L : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hL : IsAmpleOnClassicalPoints X L)
    {Gπ : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh X : SSet.{u + 1})}
    (adjπ : (hoFunctor.map (underlyingPullback π)).toFunctor ⊣ Gπ)
    (hGπ : ∀ Z, IsZero (Gπ.obj Z) → IsZero Z)
    {κ : Type w} {y : κ → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ i, IsAffineOpenPoint U (y i).1.1)
    (hyU : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) U.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (hft : ∀ i, Algebra.FiniteType k (schemeRing (y i)))
    (haff : IsAffineMorphism O.proj) (hO : UnitPushforwardSplits hm O)
    {hC₀ : Quasicategory (QCoh U : SSet.{u + 1})}
    {hD₀ : Quasicategory (QCoh (pointProduct U O) : SSet.{u + 1})}
    (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
    (hDs : HasSmallFillers.{u} (QCoh (pointProduct U O) : SSet.{u + 1}))
    {G : (⟨_, hD₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hC₀⟩}
    (adj₀ : Bicategory.Adjunction (a := (⟨_, hC₀⟩ : SSet.QCat.{u + 1}))
      (b := (⟨_, hD₀⟩ : SSet.QCat.{u + 1})) (ObjectProperty.homMk
        (underlyingPullback (strictPullback.fst (toPoint U) (toPoint O) O.2))) G)
    {E : SSet.QCat.{u + 1}} (hE : IsStableCategory E.obj) (hEc : SSet.IsCocomplete.{u} E.obj)
    {f' : E ⟶ ⟨_, hC₀⟩} {g' : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ E}
    (adj₂ : Bicategory.Adjunction f' g') (hf'c : SSet.PreservesSmallColimits.{u} f'.hom)
    (hcons : IsConservative f'.hom)
    (htot : ∀ V : CosimplicialObjectIn E.obj, IsFSplit f'.hom V →
      HasPreservedTotalization f'.hom V)
    {l : (⟨_, hD₀⟩ : SSet.QCat.{u + 1}) ⟶ E} {r : E ⟶ ⟨_, hD₀⟩} (adj : Bicategory.Adjunction l r)
    (β : l ≫ f' ⟶ G ≫ 𝟙 _) (hβ : IsIso β)
    (hright :
      letI : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
        hoPreadditive (isStableCategory_qcoh U)
      ∃ (M' : ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory ⥤
          ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory)
        (ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f'))
        (w' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0),
        M'.Full ∧ M'.Faithful ∧ M'.PreservesZeroMorphisms ∧
        (∀ x, Nonempty (ShortComplex.mk _ _ (w' x)).Splitting) ∧
        ∀ x z, IsShift (QCoh U : SSet.{u + 1}) (-1) x z → Nonempty (M'.obj (mk x) ≅ mk z))
    (hsimple : letI := hoPreadditive (isStableCategory_qcoh U)
      ∀ σ s, IsSkyscraper σ s → ∀ θ : hoObj s ⟶ hoObj (X := (QCoh U : SSet.{u + 1})) s,
        θ ≠ 0 → IsIso θ)
    (hnegative : ∀ σ s, IsSkyscraper σ s → ∀ n : ℤ, n < 0 →
      ∀ z : (QCoh U : SSet.{u + 1}) _⦋0⦌, IsShift (QCoh U : SSet.{u + 1}) n s z →
        Subsingleton (hoObj s ⟶ hoObj z))
    (hns : ∀ (R : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hD₀⟩) (adj₁ : Bicategory.Adjunction G R),
      ∀ σ s, IsSkyscraper σ s → ∀ (m : ℤ) (z : (QCoh U : SSet.{u + 1}) _⦋0⦌),
        IsShift (QCoh U : SSet.{u + 1}) m s z →
          ∃ d, Nonempty (hoObj (G.hom.app _ d) ≅ hoObj z) ∧
            ¬IsSplitMono ((InfinityCat.HoCat.functor l).map
              ((TwoCells.toHo.map adj₁.unit).app (mk d)))) :
    InfinityCat.IsEquivalence l.hom := by
  let C : SSet.QCat.{u + 1} := ⟨_, hC₀⟩
  let j := strictPullback.fst (toPoint U) (toPoint O) O.2
  have hst := isStableCategory_qcoh U
  -- pushforward along the derived point
  have hsq := (strictPullback.isPullback_points (toPoint U) (toPoint O) O.2).flip
  have hjl : leftFibrations (Hom.points j) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq O.2
  have hja : IsAffineMorphism (Hom.points j) :=
    IsAffineMorphism.of_isPullback (f := Hom.points (toPoint O)) haff hsq U.2
  have hj := leftFibrations_dgPointsMap j hjl
  have hjd := isAffineMorphism_dgPointsMap j hjl (isEquivalence_toAnimated k) hja
  obtain ⟨adjG⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj₀⟩
  have hG : IsConservative G.hom := isConservative_affinePushforward j hj hjd adjG
  obtain ⟨hDp, -⟩ := exists_adjoints_affinePushforward j hj hjd hUp hDs
  obtain ⟨G₂, adjG₂, -, -, hcol₂, -⟩ := exists_affinePushforward j hj hjd hC₀ hD₀
  have hGc : SSet.PreservesSmallColimits.{u} G.hom :=
    preservesSmallColimits_of_areNaturallyEquivalent
      (fun _ hK => hUp.hasColimitsOfShape hK) hcol₂
      (adjG₂.areNaturallyEquivalent_right adjG (areNaturallyEquivalent_refl _))
  obtain ⟨R, ⟨adjR⟩⟩ := exists_adjunction_of_overObjects G fun d =>
    exists_isStronglyFinal_overObjects hDp (hasSmallFillers_of_locallySmall hUp.2.1) G.hom
      ((preservesSmallColimits_iff _).1 hGc) d
  obtain ⟨adj₁⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjR⟩
  -- the homotopy categories
  let _ : Preadditive ((truncation 2).obj (QCoh U : SSet.{u + 1})).HomotopyCategory :=
    hoPreadditive hst
  let _ : Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1})) := hoPreadditive hst
  let _ : HasShift (hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ := suspensionHasShift hst
  let _ : HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ := suspensionHasShift hst
  let _ : Preadditive ((truncation 2).obj C.obj).HomotopyCategory := hoPreadditive hst
  let φ := suspensionShiftIso hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : HasZeroObject ((truncation 2).obj C.obj).HomotopyCategory := this
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let _ : Pretriangulated (hoFunctor.obj (QCoh U : SSet.{u + 1})) :=
    cofiberPretriangulated hst φ
  let _ : Pretriangulated ((truncation 2).obj C.obj).HomotopyCategory :=
    cofiberPretriangulated hst φ
  have := hE.quasicategory
  let _ : Preadditive (hoFunctor.obj E.obj) := hoPreadditive hE
  let _ : HasShift (hoFunctor.obj E.obj) ℤ := suspensionHasShift hE
  let φE := suspensionShiftIso hE
  have := hasZeroObject_hoFunctor hE.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj E.obj) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hE n
  let _ : Pretriangulated (hoFunctor.obj E.obj) := cofiberPretriangulated hE φE
  let _ : Preadditive ((truncation 2).obj E.obj).HomotopyCategory := hoPreadditive hE
  let _ : HasShift ((truncation 2).obj E.obj).HomotopyCategory ℤ := suspensionHasShift hE
  have : HasZeroObject ((truncation 2).obj E.obj).HomotopyCategory :=
    hasZeroObject_hoFunctor hE.exists_zero
  have : ∀ n : ℤ, (shiftFunctor ((truncation 2).obj E.obj).HomotopyCategory n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hE n
  let _ : Pretriangulated ((truncation 2).obj E.obj).HomotopyCategory :=
    cofiberPretriangulated hE φE
  obtain ⟨_, hF⟩ : ∃ h : (InfinityCat.HoCat.functor f').CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (InfinityCat.HoCat.functor f') h _ _ _ _ _ _ _ _ :=
    exists_isTriangulated_of_preservesSmallColimits (C := E.obj) (D := (QCoh U : SSet.{u + 1}))
      (F := f'.hom) hf'c hst.exists_zero φE φ hE.exists_zero
      (hasColimitsOfShape_of_isCocomplete hEc fun _ => inferInstance) (fun _ => Iff.rfl)
      fun _ => Iff.rfl
  have : (InfinityCat.HoCat.functor f').IsTriangulated := hF
  have hshift : ∀ (n : ℤ) (x z : (QCoh U : SSet.{u + 1}) _⦋0⦌),
      IsShift (QCoh U : SSet.{u + 1}) n x z → Nonempty ((mk (V := (truncation 2).obj C.obj) x)⟦n⟧ ≅
        mk (V := (truncation 2).obj C.obj) z) :=
    fun n x z h => (isShift_iff φ hst n x z).1 h
  -- the monad of the derived point
  obtain ⟨N, _, _, q, hq, hN, hN₁⟩ := exists_splitting_unit_derivedPoint hm haff hO adj₀
  have : (InfinityCat.HoCat.functor (𝟙 C)).Additive := ⟨fun {a b} {m n} => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    exact (TwoCells.functor_id_map (C := C) (m + n)).trans (congrArg₂ (· + ·)
      (TwoCells.functor_id_map (C := C) m).symm (TwoCells.functor_id_map (C := C) n).symm)⟩
  have hN' : ∀ x, Nonempty (N.functor.obj x ≅ x⟦(1 : ℤ)⟧) := fun x => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨z, hz, ⟨e⟩⟩ := hN₁ x
    exact ⟨e ≪≫ (hshift 1 x z hz).some.symm⟩
  obtain ⟨M', ι', w', _, _, _, hs', hM'⟩ := hright
  have hM₁ : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧) := fun x => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
      ((mk (V := (truncation 2).obj C.obj) x)⟦(-1 : ℤ)⟧)
    obtain ⟨e⟩ := hM' x z ((isShift_iff φ hst (-1) x z).2 ⟨eqToIso hz.symm⟩)
    exact ⟨e ≪≫ eqToIso hz⟩
  -- the points
  let T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ ((truncation 2).obj C.obj).HomotopyCategory :=
    𝟭 _
  have : T.IsEquivalence :=
    inferInstanceAs ((𝟭 (hoFunctor.obj (QCoh U : SSet.{u + 1})) :
      hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ _).IsEquivalence)
  obtain ⟨P, hP, hPs⟩ := exists_comonad_points adj₀ adj₁ adj₂ β hcons N hN' hM₁ q hq hN w' hs' T
    hsimple
    (fun σ s hs => eq_zero_of_skyscraper_shifts adj₂ hcons htot hE
      (fun n v h => by
        have := hE.quasicategory
        exact nonempty_shift_iso_of_isSuspension φ (isSuspension_map
          ((preservesSmallColimits_iff _).1 hf'c _ (small_horn_two 0))
          (fun v hv => isZeroVertex_app_of_preservesSmallColimits hf'c hst.exists_zero hv) h))
      hM₁ w' hs' T hshift hnegative hs)
    (fun σ s hs m => by
      obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
        ((mk (V := (truncation 2).obj C.obj) s)⟦m⟧)
      obtain ⟨d, ⟨e⟩, hd⟩ := hns R adj₁ σ s hs m z
        ((isShift_iff φ hst m s z).2 ⟨eqToIso hz.symm⟩)
      exact ⟨d, ⟨e ≪≫ eqToIso hz⟩, hd⟩)
  obtain ⟨adj₂'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj₂⟩
  exact isEquivalence_of_component hU hdiag hcov hL adjπ hGπ hy hyU hft
    (fun σ => exists_isSkyscraper_of_presentable hUp σ) adj adj₀ adj₁ adj₂ β hG hcons
    (fun z => by
      obtain ⟨K, c, hc, hcF, hx⟩ := adj₂'.exists_limit_of_cofree hcons htot z
      exact ⟨K, c, hc, hcF, fun i => (hx i).imp fun _ h => h.1⟩)
    N hN' hM₁ q hq hN w' hs' T hshift P hP hPs

end LanglandsStatement.RankOne

end
