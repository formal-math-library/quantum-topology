import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.RestrictedTransform
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.PostcompositionAdjunction
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.KeptArrows

/-!
# Universal arrows to restriction of linearity

Let `a : A ⟶ B` be a monoidal functor.  Functors that are linear over `B` are linear over `A`.  If
this restriction has universal arrows, composition with a functor that is linear over `B` and has a
linear right adjoint carries universal arrows to universal arrows.

## Main results

* `FurtherTheorems.PerfectTransforms.isPullback_leftModule`: the restricted action as a pullback.
* `FurtherTheorems.PerfectTransforms.keepsUniversalArrows_postcomposition`: composition with a linear
  functor with a linear right adjoint keeps universal arrows to restriction of linearity.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat InfinityCat.leftModuleOfFunctor

namespace FurtherTheorems.PerfectTransforms

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {a : A ⟶ B} {g : B ⟶ C} {g' : A ⟶ C}
  {R : leftModuleOfFunctor qC g' ⟶ leftModuleOfFunctor qC g}

/-- The restriction of an action is the pullback of the action. -/
theorem isPullback_leftModule (hg : a ≫ g = g')
    (hR₁ : R ≫ toAlgebra qC g = toAlgebra qC g' ≫ a) (hR₂ : R ≫ arrow qC g = arrow qC g') :
    IsPullback R (toAlgebra qC g') (toAlgebra qC g) a := by
  subst hg
  have h : R ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (cancel_mono (selfTensored qC).ι).1 ((Category.assoc _ _ _).trans hR₂)
  refine IsPullback.of_right (h₁₂ := pullback.snd g (selfTensored.toOperad qC)) ?_ hR₁
    (IsPullback.of_hasPullback g (selfTensored.toOperad qC)).flip
  rw [h]
  exact (IsPullback.of_hasPullback (a ≫ g) (selfTensored.toOperad qC)).flip

/-- Maps into colimit-preserving linear functors over `A` agree if they do after restriction of the
action. -/
theorem cocontinuousLinearFunctors_hom_ext (hg : a ≫ g = g')
    (hR₁ : R ≫ toAlgebra qC g = toAlgebra qC g' ≫ a) (hR₂ : R ≫ arrow qC g = arrow qC g')
    {M T : SSet.{u}} {r : M ⟶ A}
    {x y : T ⟶ (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g') : SSet.{u})}
    (h : x ≫ (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g')).ι ≫ (ihom M).map R =
      y ≫ (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g')).ι ≫ (ihom M).map R) : x = y := by
  have hle : cocontinuousLinearFunctors.{w} p r (toAlgebra qC g') ≤ sections (toAlgebra qC g') r :=
    inf_le_left.trans inf_le_left
  have hev := fun x : T ⟶ (cocontinuousLinearFunctors.{w} p r (toAlgebra qC g') : SSet.{u}) =>
    uncurry_sections_comp (x ≫ Subcomplex.homOfLE hle)
  simp only [Category.assoc, Subcomplex.homOfLE_ι] at hev
  refine (cancel_mono _).1 (MonoidalClosed.uncurry_injective
    ((isPullback_leftModule hg hR₁ hR₂).hom_ext ?_ ((hev x).trans (hev y).symm)))
  rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
    Category.assoc, Category.assoc, h]

variable {h : B ⟶ E} {h' : A ⟶ E} {R' : leftModuleOfFunctor qE h' ⟶ leftModuleOfFunctor qE h}
  {MA MB : SSet.{u}} {rA : MA ⟶ A} {rB : MB ⟶ B} {S : MA ⟶ MB}

/-- Restriction of linearity commutes with composition. -/
theorem restriction_cocontinuousPostcomposition (hah : a ≫ h = h')
    (hR'₁ : R' ≫ toAlgebra qE h = toAlgebra qE h' ≫ a) (hR'₂ : R' ≫ arrow qE h = arrow qE h')
    {F : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE h}
    (hF : IsLinearFunctor qB (toAlgebra qC g) (toAlgebra qE h) F)
    (hFc : SSet.PreservesSmallColimits.{w} hF.underlying)
    {F' : leftModuleOfFunctor qC g' ⟶ leftModuleOfFunctor qE h'}
    (hF' : IsLinearFunctor p (toAlgebra qC g') (toAlgebra qE h') F')
    (hF'c : SSet.PreservesSmallColimits.{w} hF'.underlying) (hFR : F' ≫ R' = R ≫ F)
    {J : (cocontinuousLinearFunctors.{w} qB rB (toAlgebra qC g) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p rA (toAlgebra qC g')}
    (hJ : J ≫ Subcomplex.ι _ ≫ (ihom MA).map R = Subcomplex.ι _ ≫ (MonoidalClosed.pre S).app _)
    {J' : (cocontinuousLinearFunctors.{w} qB rB (toAlgebra qE h) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p rA (toAlgebra qE h')}
    (hJ' : J' ≫ Subcomplex.ι _ ≫ (ihom MA).map R' =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre S).app _) :
    J ≫ cocontinuousPostcomposition (r := rA) hF' hF'c =
      cocontinuousPostcomposition (r := rB) hF hFc ≫ J' := by
  refine cocontinuousLinearFunctors_hom_ext hah hR'₁ hR'₂ ?_
  have e := congrArg (ihom MA).map hFR
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at e
  refine ((Category.assoc _ _ _).trans (congrArg (J ≫ Subcomplex.ι _ ≫ ·) e)).trans ?_
  refine Eq.trans ?_ ((congrArg (cocontinuousPostcomposition (r := rB) hF hFc ≫ ·) hJ').symm.trans
    (Category.assoc _ _ _).symm)
  have hn : (ihom MB).map F ≫ (MonoidalClosed.pre S).app _ =
    (MonoidalClosed.pre S).app _ ≫ (ihom MA).map F := (MonoidalClosed.pre S).naturality F
  exact (congrArg (· ≫ (ihom MA).map F) hJ).trans
    (((Category.assoc _ _ _).trans (congrArg (Subcomplex.ι _ ≫ ·) hn.symm)))

/-- Transformations of a square of families of functors. -/
theorem restricted_transformation {K K' L L' X X' : SSet.{u}} {S : K ⟶ K'} {J : L ⟶ L'}
    {e : K' ⊗ L ⟶ X} {e' : K ⊗ L' ⟶ X'} {R : X' ⟶ X} (he : K ◁ J ≫ e' ≫ R = S ▷ L ≫ e)
    {c : X ⊗ Δ[1] ⟶ X} {c' : X' ⊗ Δ[1] ⟶ X'} (hc : c' ≫ R = R ▷ Δ[1] ≫ c) :
    K ◁ (J ▷ Δ[1]) ≫ ((α_ K L' Δ[1]).inv ≫ e' ▷ Δ[1] ≫ c') ≫ R =
      S ▷ (L ⊗ Δ[1]) ≫ (α_ K' L Δ[1]).inv ≫ e ▷ Δ[1] ≫ c := by
  rw [Category.assoc, Category.assoc, hc, ← comp_whiskerRight_assoc,
    whiskerRight_postcompositionFamily, he]
  simp only [← Category.assoc]
  congr 1

variable
  (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC)
  (hqE : IsDeltaMonoidal 1 qE) (ha : IsMonoidalFunctor p qB a) (hg : IsMonoidalFunctor qB qC g)
  (hg' : IsMonoidalFunctor p qC g') (hh : IsMonoidalFunctor qB qE h)
  (hh' : IsMonoidalFunctor p qE h') (hag : a ≫ g = g') (hah : a ≫ h = h')
  (hR₁ : R ≫ toAlgebra qC g = toAlgebra qC g' ≫ a) (hR₂ : R ≫ arrow qC g = arrow qC g')
  (hR'₁ : R' ≫ toAlgebra qE h = toAlgebra qE h' ≫ a) (hR'₂ : R' ≫ arrow qE h = arrow qE h')
  {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE h}
  {ψ : leftModuleOfFunctor qE h ⟶ leftModuleOfFunctor qC g}
  {hM : Quasicategory (leftModuleOfFunctor qC g)} {hN : Quasicategory (leftModuleOfFunctor qE h)}
  {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
    (ObjectProperty.homMk ψ)}
  (hadj : IsLinearAdjunction qB (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g) (toAlgebra qE h) adj)
  (hφ : SSet.PreservesSmallColimits.{w} hadj.1.underlying)
  (hψ : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying)
  {φ' : leftModuleOfFunctor qC g' ⟶ leftModuleOfFunctor qE h'}
  (hφ' : IsLinearFunctor p (toAlgebra qC g') (toAlgebra qE h') φ') (hφR : φ' ≫ R' = R ≫ φ)
  (hφ'c : SSet.PreservesSmallColimits.{w} hφ'.underlying)

include hp hqB hqC hqE ha hg hg' hh hh' hag hah hR₁ hR₂ hR'₁ hR'₂ hψ hφR in
/-- **Composition keeps universal arrows to restriction of linearity.** -/
theorem keepsUniversalArrows_postcomposition
    {J : (cocontinuousLinearFunctors.{w} qB rB (toAlgebra qC g) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p rA (toAlgebra qC g')}
    (hJ : J ≫ Subcomplex.ι _ ≫ (ihom MA).map R = Subcomplex.ι _ ≫ (MonoidalClosed.pre S).app _)
    {J' : (cocontinuousLinearFunctors.{w} qB rB (toAlgebra qE h) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p rA (toAlgebra qE h')}
    (hJ' : J' ≫ Subcomplex.ι _ ≫ (ihom MA).map R' =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre S).app _)
    {x} (hx : ∃ (d : _) (e : Edge ((cocontinuousPostcomposition (r := rA) hφ' hφ'c).app _ x)
      (J'.app _ d)), IsUniversalArrow J' e) :
    KeepsUniversalArrows J J' (cocontinuousPostcomposition (r := rA) hφ' hφ'c)
      (cocontinuousPostcomposition (r := rB) hadj.1 hφ) x := by
  have := quasicategory_nDelta_one.{u}
  have hC := hg'.isLeftTensored_module hp hqC
  have hE := hh'.isLeftTensored_module hp hqE
  have := hC.innerFibration
  have := hE.innerFibration
  have := (hg.isLeftTensored_module hqB hqC).innerFibration
  have := (hh.isLeftTensored_module hqB hqE).innerFibration
  have := hC.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.1
  have hM' : Quasicategory (leftModuleOfFunctor qC g') :=
    quasicategory_of_innerFibration (toAlgebra qC g' ≫ p)
  have hN' : Quasicategory (leftModuleOfFunctor qE h') :=
    quasicategory_of_innerFibration (toAlgebra qE h' ≫ p)
  -- the restricted adjunction
  have sE := isPullback_leftModule hah hR'₁ hR'₂
  obtain ⟨F', G', adj', hover, hF', hG', hε⟩ := hadj.isOver.exists_of_isPullback
    (C' := ⟨leftModuleOfFunctor qC g', hM'⟩) (D' := ⟨leftModuleOfFunctor qE h', hN'⟩)
    (isPullback_leftModule hag hR₁ hR₂) sE
  obtain rfl : F' = ObjectProperty.homMk φ' :=
    ObjectProperty.hom_ext _ (sE.hom_ext (hF'.trans hφR.symm) (hover.1.trans hφ'.1.symm))
  have hid := IsMonoidalFunctor.id qE
  have hR'₃ : R' ≫ arrow qE h = arrow qE h' ≫ (ihom (Δ[1] : SSet.{u})).map (𝟙 E) := by
    rw [hR'₂, CategoryTheory.Functor.map_id, Category.comp_id]
  have hGs : G'.hom ≫ source qC g' = R' ≫ ψ ≫ source qC g := by
    have hs : R ≫ source qC g = source qC g' := by
      have := congrArg (· ≫ arrowEnd C 0) hR₂
      simpa only [source, selfTensored.source, arrow, Category.assoc] using this
    rw [← hs, ← Category.assoc, hG', Category.assoc]
    rfl
  have hGl : IsLinearFunctor p (toAlgebra qE h') (toAlgebra qC g') G'.hom :=
    IntegralKernel.isLinearFunctor_of_source hqB hp hqE hqE hqC hh hh' hg ha hid hg' hR'₁ hR'₃
      hadj.2.1 hGs hover.2.1
  have hGc : SSet.PreservesSmallColimits.{w} hGl.underlying :=
    IntegralKernel.preservesSmallColimits_of_source hqB hp hqE hqE hqC hh hh' hg ha hid hg' hR'₁
      hR'₃ hadj.2.1 hGs hGl
      ((congrArg SSet.PreservesSmallColimits.{w} ((cancel_mono (fibre qE _).ι).1 rfl :
        𝟙 _ = fibreMap (𝟙 E) hid.1 (NDelta.corolla 1))).mp
          fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc) hψ
  have hadj' : IsLinearAdjunction p (M := ⟨_, hM'⟩) (N := ⟨_, hN'⟩) (toAlgebra qC g')
      (toAlgebra qE h') adj' := ⟨hφ', hGl, hover.2.2⟩
  obtain ⟨adjQ, hQ⟩ := exists_adjunction_linearPostcomposition (r := rB)
    (P := fun K => ∃ h : IsLinearFunctor qB rB _ K, SSet.PreservesSmallColimits.{w} h.underlying)
    (P' := fun K => ∃ h : IsLinearFunctor qB rB _ K, SSet.PreservesSmallColimits.{w} h.underlying)
    hadj (fun _ _ hK => exists_preservesSmallColimits_comp hK.1 hK.2 ⟨hadj.1, hφ⟩)
    (fun _ _ hK => exists_preservesSmallColimits_comp hK.1 hK.2 ⟨hadj.2.1, hψ⟩)
  obtain ⟨adjP, hP⟩ := exists_adjunction_linearPostcomposition (r := rA)
    (P := fun K => ∃ h : IsLinearFunctor p rA _ K, SSet.PreservesSmallColimits.{w} h.underlying)
    (P' := fun K => ∃ h : IsLinearFunctor p rA _ K, SSet.PreservesSmallColimits.{w} h.underlying)
    hadj' (fun _ _ hK => exists_preservesSmallColimits_comp hK.1 hK.2 ⟨hφ', hφ'c⟩)
    (fun _ _ hK => exists_preservesSmallColimits_comp hK.1 hK.2 ⟨hGl, hGc⟩)
  have h₁ := restriction_cocontinuousPostcomposition hah hR'₁ hR'₂ hadj.1 hφ hφ' hφ'c hφR hJ hJ'
  have h₂ := restriction_cocontinuousPostcomposition hag hR₁ hR₂ hadj.2.1 hψ hGl hGc hG' hJ' hJ
  have h₃ : adjQ.counit ≫ J' = (J' ▷ Δ[1]) ≫ adjP.counit := by
    refine cocontinuousLinearFunctors_hom_ext hah hR'₁ hR'₂ (MonoidalClosed.uncurry_injective ?_)
    have hev : MA ◁ J' ≫ MonoidalClosed.uncurry (Subcomplex.ι _) ≫ R' =
        S ▷ _ ≫ MonoidalClosed.uncurry (Subcomplex.ι _) := by
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left, hJ']
      exact MonoidalClosed.uncurry_pre_app _ _ _
    refine (congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans
      ((congrArg (adjQ.counit ≫ ·) hJ').trans (Category.assoc _ _ _).symm))).trans
        ((MonoidalClosed.uncurry_pre_app _ _ _).trans ?_)
    refine (congrArg (S ▷ _ ≫ ·) hQ).trans (Eq.symm ?_)
    refine (congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans
      (congrArg (J' ▷ Δ[1] ≫ ·) (Category.assoc _ _ _).symm))).trans
        ((MonoidalClosed.uncurry_natural_left _ _).trans ?_)
    refine (congrArg (MA ◁ (J' ▷ Δ[1]) ≫ ·) ((MonoidalClosed.uncurry_natural_right _ _).trans
      (congrArg (· ≫ R') hP))).trans ?_
    exact restricted_transformation hev hε
  exact keepsUniversalArrows_of_adjunctions adjP adjQ h₁ h₂.symm h₃ hx

end FurtherTheorems.PerfectTransforms
