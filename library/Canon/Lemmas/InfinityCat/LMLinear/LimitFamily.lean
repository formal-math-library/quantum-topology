/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LMLinear.IdentitySections
import Canon.Lemmas.InfinityCat.LMLinear.LeftTensoredOfLetters
import Canon.Lemmas.InfinityCat.LMLinear.Segal
import Canon.Lemmas.InfinityCat.LimitsAlong.CommaSegal
import Canon.Lemmas.InfinityCat.MarkedDescent.SplitSteps

/-!
# The left-tensored infinity-category of a family over `Δᵒᵖ × [1]`

Let `P` be a coCartesian fibration over the nerve of `Δᵒᵖ × [1]` whose fibre over an object is the
product of those over the letters of its value under the diagram of a left module.  The limits of
`P` over the maps from the objects of `LM^⊗` to this diagram form a left-tensored ∞-category.

## Main definitions and results

* `InfinityCat.LMLinear.limitFamily`: the family of these limits.
* `InfinityCat.LMLinear.isLeftTensored_limitFamily`
* `InfinityCat.LMLinear.exists_isLeftTensored_of_splitsLetters`: the restriction of this
  ∞-category to `Δᵒᵖ × [1]` is equivalent to `P`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits ComplementaryLemmas

noncomputable section

namespace InfinityCat.LMLinear

/-- A map of `LM^⊗` that keeps one entry is determined by this entry. -/
theorem lmEdge_eq_entryEdge {x y : LM} (f : x ⟶ y) (hy : y.n = 1) {i : Fin x.n}
    (hf : ∀ j, (LM.Hom.toAss f).fibre j = [i]) : lmEdge.{u} f = (LM.entryEdge x i).edge := by
  obtain ⟨n, c⟩ := y
  obtain rfl : n = 1 := hy
  obtain ⟨d, rfl⟩ : ∃ d, c = fun _ => d :=
    ⟨c (0 : Fin 1), funext fun j => congrArg c (Subsingleton.elim _ _)⟩
  exact LM.eq_entryEdge (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (congrArg ULift.up ((NerveOperads.nerveMap_mk₁ (LM.toAss ⋙ Ass.toFinPointed) f).trans
      (congrArg _ (map_eq_proj f (hf (0 : Fin 1))))))

variable {X : SSet.{u}} {P : X ⟶ deltaOpArrowNerve.{u}}

/-- `LM^⊗` as the nerve of a small category. -/
abbrev smallNerveIso : nerve (AsSmall.{u} LM) ≅ lmNerve.{u} :=
  nerveSmallIso LM ≪≫ lmNerveIso

variable (P) in
/-- The limits of `P` over the maps from the objects of `LM^⊗` to the diagram of a left module. -/
abbrev limitFamily : (limitsAlong (commaSource CutArrows.smallGamma.{u})
    (pullback.snd P (nerveMap (Comma.snd (𝟭 _) CutArrows.smallGamma))) : SSet.{u}) ⟶
      lmNerve.{u} :=
  limitsAlong.proj _ _ ≫ smallNerveIso.hom

/-- **The limits form a left-tensored ∞-category** if the letters split the fibres of `P`. -/
theorem isLeftTensored_limitFamily (hP : IsCoCartesianFibration P)
    (hs : CutArrows.SplitsLetters P) : SSet.IsLeftTensored (limitFamily P) := by
  have hq := limitsAlong.isCoCartesianFibration_proj
    (commaSource.isCartesianFibration CutArrows.smallGamma.{u})
    (hP.of_isPullback (IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 _) _))))
  have sq : IsPullback (𝟙 _) (limitFamily P) (limitsAlong.proj _ _) smallNerveIso.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  refine isLeftTensored_of_splitsFibreOver (hq.of_isPullback sq) fun x =>
    .of_isPullback sq ((commaSource.splitsFibreOver hP
      (fun i => (CutArrows.smallLetter.{u} x ⟨i⟩).hom)
      (CutArrows.descends_proj_letters hP hs x)
      fun i => CutArrows.descends_proj_identity hP hs _).of_eq
        (ComposableArrows.ext₀ rfl) fun i => ?_)
  refine (congrArg (smallNerveIso.inv.app (op ⦋1⦌)) (lmEdge_eq_entryEdge _
    (CutArrows.isLetter_letter i) (CutArrows.fibre_letter i))).symm.trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Families over `Δᵒᵖ × [1]` are restrictions of left-tensored ∞-categories**, up to equivalence,
if the letters split their fibres. -/
theorem exists_isLeftTensored_of_splitsLetters (hP : IsCoCartesianFibration P)
    (hs : CutArrows.SplitsLetters P) :
    ∃ (O : SSet.{u}) (q : O ⟶ lmNerve.{u}), SSet.IsLeftTensored q ∧
      ∃ ε : pullback q lcutGammaNerve ⟶ X, IsEquivalence ε ∧ ε ≫ P = pullback.snd _ _ := by
  obtain ⟨ε, hε⟩ := commaSource.exists_isEquivalenceOver_pullback hP
    (CutArrows.descends_proj_identity hP hs)
  have hq := isLeftTensored_limitFamily hP hs
  let G := nerveMap CutArrows.smallGamma.{u}
  let t := limitsAlong.proj (commaSource CutArrows.smallGamma.{u})
    (pullback.snd P (nerveMap (Comma.snd (𝟭 _) CutArrows.smallGamma)))
  have sq := IsPullback.of_hasPullback (limitFamily P) lcutGammaNerve
  have sq' : IsPullback (pullback.fst t G) (pullback.snd t G) (limitFamily P) lcutGammaNerve :=
    ⟨⟨pullback.condition_assoc smallNerveIso.hom⟩,
      ⟨pullbackIsPullbackOfCompMono t G smallNerveIso.hom⟩⟩
  let e := sq.isoIsPullback _ _ sq'
  have := hP.1
  have := (((isCocartesianFibration_iff _).1 hq.1).of_isPullback sq).1
  have := quasicategory_of_innerFibration P
  have := quasicategory_of_innerFibration (pullback.snd (limitFamily P) lcutGammaNerve)
  have := quasicategory_of_iso e
  refine ⟨_, limitFamily P, hq, e.hom ≫ ε,
    (isEquivalence_of_isIso e.hom).comp hε.isEquivalence, ?_⟩
  rw [Category.assoc, hε.1]
  exact IsPullback.isoIsPullback_hom_snd _ _ _ _

end InfinityCat.LMLinear
