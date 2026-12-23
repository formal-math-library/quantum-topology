/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.AlgebraPart
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.KanTransport
import Canon.Lemmas.InfinityCat.Proofs.SectionPrecompositionEquivalence

/-!
# Monoidal functors over `Assoc^⊗` and over `N(Δᵒᵖ)`

The monoidal infinity-category that acts on a left-tensored one over `LM^⊗` has a model over
`Assoc^⊗` and, by pullback along the cut functor, one over `N(Δᵒᵖ)`.  The functors that keep
coCartesian edges are the same for both, up to natural equivalence (compare Lurie, *Higher algebra*,
Propositions 4.1.2.10 and 4.2.2.9).

## Main results

* `InfinityCat.LMLinear.exists_algebraMap`: functors over `N(Δᵒᵖ)` come from `Assoc^⊗`.
* `InfinityCat.LMLinear.areNaturallyEquivalentOver_of_algebraMap`: they do so in one way only.
* `InfinityCat.LMLinear.exists_algebraMap_areNaturallyEquivalentOver`: the case of equivalences.
-/

universe u

open CategoryTheory SSet Simplicial Limits
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

open KanRestriction (KeepsCoCartesian)

variable {O O' : SSet.{u}} {q : O ⟶ lmNerve.{u}} {q' : O' ⟶ lmNerve.{u}}

/-- The part over `Assoc^⊗`, as a family over `LM^⊗`. -/
abbrev algebraFamily (q : O ⟶ lmNerve.{u}) : lmAlgebraPart q ⟶ lmNerve.{u} :=
  pullback.fst q assToLM ≫ q

/-- The monoidal infinity-category over `N(Δᵒᵖ)`, as a family over `N(Δᵒᵖ × [1])`. -/
abbrev algebraEnd (q : O ⟶ lmNerve.{u}) : algebraPart q ⟶ deltaOpArrowNerve.{u} :=
  pullback.snd q (deltaOpArrowEnd 1 ≫ lcutGammaNerve) ≫ deltaOpArrowEnd 1

/-- Functors over `Assoc^⊗` that keep coCartesian edges restrict to such functors. -/
theorem keepsCoCartesian_algebraPartMap_comp (hq : IsCoCartesianFibration q)
    {F : lmAlgebraPart q ⟶ O'} (hF : KeepsCoCartesian (algebraFamily q) q' F) :
    KeepsCoCartesian (algebraEnd q) q' (algebraPartMap q ≫ F) := fun e he =>
  hF _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_comp_of_leftFibrations (leftFibrations_fst q) hq)
      (isPullback_algebraPartMap q) e).2 he)

/-- **Restriction along the cut functor** is an equivalence. -/
theorem isEquivalence_restrict_algebraPartMap (hq : SSet.IsLeftTensored q)
    (hq' : SSet.IsLeftTensored q') :
    IsEquivalence (sectionsPrecomposition (π := q') (P := KeepsCoCartesian (algebraEnd q) q')
      (Q := KeepsCoCartesian (algebraFamily q) q') (isPullback_algebraPartMap q).w fun _ _ =>
        keepsCoCartesian_algebraPartMap_comp (isCoCartesianFibration_of_isLeftTensored hq)) :=
  isEquivalence_restrict_lcutGammaNerve (isCoCartesianFibration_comp_of_leftFibrations
    (leftFibrations_fst q) (isCoCartesianFibration_of_isLeftTensored hq)) hq'
      (isPullback_algebraPartMap q) _

/-- The coCartesian edges of the part over `Assoc^⊗`, as a family over `LM^⊗`. -/
theorem isCoCartesianEdge_algebraFamily_iff (hq : IsCoCartesianFibration q)
    (e : (lmAlgebraPart q) _⦋1⦌) :
    IsCoCartesianEdge (algebraFamily q) e ↔ IsCoCartesianEdge (lmAlgebraProj q) e :=
  (isCoCartesianEdge_comp_iff_of_leftFibrations (leftFibrations_fst q) hq).trans
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
      (IsPullback.of_hasPullback q assToLM) e)

/-- The coCartesian edges of the monoidal infinity-category over `N(Δᵒᵖ)`, as a family over
`N(Δᵒᵖ × [1])`. -/
theorem isCoCartesianEdge_algebraEnd_iff (hq : IsCoCartesianFibration q)
    (e : (algebraPart q) _⦋1⦌) :
    IsCoCartesianEdge (algebraEnd q) e ↔ IsCoCartesianEdge (algebraProj q) e := by
  rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_comp_of_leftFibrations (leftFibrations_fst q) hq)
      (isPullback_algebraPartMap q) e,
    isCoCartesianEdge_comp_iff_of_leftFibrations (leftFibrations_fst q) hq,
    ← Straightening.isCoCartesianEdge_app_iff_of_isPullback hq (isPullback_algebraPart q) e,
    ← NatTrans.comp_app_apply, algebraPartMap, pullback.lift_fst]

/-- **Monoidal functors extend from `N(Δᵒᵖ)` to `Assoc^⊗`**, up to natural equivalence. -/
theorem exists_algebraMap (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {v : algebraPart q ⟶ algebraPart q'} (hv : v ≫ algebraProj q' = algebraProj q)
    (hc : KeepsCoCartesian (algebraProj q) (algebraProj q') v) :
    ∃ (w : lmAlgebraPart q ⟶ lmAlgebraPart q') (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q),
      KeepsCoCartesian (lmAlgebraProj q) (lmAlgebraProj q') w ∧
        AreNaturallyEquivalentOver (algebraProj q') (algebraMap hw) v := by
  have h := isCoCartesianFibration_of_isLeftTensored hq
  have h' := isCoCartesianFibration_of_isLeftTensored hq'
  have := h'.1
  have hv' : v ≫ pullback.snd q' _ = pullback.snd q _ := by
    rwa [← cancel_mono baseIso.hom, Category.assoc]
  obtain ⟨F, hF, hFc, e⟩ := exists_section_of_isEquivalence
    (isEquivalence_restrict_algebraPartMap hq hq') (f := v ≫ pullback.fst q' _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% hv', Category.assoc]) fun e he => by
      rw [NatTrans.comp_app_apply, Straightening.isCoCartesianEdge_app_iff_of_isPullback h'
        (isPullback_algebraPart q')]
      exact hc e ((isCoCartesianEdge_algebraEnd_iff h e).1 he)
  have hw := hF.trans pullback.condition
  refine ⟨pullback.lift F (lmAlgebraProj q) hw, pullback.lift_snd _ _ _, fun e he => ?_, ?_⟩
  · rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback h'
      (IsPullback.of_hasPullback q' assToLM), ← NatTrans.comp_app_apply, pullback.lift_fst]
    exact hFc e ((isCoCartesianEdge_algebraFamily_iff h e).2 he)
  · refine AreNaturallyEquivalentOver.of_isPullback (isPullback_algebraPart q')
      ((algebraMap_algebraProj _).trans hv.symm) ?_
    rwa [algebraMap, pullback.lift_fst, pullback.lift_fst]

/-- **Monoidal functors over `Assoc^⊗` are equivalent if they are over `N(Δᵒᵖ)`.** -/
theorem areNaturallyEquivalentOver_of_algebraMap (hq : SSet.IsLeftTensored q)
    (hq' : SSet.IsLeftTensored q') {w w' : lmAlgebraPart q ⟶ lmAlgebraPart q'}
    (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) (hw' : w' ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hc : KeepsCoCartesian (lmAlgebraProj q) (lmAlgebraProj q') w)
    (hc' : KeepsCoCartesian (lmAlgebraProj q) (lmAlgebraProj q') w')
    (h : AreNaturallyEquivalentOver (algebraProj q') (algebraMap hw) (algebraMap hw')) :
    AreNaturallyEquivalentOver (lmAlgebraProj q') w w' := by
  have h₁ := isCoCartesianFibration_of_isLeftTensored hq
  have h₂ := isCoCartesianFibration_of_isLeftTensored hq'
  have := h₂.1
  have sq := IsPullback.of_hasPullback q' assToLM.{u}
  have hF {w : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) :
      (w ≫ pullback.fst q' assToLM) ≫ q' = algebraFamily q := by
    rw [Category.assoc, sq.w, reassoc_of% hw]
    exact pullback.condition.symm
  have hFc {w : lmAlgebraPart q ⟶ lmAlgebraPart q'}
      (hc : KeepsCoCartesian (lmAlgebraProj q) (lmAlgebraProj q') w) :
      KeepsCoCartesian (algebraFamily q) q' (w ≫ pullback.fst q' assToLM) := fun e he => by
    rw [NatTrans.comp_app_apply, Straightening.isCoCartesianEdge_app_iff_of_isPullback h₂ sq]
    exact hc e ((isCoCartesianEdge_algebraFamily_iff h₁ e).1 he)
  have e := h.comp_of_comm (q := q') (pullback.fst _ _) _ (isPullback_algebraPart q').w
  rw [algebraMap, algebraMap, pullback.lift_fst, pullback.lift_fst] at e
  exact AreNaturallyEquivalentOver.of_isPullback sq (hw.trans hw'.symm)
    (areNaturallyEquivalentOver_of_restrict (isEquivalence_restrict_algebraPartMap hq hq')
      (hF hw) (hF hw') (hFc hc) (hFc hc') e)

/-- The map over `N(Δᵒᵖ)` that the identity gives. -/
theorem algebraMap_id : algebraMap (Category.id_comp (lmAlgebraProj q)) = 𝟙 (algebraPart q) :=
  pullback.hom_ext (by rw [algebraMap, pullback.lift_fst, algebraPartMap, Category.id_comp,
    Category.id_comp, pullback.lift_fst]) (by rw [algebraMap, pullback.lift_snd, Category.id_comp])

/-- The map over `N(Δᵒᵖ)` restricts the functor over `Assoc^⊗`. -/
theorem algebraMap_algebraPartMap {w : lmAlgebraPart q ⟶ lmAlgebraPart q'}
    (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) :
    algebraMap hw ≫ algebraPartMap q' = algebraPartMap q ≫ w := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, algebraPartMap, pullback.lift_fst, algebraMap, pullback.lift_fst,
      Category.assoc]
  · rw [Category.assoc, algebraPartMap, pullback.lift_snd, algebraMap, pullback.lift_snd_assoc,
      Category.assoc, hw, algebraPartMap, pullback.lift_snd]

/-- The map over `N(Δᵒᵖ)` that a composite gives. -/
theorem algebraMap_comp {O'' : SSet.{u}} {q'' : O'' ⟶ lmNerve.{u}}
    {w : lmAlgebraPart q ⟶ lmAlgebraPart q'} {w' : lmAlgebraPart q' ⟶ lmAlgebraPart q''}
    (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q) (hw' : w' ≫ lmAlgebraProj q'' = lmAlgebraProj q')
    (h : (w ≫ w') ≫ lmAlgebraProj q'' = lmAlgebraProj q) :
    algebraMap h = algebraMap hw ≫ algebraMap hw' := by
  refine (isPullback_algebraPartMap_snd q'').hom_ext ?_ ?_
  · rw [algebraMap_algebraPartMap, Category.assoc, algebraMap_algebraPartMap,
      reassoc_of% algebraMap_algebraPartMap hw]
  · rw [algebraMap, pullback.lift_snd, Category.assoc, algebraMap, algebraMap, pullback.lift_snd,
      pullback.lift_snd]

/-- The monoidal infinity-category over `N(Δᵒᵖ)` is a coCartesian fibration. -/
theorem isCoCartesianFibration_algebraProj (hq : SSet.IsLeftTensored q) :
    IsCoCartesianFibration (algebraProj q) :=
  (isCoCartesianFibration_of_isLeftTensored hq).of_isPullback (isPullback_algebraPart q)

/-- Functors over `Assoc^⊗` are inverse on one side if they are over `N(Δᵒᵖ)`. -/
theorem areNaturallyEquivalentOver_id_comp (hq : SSet.IsLeftTensored q)
    {w : lmAlgebraPart q ⟶ lmAlgebraPart q'} {w' : lmAlgebraPart q' ⟶ lmAlgebraPart q}
    {hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q} {hw' : w' ≫ lmAlgebraProj q = lmAlgebraProj q'}
    (hc : KeepsCoCartesian (lmAlgebraProj q) (lmAlgebraProj q') w)
    (hc' : KeepsCoCartesian (lmAlgebraProj q') (lmAlgebraProj q) w')
    {v : algebraPart q ⟶ algebraPart q'} {v' : algebraPart q' ⟶ algebraPart q}
    (h : AreNaturallyEquivalentOver (algebraProj q') (algebraMap hw) v)
    (h' : AreNaturallyEquivalentOver (algebraProj q) (algebraMap hw') v')
    (e : AreNaturallyEquivalentOver (algebraProj q) (𝟙 _) (v ≫ v')) :
    AreNaturallyEquivalentOver (lmAlgebraProj q) (𝟙 _) (w ≫ w') := by
  have hp := isCoCartesianFibration_algebraProj hq
  have := hp.1
  refine areNaturallyEquivalentOver_of_algebraMap hq hq (Category.id_comp _)
    (by rw [Category.assoc, hw', hw]) (fun _ he => he) (fun e he => hc' _ (hc e he)) ?_
  rw [algebraMap_id, algebraMap_comp hw hw']
  exact CatTransfer.areNaturallyEquivalentOver_trans hp e
    (CatTransfer.areNaturallyEquivalentOver_symm hp (CatTransfer.areNaturallyEquivalentOver_trans hp
      (CatTransfer.areNaturallyEquivalentOver_comp_right _ (algebraMap_algebraProj hw') h)
      (CatTransfer.areNaturallyEquivalentOver_comp_left v h')))

/-- **An equivalence of the monoidal infinity-categories over `N(Δᵒᵖ)`** comes from one over
`Assoc^⊗`, up to natural equivalence. -/
theorem exists_algebraMap_areNaturallyEquivalentOver (hq : SSet.IsLeftTensored q)
    (hq' : SSet.IsLeftTensored q') (v : algebraPart q ⟶ algebraPart q') (hv : IsEquivalence v)
    (h : v ≫ algebraProj q' = algebraProj q) :
    ∃ (w : lmAlgebraPart q ⟶ lmAlgebraPart q') (hw : w ≫ lmAlgebraProj q' = lmAlgebraProj q),
      IsEquivalence w ∧ AreNaturallyEquivalentOver (algebraProj q') (algebraMap hw) v := by
  have hp := isCoCartesianFibration_algebraProj hq
  have hp' := isCoCartesianFibration_algebraProj hq'
  have := quasicategory_nDelta_one.{u}
  have hl' := (isCoCartesianFibration_of_isLeftTensored hq').of_isPullback
    (IsPullback.of_hasPullback q' assToLM)
  have hl := (isCoCartesianFibration_of_isLeftTensored hq).of_isPullback
    (IsPullback.of_hasPullback q assToLM)
  have := hl.1
  have := hl'.1
  have : Quasicategory (lmAlgebraPart q) := quasicategory_of_innerFibration (lmAlgebraProj q)
  have : Quasicategory (lmAlgebraPart q') := quasicategory_of_innerFibration (lmAlgebraProj q')
  obtain ⟨-, hvc, v', hv', hvc', e, e'⟩ :=
    CatTransfer.exists_inverse_preserving hp hp' (hv.isEquivalenceOver hp hp' h)
  obtain ⟨w, hw, hwc, hwv⟩ := exists_algebraMap hq hq' h hvc
  obtain ⟨w', hw', hwc', hwv'⟩ := exists_algebraMap hq' hq hv' hvc'
  exact ⟨w, hw, IsEquivalenceOver.isEquivalence (p := lmAlgebraProj q) (q := lmAlgebraProj q')
    ⟨hw, w', hw', areNaturallyEquivalentOver_id_comp hq hwc hwc' hwv hwv' e,
      CatTransfer.areNaturallyEquivalentOver_symm hl' (areNaturallyEquivalentOver_id_comp hq' hwc'
        hwc hwv' hwv (CatTransfer.areNaturallyEquivalentOver_symm hp' e'))⟩, hwv⟩

end InfinityCat.LMLinear
