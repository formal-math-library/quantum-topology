import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraStable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.Proofs.CompactPoint
import Canon.Lemmas.InfinityCat.Proofs.DualityPairing
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Spectra act on every cocomplete stable infinity-category

Evaluation at the sphere spectrum identifies the functors from spectra to `D` that preserve small
colimits with `D`, for every stable `D` with small colimits, presentable or not.  So each such `D`
has a unitor `Sp × D ⟶ D`, the action of spectra.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.2.

## Main results

* `FurtherNotions.isEquivalence_evalAt_spectra_of_isCocomplete`: the universal property.
* `FurtherNotions.exists_isUnitConstraint_of_isCocomplete`: the action.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet InfinityCat InfinityFoundations

noncomputable section

namespace FurtherNotions

/-- Let evaluation at `s` and at `t` be equivalences on the functors from `U` and from `V` to each
of the two that preserve small colimits.  If evaluation at `s` is one for `D`, so is that at `t`. -/
theorem isEquivalence_evalAt_of_isEquivalence_evalAt {U V D : SSet.{u}} [Quasicategory U]
    [Quasicategory V] [Quasicategory D] {s : U _⦋0⦌} {t : V _⦋0⦌}
    (hU : IsEquivalence ((cocontinuousFunctors.{w} U U).ι ≫ evalAt U s))
    (hUV : IsEquivalence ((cocontinuousFunctors.{w} U V).ι ≫ evalAt V s))
    (hV : IsEquivalence ((cocontinuousFunctors.{w} V V).ι ≫ evalAt V t))
    (hVU : IsEquivalence ((cocontinuousFunctors.{w} V U).ι ≫ evalAt U t))
    (hD : IsEquivalence ((cocontinuousFunctors.{w} U D).ι ≫ evalAt D s)) :
    IsEquivalence ((cocontinuousFunctors.{w} V D).ι ≫ evalAt D t) := by
  obtain ⟨F, hF, e, he⟩ := exists_cocontinuous_of_isEquivalence_evalAt s hUV t
  obtain ⟨G, hG, e', he'⟩ := exists_cocontinuous_of_isEquivalence_evalAt t hVU s
  obtain ⟨i⟩ := nonempty_hoIso_of_edge _ he
  obtain ⟨i'⟩ := nonempty_hoIso_of_edge _ he'
  obtain ⟨k⟩ := nonempty_hoIso_of_edge _ (he.map G)
  obtain ⟨k'⟩ := nonempty_hoIso_of_edge _ (he'.map F)
  have h₁ : AreNaturallyEquivalent (F ≫ G) (𝟙 U) := areNaturallyEquivalent_of_evalAt hU
    (PresentableObj.preservesSmallColimits_comp hF hG)
    (PresentableObj.preservesSmallColimits_id U) ⟨k ≪≫ i'⟩
  have h₂ : AreNaturallyEquivalent (G ≫ F) (𝟙 V) := areNaturallyEquivalent_of_evalAt hV
    (PresentableObj.preservesSmallColimits_comp hG hF)
    (PresentableObj.preservesSmallColimits_id V) ⟨k' ≪≫ i⟩
  obtain ⟨R, hR, hRe⟩ := IsEquivalence.restrictsToEquivalence_cocontinuousMaps.{w} (E := D)
    (e := F) ⟨inferInstance, inferInstance, G, h₁.symm, h₂⟩
  refine IsEquivalence.of_areNaturallyEquivalent ?_
    ((areNaturallyEquivalent_evalAt_of_edge e ((isInvertibleEdge_iff_edge e).1 he)).comp_left _)
  have h : (cocontinuousFunctors.{w} V D).ι ≫ evalAt D (F.app _ s) =
      R ≫ (cocontinuousFunctors.{w} U D).ι ≫ evalAt D s := by
    rw [← pre_comp_evalAt]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt D s) hR.symm)).trans
      (Category.assoc _ _ _)
  exact h ▸ hRe.comp hD

/-- A presentable stable infinity-category with an object at which evaluation is an equivalence
for every stable `D` with small colimits. -/
theorem exists_isEquivalence_evalAt_of_isCocomplete :
    ∃ (Z : SSet.{w + 1}) (_ : Quasicategory Z) (z : Z _⦋0⦌),
      InfinityCat.IsPresentable.{w} Z ∧ IsStableCategory Z ∧
        ∀ (D : SSet.{w + 1}) [Quasicategory D], IsCocomplete.{w} D → IsStableCategory D →
          IsEquivalence ((cocontinuousFunctors.{w} Z D).ι ≫ evalAt D z) := by
  let B := nerve Band.{w + 1} ⊗ Δ[1]
  let J := B.op
  let P := presheaves.{w} J
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (Δ[1] : SSet.{w + 1}) := ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory B := quasicategory_tensor
  have : Quasicategory J := JoyalHorn.quasicategory_op
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have : Quasicategory P := inferInstance
  have : ∀ n, Small.{w} (J.obj n) := fun n => small_obj_band n
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding J
  obtain ⟨χ, hχ⟩ := id hj.2
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation hj hχ
  obtain ⟨W, hWs, hWloc, hWD⟩ := exists_spectrumEdges.{0} j hφ
  let Z : SSet.{w + 1} := (localSubcategory W : SSet.{w + 1})
  have : Quasicategory Z := quasicategory_fullSubcomplex _
  have hP : InfinityCat.IsPresentable.{w} P := isPresentable_presheaves_filtered
  obtain ⟨κ, hκ, hκW⟩ := hP.exists_cardinal_compactEnds W
  obtain ⟨L₀, hL₀⟩ := exists_isLeftAdjoint_localSubcategory hκ
    (fun U hU => hasColimitsOfShape_of_hasSmallColimits hP.1 hU)
    hasSmallFillers_presheaves hκW
  have : Quasicategory spectra.{w} := quasicategory_spectra
  obtain ⟨θ, hθ, -, -⟩ := exists_isEquivalence_localSubcategory_spectra W hWloc
  let up : uliftFunctor.{0}.obj spectra.{w} ≅ spectra.{w} :=
    NatIso.ofComponents (fun n => Equiv.toIso Equiv.ulift) fun _ => rfl
  have hθ' := (SSet.Ulift.isEquivalence_map.{0} hθ).comp (isEquivalence_of_isIso up.hom)
  obtain ⟨_, hS⟩ := exists_isPresentable_spectra.{w}
  obtain ⟨-, -, G, h₁, h₂⟩ := id hθ'
  let x₀ : J _⦋0⦌ := opObjEquiv.symm
    ((ι₁ : nerve Band.{w + 1} ⟶ B).app _ (staircaseToBand.app _ (staircaseVertex 0)))
  refine ⟨uliftFunctor.{0}.obj Z, inferInstance, ULift.up (L₀.app _ (j.app _ x₀)),
    hθ'.isPresentable_iff.2 hS, isStableCategory_of_isEquivalence (F := G)
      ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ isStableCategory_spectra,
    fun D _ hD hDs => ?_⟩
  obtain ⟨hle, hL₀e⟩ := exists_isEquivalence_uliftRestriction_localSubcategory.{w, 0} hP hL₀ D
  have h := hL₀e.comp (hWD D hDs
    (isEquivalence_restriction_cocontinuousFunctors.{0} hj (E := D) hD))
  rw [Subcomplex.lift_ι_assoc, Category.assoc] at h
  exact (congrArg ((cocontinuousFunctors.{w} (uliftFunctor.{0}.obj Z) D).ι ≫ ·)
    (pre_comp_evalAt (uliftFunctor.{0}.map L₀) (ULift.up (j.app _ x₀)))) ▸ h

variable {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}} {D : SSet.{w + 1}} [Quasicategory D]

/-- **The universal property of spectra for stable infinity-categories with small colimits.** -/
theorem isEquivalence_evalAt_spectra_of_isCocomplete (hL : IsLeftAdjoint L omegaInfinity.{w})
    (hD : IsCocomplete.{w} D) (hDs : IsStableCategory D) :
    IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} D).ι ≫
      evalAt D (L.app (op ⦋0⦌) kanComplexNerve.point.{w})) := by
  obtain ⟨_, hS⟩ := exists_isPresentable_spectra.{w}
  obtain ⟨Z, _, z, hZ, hZs, h⟩ := exists_isEquivalence_evalAt_of_isCocomplete.{w}
  exact isEquivalence_evalAt_of_isEquivalence_evalAt (h Z hZ.1 hZs)
    (h spectra.{w} hS.1 isStableCategory_spectra)
    (isEquivalence_evalAt_spectra hL spectra.{w} hS isStableCategory_spectra)
    (isEquivalence_evalAt_spectra hL Z hZ hZs) (h D hD hDs)

/-- **Spectra act on every stable infinity-category with small colimits.** -/
theorem exists_isUnitConstraint_of_isCocomplete (hL : IsLeftAdjoint L omegaInfinity.{w})
    (hD : IsCocomplete.{w} D) (hDs : IsStableCategory D) :
    ∃ (a : spectra.{w} ⊗ D ⟶ D) (η : D ⊗ Δ[1] ⟶ D),
      PreservesColimitsInEachVariable.{w} a ∧
        IsUnitConstraint (L.app (op ⦋0⦌) kanComplexNerve.point.{w}) a η := by
  have : Quasicategory spectra.{w} := quasicategory_spectra
  have h := isEquivalence_evalAt_spectra_of_isCocomplete hL hD hDs
  have hcol : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K D :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hD hK
  obtain ⟨a, ha, e⟩ := exists_evaluationExtension h (𝟙 D)
  obtain ⟨k, hk⟩ : ∃ k : D ⟶ (cocontinuousFunctors.{w} spectra.{w} D : SSet.{w + 1}),
      k ≫ (cocontinuousFunctors.{w} spectra.{w} D).ι = curry a :=
    ⟨Subcomplex.lift (curry a) (range_le_fullSubcomplex (P := cocontinuousMaps.{w} _ D) _
      fun c => by
        change PreservesSmallColimits.{w} (homOfVertex _)
        rw [homOfVertex_app_eq, uncurry_curry]
        exact ha c), Subcomplex.lift_ι _ _⟩
  have hke : IsEquivalence k := h.of_comp_right <|
    (isEquivalence_of_isIso (𝟙 D)).of_areNaturallyEquivalent <| by
      rw [reassoc_of% hk, comp_evalAt, uncurry_curry]
      exact e.symm
  have hc : PreservesSmallColimits.{w} (curry a) := hk ▸
    (preservesSmallColimits_fullSubcomplex_lift_iff
      (fun K hK => hasColimitsOfShape_functors (hcol K hK)) (cocontinuousMaps.{w} spectra.{w} D)
      (cocontinuousMaps_closed hcol) k).1 (IsEquivalence.preservesSmallColimits hke)
  obtain ⟨η, η₀, η₁, hη⟩ := e
  refine ⟨a, η, ⟨ha, fun m => ?_⟩, η₀, η₁, hη⟩
  have := (preservesSmallColimits_into_functors_iff hcol (curry a)).1 hc m
  rwa [comp_evalAt, uncurry_curry] at this

end FurtherNotions
