import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LinearOutOfUnit
import Canon.Lemmas.FurtherTheory.IntegralTransform.Pushforward
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.EssentialImage
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.LinearFunctorsOfSheaves
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.PerfectPart
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.UnitEvaluation

/-!
# Linear functors of sheaves, restricted to perfect complexes

Let `X` be a smooth and proper perfect stack and `X'` a perfect stack.  The colimit-preserving
linear functors from sheaves on `X` to sheaves on `X'` are restricted to the perfect complexes on
`X`.  This is fully faithful, compact functors have perfect values, and each exact linear functor
on perfect complexes with perfect values is the restriction of a compact functor.

## Main results

* `FurtherTheorems.IntegralTransforms.restriction_of_isSmoothProper`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet Opposite InfinityCat DerivedGeometry
open DerivedGeometry.Prestack leftModuleOfFunctor FurtherTheorems.PerfectStacks
open FurtherTheory.SimplicialModules
open scoped Cardinal

namespace FurtherTheorems.IntegralTransforms

variable {k : Type u} [CommRing k] {X X' Y : Prestack k}

/-- Sheaves on a perfect stack are presentably tensored over sheaves on the point. -/
theorem isPresentablyLeftTensored_qcActing (hX : IsPerfectQC X) :
    IsPresentablyLeftTensored.{u} (associativeMonoidal (qcProj (point k)))
      (qcActing (toPoint X)) := by
  have := hX.compact.1.1
  have := quasicategory_qc X
  exact FurtherTheory.IntegralTransform.isPresentablyLeftTensored_module (isDeltaMonoidal_qc _)
    (isDeltaMonoidal_qc X) (isMonoidalFunctor_qcMonoidalPullback
      (isCoCartesianFamily_simplicialModuleFamilyProj k) _)
    ((isEquivalence_associativeUnderlying_qc X).isPresentable_iff.2 hX.compact.1.isPresentable)
    (preservesSmallColimits_kernelPullback _)
    fun T hT => preservesColimitsInEachVariable_associativeMonoidal_qc _ hT

/-- Linear functors out of sheaves on the point preserve small colimits. -/
theorem preservesSmallColimits_of_isLinearFunctor_point (hX' : IsPerfectQC X')
    {H : leftModuleOfFunctor (associativeMonoidal (qcProj (point k))) (𝟙 _) ⟶ qcModule (toPoint X')}
    (hH : IsLinearFunctor (associativeMonoidal (qcProj (point k))) (toAlgebra _ (𝟙 _))
      (qcActing (toPoint X')) H) : SSet.PreservesSmallColimits.{u} hH.underlying := by
  have := hX'.compact.1.1
  have := quasicategory_qc X'
  obtain ⟨T, hT⟩ := (isDeltaMonoidal_qc X').exists_isMonoidalProduct
  exact (isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (toPoint X')).preservesSmallColimits_underlying (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc X')
      (fun _ hK => ((isEquivalence_associativeUnderlying_qc X').isPresentable_iff.2
        hX'.compact.1.isPresentable).hasColimitsOfShape hK)
      (preservesSmallColimits_kernelPullback _) hT
      (preservesColimitsInEachVariable_associativeMonoidal_qc _ hT) hH

/-- **Linear functors on a smooth proper stack, restricted to perfect complexes.** -/
theorem restriction_of_isSmoothProper {f : X ⟶ point k} {g : X' ⟶ point k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hXs : IsSmoothProper X) (hX' : IsPerfectQC X')
    [hM : Quasicategory (qcModule f)] {S : perfModule f ⟶ qcModule f} (hS : IsModuleInclusion f S)
    (hr : IsCoCartesianFibration (qcActing f ≫ associativeMonoidal (qcProj (point k))))
    (hP : IsPushforwardClosed (qcActing f ≫ associativeMonoidal (qcProj (point k)))
      (Set.range (S.app (op ⦋0⦌)))) :
    (∀ (H : (cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj (point k))) (qcActing f)
        (qcActing g) : SSet.{u + 1}) _⦋0⦌) (m : (qcUnderlying f) _⦋0⦌),
        SSet.IsCardinalCompact.{u} ℵ₀ H → m.1 ∈ Set.range (S.app (op ⦋0⦌)) →
          SSet.IsCardinalCompact.{u} ℵ₀ ((cocontinuousLinearFunctorsUnderlying.{u} _ _ _ ≫
            SSet.evalAt (qcUnderlying g) m).app _ H)) ∧
      InfinityCat.IsFullyFaithful (partRestriction.{u} (M := ⟨_, hM⟩) (s := qcActing g) hr hP) ∧
      ∀ {K : (InfinityCat.fullSubcomplex (qcModule f) (Set.range (S.app (op ⦋0⦌))) : SSet.{u + 1}) ⟶
          qcModule g}
        (hK : IsLinearFunctor (associativeMonoidal (qcProj (point k)))
          ((InfinityCat.fullSubcomplex (qcModule f) _).ι ≫ qcActing f) (qcActing g) K),
        (∀ L : SSet.{u + 1}, L.Finite → PreservesColimitsOfShape L hK.underlying) →
        (∀ m, SSet.IsCardinalCompact.{u} ℵ₀ (hK.underlying.app _ m)) →
        linearVertex (R := fun _ => True) hK trivial ∈
          compactRestrictions.{u} (M := ⟨_, hM⟩) (qcActing g) hr hP := by
  obtain rfl : toPoint X = f := hom_ext_point _ _
  obtain rfl : toPoint X' = g := hom_ext_point _ _
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hp := isDeltaMonoidal_qc (point k)
  have hp' := isDeltaMonoidal_perf (point k)
  have hpt := FurtherTheory.isPerfectQC_point k
  have hm := isMonoidalFunctor_perfInclusion (point k)
  have hi := isFullInclusion_perfInclusion (point k)
  have hid := IsMonoidalFunctor.id (associativeMonoidal (qcProj (point k)))
  have hid' := IsMonoidalFunctor.id (associativeMonoidal (perfProj (point k)))
  have hg := fun Y : Prestack k => isMonoidalFunctor_qcMonoidalPullback hq (toPoint Y)
  have hg' := fun Y : Prestack k => isMonoidalFunctor_perfMonoidalPullback (toPoint Y)
  have hw' := fun Y : Prestack k => perfMonoidalPullback_inclusion (toPoint Y)
  have hw : 𝟙 _ ≫ perfInclusion (point k) = perfInclusion (point k) ≫ 𝟙 _ :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨S₀, h₁, h₂⟩ := FurtherTheory.exists_moduleMap hm hw
  have := quasicategory_nDelta_one.{u + 1}
  have hM₀ := hid.isLeftTensored_module hp hp
  have := hM₀.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration
    (toAlgebra (associativeMonoidal (qcProj (point k))) (𝟙 _) ≫ associativeMonoidal _)
  have hP₀ := isPushforwardClosed_range_module hid hw h₁ h₂
  obtain ⟨U, y, u₀, hU, hu⟩ := hp.exists_unit_underlying
  have hu₀ := isMonoidalUnit_of_isAssociatedFunctor hp hU hu
  have hu₀P := exists_app_eq_of_isMonoidalUnit hp hp' hm h₁ h₂ hP₀ hu₀
  obtain ⟨κ, F, G, adj, hl, hGc, hFd, hgen, hGd⟩ :=
    exists_free_generators_of_isSmoothProper hX.2 hXs hU hu
  have hd := fun {V : Prestack k} (hV : IsPerfectQC V) {f} hf => isCardinalCompact_iff_isDualisable
    (A := PerfectStacks.qcMonoidal (point k)) (C := PerfectStacks.qcMonoidal V) (g := f) hf
    hV.compact.2
  have hG : ∀ i, ∀ y ∈ Set.range (S.app (op ⦋0⦌)), (G i).hom.app _ y ∈ Set.range (S₀.app _) :=
    fun i y hy => app_mem_range_of_isCardinalCompact (hg X) (hw' X) hS.1 hS.2 hX.2 hpt hid hid' hw
      h₁ h₂ (hl i).2.1
      (fun m hm => (hd hpt hid _).2 (hGd i m ((hd hX.2 (hg X) _).1 hm))) hy
  have hPx : ∀ {V : Prestack k}, IsPerfectQC V → ∀ {R}, IsModuleInclusion (toPoint V) R →
      ∀ {x} (hx : IsLinearFunctor (associativeMonoidal (qcProj (point k))) (toAlgebra _ (𝟙 _))
        (qcActing (toPoint V)) x), SSet.IsCardinalCompact.{u} ℵ₀ (hx.underlying.app _ u₀) →
          ∀ a ∈ Set.range (S₀.app (op ⦋0⦌)), x.app _ a ∈ Set.range (R.app (op ⦋0⦌)) :=
    fun hV R hR x hx hc a ha => app_mem_range_of_isCardinalCompact hid hw h₁ h₂ hpt hV (hg _)
      (hg' _) (hw' _) hR.1 hR.2 hx (fun m hm => isCardinalCompact_value_of_unit hV hU hu hx hc hm)
      ha
  have hF : ∀ i, ∀ x ∈ Set.range (S₀.app (op ⦋0⦌)),
      (F i).hom.app _ x ∈ Set.range (S.app (op ⦋0⦌)) := fun i =>
    hPx hX.2 hS (hl i).1 ((hd hX.2 (hg X) _).2 (hFd i))
  have hlin : ∀ {V : Prestack k}, IsPerfectQC V → ∀ i (H : _ ⟶ qcModule (toPoint V)),
      IsLinearFunctor (associativeMonoidal (qcProj (point k))) (toAlgebra _ (𝟙 _)) (qcActing _) H →
      ∃ h : IsLinearFunctor (associativeMonoidal (qcProj (point k))) (qcActing (toPoint X))
        (qcActing _) ((G i).hom ≫ H), SSet.PreservesSmallColimits.{u} h.underlying :=
    fun hV i H hH => by
    refine ⟨(hl i).2.1.comp hH, ?_⟩
    rw [(hl i).2.1.underlying_comp hH]
    exact PresentableObj.preservesSmallColimits_comp (hGc i)
      (preservesSmallColimits_of_isLinearFunctor_point hV hH)
  have hMX := isPresentablyLeftTensored_qcActing hX.2
  have hMX' := isPresentablyLeftTensored_qcActing hX'
  have hev := fun V => isEquivalence_evalAt_of_isMonoidalUnit hp (isDeltaMonoidal_qc V) (hg V) hu₀
  have hcg : ∀ {V : Prestack k}, IsPerfectQC V →
      InfinityCat.IsCompactlyGenerated.{u} (qcUnderlying (toPoint V)) := fun {V} hV => by
    have h := isEquivalence_qcSheaf (toPoint V)
    have := h.1
    have := h.2.1
    exact ⟨h.1, (h.isPresentableRelativeTo_iff _).2 hV.compact.1.2⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : (tensoredUnderlying (associativeMonoidal (qcProj (point k)))
      ((InfinityCat.fullSubcomplex _ (Set.range (S₀.app (op ⦋0⦌)))).ι ≫ toAlgebra _ (𝟙 _)) :
        SSet.{u + 1}) _⦋0⦌, u₁.1.1 = u₀.1 :=
    ⟨⟨⟨u₀.1, (vertex_mem_fullSubcomplex_iff _).2 hu₀P⟩, (vertex_mem_fibre_iff _ _ _).2
      ((vertex_mem_fibre_iff _ _ _).1 u₀.2)⟩, rfl⟩
  have hev' := isEquivalence_evalAt_of_isFullInclusion hi hp hp' (isDeltaMonoidal_qc X') hm (hg X')
    h₁ h₂ (P₀ := Set.range (S₀.app (op ⦋0⦌))) (fun _ => Iff.rfl) hu₁ hu₀
  have hPr := isPresentable_linearFunctors hX.2 hX'
  have := hMX'.1.innerFibration
  have : Quasicategory (cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj (point k)))
      (qcActing (toPoint X)) (qcActing (toPoint X')) : SSet.{u + 1}) :=
    quasicategory_linearFunctorsOn fun H => ∃ h : IsLinearFunctor
      (associativeMonoidal (qcProj (point k))) (qcActing (toPoint X)) (qcActing (toPoint X')) H,
        SSet.PreservesSmallColimits.{u} h.underlying
  have hρ : InfinityCat.IsFullyFaithful
      (partRestriction.{u} (M := ⟨_, hM⟩) (s := qcActing (toPoint X')) hr hP) := isFullyFaithful_iff.2 fun x y =>
    isHomotopyEquivalence_mapSpaceMap_partRestriction hl hM₀.isCoCartesianFibration hMX.1 hMX' hP₀
      hP hF hG (hlin hX') hu₁ (hev X') hev' id
      (fun f hf => isInvertibleEdge_of_generating_values hMX.1 hMX'.1 hgen f hf) x y
  refine ⟨fun H m hH hm => isCardinalCompact_evalAt_of_isCardinalCompact hl hMX.1 hMX' hG (hev X')
    (hlin hX') (fun f hf => isInvertibleEdge_of_generating_values hMX.1 hMX'.1 hgen f hf) (hcg hX')
      hPr (fun hx hc a ha => isCardinalCompact_value_of_unit hX' hU hu hx hc
        ((exists_module_app_iff_isCardinalCompact hid hw h₁ h₂ hpt a).1 ha)) hH hm, hρ,
    fun {K} hK hKfin hKc => ?_⟩
  have := hPr.1
  have := isIdempotentComplete_linearFunctors hX.2 hX'
  obtain ⟨hidc, hidk⟩ := exists_isCardinalCompact_id_of_isSmoothProper hX hXs
  have hPc := exists_module_app_iff_isCardinalCompact (hg X) (hw' X) hS.1 hS.2 hX.2
  exact mem_compactRestrictions hl hM₀.isCoCartesianFibration hMX hMX' hP₀ hP hG hu₁
    (hev X) (hev X') hev' (hlin hX.2) (hlin hX')
    (fun f hf => isInvertibleEdge_of_generating_values hMX.1 hMX.1 hgen f hf) (hcg hX.2)
    (isPresentable_linearFunctors hX.2 hX.2) hPc
    (fun {H} hH hm a ha => app_mem_range_of_isCardinalCompact (hg X) (hw' X) hS.1 hS.2 hX.2 hX.2
      (hg X) (hg' X) (hw' X) hS.1 hS.2 hH (fun m h => (hPc _).1 (hm m ((hPc m).2 h))) ha)
    (fun hx hc => hPx hX.2 hS hx ((hPc _).1 hc)) hρ hidc hidk hK hKfin hKc

end FurtherTheorems.IntegralTransforms
