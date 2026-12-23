import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.PerfectRestriction
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Proofs.KernelFunctors
import Canon.Models.FurtherTheorems.PerfectStacks.TransformExistence

/-!
# Integral transforms of perfect complexes

Let `X` be a smooth and proper perfect stack and `X'` a perfect stack, with their maps `f` and `g`
to the point.  The integral transform of perfect complexes is the transform of all sheaves,
restricted to the perfect complexes on the product and to those on `X`.  It is therefore fully
faithful, and each exact linear functor is the transform of a perfect complex.

## Main results

* `FurtherTheorems.PerfectStacks.isDualisable_transform`: the transform of a perfect complex takes
  perfect complexes to perfect complexes.
* `FurtherTheorems.PerfectStacks.isEquivalence_of_isPerfectTransform`: the transform of perfect
  complexes is an equivalence.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack FurtherTheorems.IntegralTransforms
open FurtherTheory.SimplicialModules
open FurtherTheory.IntegralTransform (underlyingFunctor underlyingFunctor_ι)
open scoped Cardinal

namespace FurtherTheorems.PerfectStacks

/-- The underlying functor of a family of linear functors, at an object. -/
theorem underlyingFunctor_app {A M N K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : N ⟶ A}
    (Φ : K ⟶ cocontinuousLinearFunctors.{w} p r s) (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
    (x : K _⦋0⦌) : (underlyingFunctor Φ).app (op ⦋0⦌) (m, x) =
      (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m).app _ (Φ.app _ x) := by
  refine Subtype.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) (m, x)) (underlyingFunctor_ι Φ)).trans ?_)
  refine Eq.trans ?_ (congrArg (fun φ => φ.app _ (Φ.app _ x))
    (linearFunctorsUnderlying_evalAt_ι (p := p) (r := r) (s := s)
      (P := fun F => ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying)
        m)).symm
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (m.1, x))
    (MonoidalClosed.uncurry_eq (Φ ≫ Subcomplex.ι _))).trans ?_
  exact congrArg (((ihom.ev M).app N).app (op ⦋0⦌)) (a₁ := (m.1, (Φ.app _ x).1))
    (a₂ := ((SSet.const m.1 : (ihom M).obj N ⟶ M).app _ (Φ.app _ x).1, (Φ.app _ x).1))
    (Prod.ext (InfinityCat.const_app_vertex _ _).symm rfl)

variable {k : Type u} [CommRing k] {X X' : Prestack k} {f : X ⟶ point k} {g : X' ⟶ point k}

/-- On a perfect stack the perfect complexes are the compact sheaves. -/
theorem exists_fibreMap_perfInclusion_iff {Y : Prestack k} (hY : IsPerfectQC Y)
    (E : (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) _⦋0⦌) :
    (∃ K, (fibreMap (perfInclusion Y) (perfInclusion_proj Y) (NDelta.corolla 1)).app _ K = E) ↔
      SSet.IsCardinalCompact.{u} ℵ₀ E := by
  have := hY.compact.1.1
  have := quasicategory_qc Y
  refine Iff.trans ?_ (((hY.compact.2 _).symm).trans
    ((isEquivalence_associativeUnderlying_qc Y).isCardinalCompact_iff _ E))
  refine Iff.trans ?_ (mem_perfTensor_iff.symm.trans exists_perfInclusion_iff.symm).symm
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨K.1, rfl⟩
  · rintro ⟨K, hK⟩
    refine ⟨⟨K, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, Subtype.ext hK⟩
    exact (congrArg (fun φ => φ.app _ K) (perfInclusion_proj Y)).symm.trans
      ((congrArg _ hK).trans ((vertex_mem_fibre_iff _ _ _).1 E.2))

/-- Each exact linear functor of perfect complexes is a linear functor that preserves finite
colimits. -/
theorem exists_eq_of_perfFunctors (F : (perfFunctors f g : SSet.{u + 1}) _⦋0⦌) :
    ∃ (F₀ : perfModule f ⟶ perfModule g) (hF : IsLinearFunctor
      (associativeMonoidal (perfProj (point k))) (perfActing f) (perfActing g) F₀),
      SSet.IsRightExact hF.underlying ∧ F.1 = homVertexEquiv _ _ F₀ := by
  obtain ⟨hl, hl', hf⟩ := linearFunctorsOn_vertex
    (P := fun F => ∃ h : IsLinearFunctor (associativeMonoidal (perfProj (point k)))
      (perfActing f) (perfActing g) F, ∀ L ∈ ({K | K.Finite} : Set SSet.{u + 1}),
        ∀ (p : L ⟶ perfUnderlying f) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
          MapsToColimit h.underlying c) F
  exact ⟨_, hl, fun L hL p c => hf L hL p c, ((homVertexEquiv _ _).apply_symm_apply F.1).symm⟩

/-- An isomorphism over a base gives isomorphisms of the fibres. -/
theorem isIso_fibreMap_of_isIso {M N B : SSet.{u}} {f : M ⟶ N} [IsIso f] {q : N ⟶ B} {q' : M ⟶ B}
    (h : f ≫ q = q') (b : B _⦋0⦌) : IsIso (fibreMap f h b) := by
  have h' : inv f ≫ q' = q := by rw [← h, IsIso.inv_hom_id_assoc]
  have e₁ : fibreMap f h b ≫ (fibre q b).ι = (fibre q' b).ι ≫ f := Subcomplex.lift_ι _ _
  have e₂ : fibreMap (inv f) h' b ≫ (fibre q' b).ι = (fibre q b).ι ≫ inv f := Subcomplex.lift_ι _ _
  refine ⟨fibreMap (inv f) h' b, (cancel_mono (fibre q' b).ι).1 ?_,
    (cancel_mono (fibre q b).ι).1 ?_⟩
  · rw [Category.assoc, e₂, reassoc_of% e₁, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, e₁, reassoc_of% e₂, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- An exact linear functor of perfect complexes, as a functor from the perfect part of the sheaves
on `X` to the sheaves on `X'`, preserves finite colimits and has compact values. -/
theorem preservesColimits_transported (hX' : IsPerfectQC X') {S : perfModule f ⟶ qcModule f}
    (hS : IsModuleInclusion f S) {R : perfModule g ⟶ qcModule g} (hR : IsModuleInclusion g R)
    {θ : perfModule f ≅ (InfinityCat.fullSubcomplex (qcModule f) (Set.range (S.app (op ⦋0⦌))) :
      SSet.{u + 1})} (hθ : θ.hom ≫ Subcomplex.ι _ = S) {F : perfModule f ⟶ perfModule g}
    {hF : IsLinearFunctor (associativeMonoidal (perfProj (point k))) (perfActing f)
      (perfActing g) F} (hFf : SSet.IsRightExact hF.underlying)
    (hK : IsLinearFunctor (associativeMonoidal (qcProj (point k)))
      ((InfinityCat.fullSubcomplex (qcModule f) _).ι ≫ qcActing f) (qcActing g) (θ.inv ≫ F ≫ R)) :
    (∀ L : SSet.{u + 1}, L.Finite → PreservesColimitsOfShape L hK.underlying) ∧
      ∀ m, SSet.IsCardinalCompact.{u} ℵ₀ (hK.underlying.app _ m) := by
  have hp : θ.inv ≫ perfActing f ≫ associativeMonoidal (perfProj (point k)) =
      ((InfinityCat.fullSubcomplex (qcModule f) _).ι ≫ qcActing f) ≫
        associativeMonoidal (qcProj (point k)) := by
    rw [Iso.inv_comp_eq, ← isModuleInclusion_proj hS, Category.assoc, reassoc_of% hθ]
  let θ₀ := fibreMap θ.inv hp (NDelta.pt fun _ => ⦋0⦌)
  have := isIso_fibreMap_of_isIso hp (NDelta.pt fun _ => ⦋0⦌)
  have e : hK.underlying = θ₀ ≫ hF.underlying ≫ underlyingInclusion hR := by
    have h₀ : θ₀ ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ θ.inv := Subcomplex.lift_ι _ _
    have h₁ : hK.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ θ.inv ≫ F ≫ R := rfl
    have h₂ : hF.underlying ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ F := rfl
    rw [← cancel_mono (Subcomplex.ι _), h₁, Category.assoc, Category.assoc, underlyingInclusion_ι,
      reassoc_of% h₂, reassoc_of% h₀]
  rw [e]
  refine ⟨fun L hL h x hh => ?_, fun m => ?_⟩
  · have := (isEquivalence_qcSheaf f).1
    have := (isEquivalence_qcSheaf g).1
    have := quasicategory_of_isFullInclusion (isFullInclusion_underlyingInclusion hS)
    have := quasicategory_of_isFullInclusion (isFullInclusion_underlyingInclusion hR)
    have := quasicategory_of_iso (asIso θ₀).symm
    have h₁ := (isRightExact_iff_isColimitCocone θ₀).1
      (fun K _ p c hc => SSet.mapsToColimit_of_isIso θ₀ hc) L h x hh
    have h₂ := (isRightExact_iff_isColimitCocone _).1 hFf L _ _ h₁
    exact (isRightExact_iff_isColimitCocone _).1 (isRightExact_underlyingInclusion hR) L _ _ h₂
  · exact (exists_module_app_iff_isCardinalCompact (isMonoidalFunctor_qcMonoidalPullback
      (isCoCartesianFamily_simplicialModuleFamilyProj k) g)
        (perfMonoidalPullback_inclusion _) hR.1 hR.2 hX' _).1
          ⟨(hF.underlying.app _ (θ₀.app _ m)).1, rfl⟩

section Restriction

variable (hX : IsDerivedStack X.obj ∧ IsPerfectQC X ∧ IsSmoothProper X) (hX' : IsPerfectQC X')

include hX hX'

/-- The product of perfect stacks is perfect. -/
theorem isPerfectQC_product : IsPerfectQC (fibreProduct f g) :=
  isPerfectQC_fibreProduct hX.2.1 (FurtherTheory.isPerfectQC_point k) hX' _ _

set_option maxHeartbeats 1000000 in
-- The types of the modules of sheaves are large, and unifying them takes long.
/-- The integral transform of a perfect complex has perfect values at perfect complexes. -/
theorem isDualisable_transform {S : perfModule f ⟶ qcModule f} (hS : IsModuleInclusion f S)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (cocontinuousLinearFunctors.{u}
      (associativeMonoidal (qcProj (point k))) (qcActing f) (qcActing g) : SSet.{u + 1})}
    (hΦ : InfinityCat.IsEquivalence Φ) (m : (perfUnderlying f) _⦋0⦌) (K) :
    IsDualisable (qcProj X') ((underlyingFunctor Φ ≫ qcSheaf g).app (op ⦋0⦌)
      ((underlyingInclusion hS).app _ m, (perfKernels f g).app _ K)) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hg := isMonoidalFunctor_qcMonoidalPullback hq f
  have hr := (hg.isLeftTensored_module (isDeltaMonoidal_qc _)
    (isDeltaMonoidal_qc X)).isCoCartesianFibration
  have := quasicategory_nDelta_one.{u + 1}
  have := hr.1
  have := quasicategory_of_innerFibration (qcActing f ≫ associativeMonoidal (qcProj (point k)))
  have h := (restriction_of_isSmoothProper ⟨hX.1, hX.2.1⟩ hX.2.2 hX' hS hr
    (isPushforwardClosed_range_module hg (perfMonoidalPullback_inclusion _) hS.1 hS.2)).1
    (Φ.app _ ((perfKernels f g).app _ K)) ((underlyingInclusion hS).app _ m)
    ((hΦ.isCardinalCompact_iff _ _).2 ((exists_fibreMap_perfInclusion_iff
      (isPerfectQC_product hX hX') _).1 ⟨K, rfl⟩)) ⟨m.1, rfl⟩
  rw [← underlyingFunctor_app] at h
  have := hX'.compact.1.1
  have := (isEquivalence_qcSheaf g).1
  exact (hX'.compact.2 _).1 (((isEquivalence_qcSheaf g).isCardinalCompact_iff _ _).2 h)

/-- **Perfect transforms are equivalences.** -/
theorem isEquivalence_of_isPerfectTransform {Φ Ψ} (hΨ : IsPerfectTransform f g Φ Ψ) :
    InfinityCat.IsEquivalence Ψ := by
  obtain ⟨⟨Φ₀, T, hΦ₀, hT, hΦ⟩, S, R, hS, hR, hres⟩ := hΨ
  have hpt := FurtherTheory.isPerfectQC_point k
  have hΦe := isEquivalence_of_restricted_kernelTransform
    (isPerfectMorphism_of_isPerfectQC hX.2.1 hpt f) hpt.1 hΦ₀ hT hΦ
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hg := isMonoidalFunctor_qcMonoidalPullback hq f
  have hr := (hg.isLeftTensored_module (isDeltaMonoidal_qc _)
    (isDeltaMonoidal_qc X)).isCoCartesianFibration
  have := quasicategory_nDelta_one.{u + 1}
  have := hr.1
  have hM := quasicategory_of_innerFibration (qcActing f ≫ associativeMonoidal (qcProj (point k)))
  have hP := isPushforwardClosed_range_module hg (perfMonoidalPullback_inclusion _) hS.1 hS.2
  obtain ⟨-, hρ, hsurj⟩ := restriction_of_isSmoothProper (g := g) ⟨hX.1, hX.2.1⟩ hX.2.2 hX' hS
    hr hP
  have hSi := (isFullInclusion_perfectPart (perfMonoidalPullback_inclusion _) hS.1 hS.2).1
  have hRi := (isFullInclusion_perfectPart (perfMonoidalPullback_inclusion _) hR.1 hR.2).1
  obtain ⟨θ, hθ⟩ := exists_iso_fullSubcomplex hSi (P := Set.range (S.app (op ⦋0⦌))) fun _ => Iff.rfl
  have hθk : θ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι ≫ qcActing f =
      perfActing f ≫ perfInclusion (point k) := by
    rw [reassoc_of% hθ, hS.1]
  obtain ⟨J, hJ, hJι⟩ := exists_transportedFunctors (perfInclusion_proj _) hRi hR.1
    (fun e he => (isCoCartesianEdge_moduleInclusion_iff hR e).2 he) hθk
    (fun F => ∃ h : IsLinearFunctor (associativeMonoidal (perfProj (point k)))
      (perfActing f) (perfActing g) F, ∀ L ∈ ({K | K.Finite} : Set SSet.{u + 1}),
        ∀ (p : L ⟶ perfUnderlying f) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
          MapsToColimit h.underlying c)
  have hΨJ : Ψ ≫ J = perfKernels f g ≫ Φ ≫
      partRestriction.{u} (M := ⟨_, hM⟩) (s := qcActing g) hr hP := by
    have hpre : (MonoidalClosed.pre S).app (qcModule g) ≫ (MonoidalClosed.pre θ.inv).app _ =
        (MonoidalClosed.pre (InfinityCat.fullSubcomplex _ _).ι).app (qcModule g) := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, (Iso.inv_comp_eq θ).2 hθ.symm]
    have h := congrArg (· ≫ (MonoidalClosed.pre θ.inv).app (qcModule g)) hres
    simp only [Category.assoc, hpre] at h
    exact (cancel_mono (Subcomplex.ι _)).1 ((Category.assoc _ _ _).trans
      ((congrArg (Ψ ≫ ·) hJι).trans h))
  have := hΦe.1
  have := hΦe.2.1
  have hker := isFullInclusion_fibreMap (isFullInclusion_perfInclusion _)
    (perfInclusion_proj (fibreProduct f g)) (NDelta.corolla 1)
  have := quasicategory_of_isFullInclusion hker
  have : Quasicategory (linearFunctorsOn (associativeMonoidal (qcProj (point k)))
    ((InfinityCat.fullSubcomplex (qcModule f) (Set.range (S.app (op ⦋0⦌)))).ι ≫ qcActing f)
      (qcActing g) (fun _ => True) : SSet.{u + 1}) :=
    have := ((isMonoidalFunctor_qcMonoidalPullback hq g).isLeftTensored_module
      (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc X')).innerFibration
    quasicategory_linearFunctorsOn (p := associativeMonoidal (qcProj (point k))) fun _ => True
  have : Quasicategory (perfFunctors f g : SSet.{u + 1}) := quasicategory_of_isFullInclusion hJ
  have hΨf : InfinityCat.IsFullyFaithful Ψ := by
    refine isFullyFaithful_of_comp_right (isFullyFaithful_of_isFullInclusion hJ) ?_
    rw [hΨJ]
    exact isFullyFaithful_comp_of_quasicategory (isFullyFaithful_of_isFullInclusion hker)
      (isFullyFaithful_comp_of_quasicategory hΦe.isFullyFaithful hρ)
  refine isEquivalence_of_isFullyFaithful_of_essSurj hΨf fun F => ?_
  obtain ⟨F₀, hF, hFf, hF₀⟩ := exists_eq_of_perfFunctors F
  have hK := isLinearFunctor_transported (perfInclusion_proj _) hR.1
    (fun e he => (isCoCartesianEdge_moduleInclusion_iff hR e).2 he) hθk hF
  obtain ⟨hKf, hKc⟩ := preservesColimits_transported hX' hS hR hθ hFf hK
  have hmem := hsurj hK hKf hKc
  have hJF : J.app _ F = linearVertex (R := fun _ => True) hK trivial :=
    Subtype.ext ((congrArg (fun φ => φ.app _ F) hJι).trans
      (congrArg (((ihom _).map R ≫ (MonoidalClosed.pre θ.inv).app _).app _) hF₀))
  obtain ⟨H, hH, ⟨j⟩⟩ := hmem
  obtain ⟨E, ⟨j'⟩⟩ := exists_app_iso_of_isEquivalence hΦe H
  have hE : SSet.IsCardinalCompact.{u} ℵ₀ E := (hΦe.isCardinalCompact_iff _ _).1
    (isCardinalCompact_of_retract ⟨j'.hom, j'.inv, j'.hom_inv_id⟩ hH)
  obtain ⟨K, rfl⟩ := (exists_fibreMap_perfInclusion_iff (isPerfectQC_product hX hX') E).2 hE
  obtain ⟨j''⟩ := nonempty_iso_app (partRestriction.{u} (M := ⟨_, hM⟩) (s := qcActing g) hr hP) j'
  have e := congrArg (fun φ => φ.app _ K) hΨJ
  obtain ⟨l⟩ := nonempty_iso_of_isFullInclusion hJ (x := Ψ.app _ K) (y := F)
    (eqToIso (congrArg hoObj e) ≪≫ j'' ≪≫ j ≪≫ eqToIso (congrArg hoObj hJF.symm))
  exact ⟨K, exists_isInvertibleEdge_of_iso l⟩

end Restriction

end FurtherTheorems.PerfectStacks
