import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.SourceAndBase
import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorExistence
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.Models.FurtherTheory.SimplicialModules.SheavesTensor

/-!
# Integral transforms over perfect stacks as composites of linear functors

An integral transform sends `K` to the functor `F ↦ q_* (p^* F ⊗ K)`, with `p` and `q` the
projections of a fibre product over `V` to `X` and `U`.  Over perfect stacks the two steps
`F ↦ p^* F ⊗ K` and `q_*` are each linear over sheaves on `V`, and the transform is their composite
as a family of linear functors.

## Main results

* `FurtherNotions.KernelTransform.areNaturallyEquivalent_comp_rightAdjoint`: an integral transform is
  tensoring followed by a linear right adjoint.
* `FurtherNotions.KernelTransform.exists_comp_pushforward`: integral transforms over perfect stacks.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory InfinityCat InfinityCat.leftModuleOfFunctor
  DerivedGeometry DerivedGeometry.Prestack IntegralKernel
open SSet hiding fibreMap
open FurtherTheory.IntegralTransform (marked marked_ι)
open FurtherTheory (isDeltaMonoidal_qc quasicategory_qc)

namespace FurtherNotions.KernelTransform

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- **Transforms as composites.**  If the functor that `hC` induces on infinity-categories tensored
over `A` has a right adjoint `R` among linear functors, the integral transform is the one of
`b ↦ hB b ⊗ K` followed by `R`. -/
theorem areNaturallyEquivalent_comp_rightAdjoint (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hg : IsMonoidalFunctor p qC g) (hhC : IsMonoidalFunctor qC qE hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) a)
    (hR : SSet.PreservesSmallColimits.{w} ha.2.1.underlying)
    (hF : ∃ (_ : Quasicategory (deltaUnderlying 1 qC : SSet.{u}))
      (_ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}))
      (G : (deltaUnderlying 1 qE : SSet.{u}) ⟶ deltaUnderlying 1 qC),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, ‹_›⟩) (D := ⟨_, ‹_›⟩)
        (ObjectProperty.homMk (fibreMap hC hhC.1 (NDelta.corolla 1)))
        (ObjectProperty.homMk G)))
    {T : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qE (g ≫ hC))}
    (hT : IsIntegralTransform p qB f (g ≫ hC) hB (𝟙 E) (Category.id_comp _) T)
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    (hΦ : IsIntegralTransform p qB f g hB hC hhC.1 Φ) :
    AreNaturallyEquivalent Φ
      (T ≫ cocontinuousPostcomposition (r := toAlgebra qB f) ha.2.1 hR) := by
  have key : ∀ {c : C ⟶ E} (h : c ≫ qE = qC) (Ψ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)), c = hC →
      IsIntegralTransform p qB f g hB c h Ψ → AreNaturallyEquivalent Φ Ψ := by
    rintro c h Ψ rfl hΨ
    exact hΦ.areNaturallyEquivalent hp hqB hqC hqE hΨ
  refine key ((congrArg (· ≫ qE) (Category.comp_id hC)).trans hhC.1) _ (Category.comp_id hC)
    (isIntegralTransform_comp hp hqC hqE hqE hg hhC hφa a.ι₀_counit a.ι₁_counit ha.2.2.2.1
      (IsLinearAdjunction.isRightAdjointValue hp hqC hqE hg hhC hφa ha) _ ?_ hT
      (Category.assoc _ _ _))
  have e : fibreMap (hC ≫ 𝟙 E) ((congrArg (· ≫ qE) (Category.comp_id hC)).trans hhC.1)
      (NDelta.corolla.{u} 1) = fibreMap hC hhC.1 (NDelta.corolla 1) :=
    (cancel_mono (fibre qE (NDelta.corolla.{u} 1)).ι).1
      (congrArg ((fibre qC (NDelta.corolla.{u} 1)).ι ≫ ·) (Category.comp_id hC))
  rw [e]
  exact hF

/-- A linear functor that is induced by `hC` sends marked objects to their images. -/
theorem underlying_marked {g' : A ⟶ E} (hg : g ≫ qC = p) (hg' : g' ≫ qE = p) (h : hC ≫ qE = qC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE g'}
    (hφ : IsInducedModuleMap qC qE g g' hC φ)
    (hl : IsLinearFunctor p (toAlgebra qC g) (toAlgebra qE g') φ) :
    hl.underlying ≫ marked hg' = marked hg ≫ fibreMap hC h (NDelta.corolla 1) := by
  have h₁ : hl.underlying ≫ (tensoredUnderlying p (toAlgebra qE g')).ι =
      (tensoredUnderlying p (toAlgebra qC g)).ι ≫ φ := by
    rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  have h₂ : fibreMap hC h (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι =
      (deltaUnderlying 1 qC).ι ≫ hC := Subcomplex.lift_ι _ _
  rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, marked_ι, reassoc_of% h₁,
    comp_source hφ, Category.assoc, h₂, reassoc_of% (marked_ι hg)]

/-- A linear right adjoint of a linear functor that is induced by `hC` is a right adjoint of `hC` on
marked objects. -/
theorem areNaturallyEquivalent_rightAdjoint_marked (hp : IsDeltaMonoidal 1 p)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) {g' : A ⟶ E}
    (hg : g ≫ qC = p) (hg' : g' ≫ qE = p) (h : hC ≫ qE = qC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE g'}
    (hφ : IsInducedModuleMap qC qE g g' hC φ)
    {hM : Quasicategory (leftModuleOfFunctor qC g)} {hN : Quasicategory (leftModuleOfFunctor qE g')}
    {R : leftModuleOfFunctor qE g' ⟶ leftModuleOfFunctor qC g}
    {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g) (toAlgebra qE g') a)
    {hC₀ : Quasicategory (deltaUnderlying 1 qC : SSet.{u})}
    {hE₀ : Quasicategory (deltaUnderlying 1 qE : SSet.{u})}
    {G : (⟨_, hE₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1)) :
      (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩) G) :
    AreNaturallyEquivalent (ha.2.1.underlying ≫ marked hg) (marked hg' ≫ G.hom) := by
  have eC := FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp hqC hg
  have eE := FurtherTheory.ModuleAlong.isEquivalence_fibreSource_zero hp hqE hg'
  have hC₁ := eC.1
  have hE₁ := eE.1
  obtain ⟨adj₀⟩ := ha.nonempty_underlyingAdjunction (hM := hC₁) (hN := hE₁)
  let mC : (⟨_, hC₁⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩ := ObjectProperty.homMk (marked hg)
  let mE : (⟨_, hE₁⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩ := ObjectProperty.homMk (marked hg')
  obtain ⟨G', ⟨adj'⟩, hG'⟩ := exists_rightAdjoint_square (ObjectProperty.homMk ha.1.underlying) adj
    (ΦC := mC) (ΦD := mE) eC eE (by
      refine (congrArg (AreNaturallyEquivalent · _) (underlying_marked hg hg' h hφ ha.1)).mpr ?_
      exact areNaturallyEquivalent_refl _)
  exact ((adj₀.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)).comp_right
    (marked hg)).trans hG'

variable {k : Type u} [CommRing k] {X U V : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
      (qcMonoidalPullback (pathReplacement.proj g)) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g)}

/-- The form of `exists_comp_pushforward` in which sheaves on the fibre product are a module over
sheaves on `V` along a map `w` equal to pullback by way of the path replacement. -/
theorem exists_comp_pushforward_of_eq (hX : IsPerfectQC X) (hV : IsPerfectQC V) (hU : IsPerfectQC U)
    (hS : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})}
    (hΦ : IsKernelTransform f g Φ)
    {Ψ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f g : SSet.{u + 1})}
    (h : Ψ ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S)
    {w : associativeMonoidalTotal (qcProj V) ⟶ associativeMonoidalTotal (qcProj (fibreProduct f g))}
    (hw : qcMonoidalPullback (pathReplacement.proj g) ≫
      qcMonoidalPullback (fibreProduct.toPathReplacement f g) = w)
    (hw' : w ≫ associativeMonoidal (qcProj (fibreProduct f g)) = associativeMonoidal (qcProj V)) :
    ∃ (T : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
        (cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj V))
          (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
          (toAlgebra (associativeMonoidal (qcProj (fibreProduct f g))) w) : SSet.{u + 1}))
      (N : leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f g))) w ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g))
      (hN : IsLinearFunctor (associativeMonoidal (qcProj V))
        (toAlgebra (associativeMonoidal (qcProj (fibreProduct f g))) w)
        (toAlgebra (associativeMonoidal (qcProj U)) (qcMonoidalPullback g)) N)
      (hNc : SSet.PreservesSmallColimits.{u} hN.underlying),
      IsIntegralTransform _ _ (qcMonoidalPullback f) w (qcMonoidalPullback (fibreProduct.fst f g))
        (𝟙 _) (Category.id_comp _) T ∧
      (∀ R, IsPushforward (fibreProduct.snd f g) R →
        AreNaturallyEquivalent (hN.underlying ≫ marked (qcMonoidalPullback_proj g))
          (marked hw' ≫ R)) ∧
      AreNaturallyEquivalent Ψ (T ≫ cocontinuousPostcomposition hN hNc) := by
  subst hw
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hP := isPerfectQC_fibreProduct hX hV hU f g
  have hR := isPerfectQC_pathReplacement_of_perfect hU hV g
  have := quasicategory_qc (fibreProduct f g)
  have := quasicategory_qc (pathReplacement g)
  have := quasicategory_qc U
  obtain ⟨G, ⟨adj⟩, hG⟩ :=
    exists_rightAdjoint_kernelPullback (fibreProduct.toPathReplacement f g) hP hR
  obtain ⟨φ, hφa, hM, hN, R, a, ha, hRc, -⟩ := exists_moduleMap_rightAdjoint_of_dualisables
    (A := qcMonoidal hq V) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g)) hV.compact.1 (fun x hx => (hV.compact.2 x).1 hx)
    (isPresentablySymmetricMonoidal_qc hq hmod hR.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hP.compact.1)
    (isMonoidalFunctor_pullback (pathReplacement.proj g))
    (isMonoidalFunctor_pullback _) (preservesSmallColimits_qcMonoidalPullback_of_commRing _) adj hG
  have hfg : qcMonoidalPullback f ≫ qcMonoidalPullback (fibreProduct.fst f g) =
      qcMonoidalPullback (pathReplacement.proj g) ≫
        qcMonoidalPullback (fibreProduct.toPathReplacement f g) := hΦ.2.2.2.2.1
  obtain ⟨T, hT⟩ := FurtherTheory.IntegralTransform.exists_isIntegralTransform_id.{u}
    (isDeltaMonoidal_qc V) (isDeltaMonoidal_qc X) (isDeltaMonoidal_qc (fibreProduct f g))
    (isMonoidalFunctor_pullback f) (isMonoidalFunctor_pullback (fibreProduct.fst f g)) hfg rfl
    (Category.id_comp _) fun P hP K => PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_qcMonoidalPullback_of_commRing _)
      ((FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_associativeMonoidal_qc _
        hP).1 K)
  have key := areNaturallyEquivalent_comp_rightAdjoint (isDeltaMonoidal_qc V)
    (isDeltaMonoidal_qc X) (isDeltaMonoidal_qc (pathReplacement g))
    (isDeltaMonoidal_qc (fibreProduct f g)) (isMonoidalFunctor_pullback (pathReplacement.proj g))
    (isMonoidalFunctor_pullback (fibreProduct.toPathReplacement f g)) hφa ha hRc
    ⟨_, _, G.hom, ⟨adj⟩⟩ hT hΦ
  have hl : IsLinearFunctor (associativeMonoidal (qcProj V))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g)))
      (toAlgebra (associativeMonoidal (qcProj U)) (qcMonoidalPullback g)) S :=
    FurtherTheory.isLinearFunctor_moduleMap (isDeltaMonoidal_qc V).isCoCartesianFibration
      (isDeltaMonoidal_qc _).isCoCartesianFibration (isDeltaMonoidal_qc U).isCoCartesianFibration
      (isMonoidalFunctor_pullback _) (isMonoidalFunctor_pullback g)
      (isMonoidalFunctor_pullback (pathReplacement.incl g)) hS.1 (comp_source hS)
  have hlc : SSet.PreservesSmallColimits.{u} hl.underlying :=
    hS.preservesSmallColimits_underlying (isDeltaMonoidal_qc V) (isDeltaMonoidal_qc _)
      (isDeltaMonoidal_qc U) (isMonoidalFunctor_pullback _) (isMonoidalFunctor_pullback _)
      (by rw [← qcMonoidalPullback_comp, pathReplacement.incl_proj]) hl
      (preservesSmallColimits_qcMonoidalPullback_of_commRing _)
  obtain ⟨hN, hNc⟩ := exists_preservesSmallColimits_comp ha.2.1 hRc ⟨hl, hlc⟩
  refine ⟨T, R ≫ S, hN, hNc, hT, fun R' hR' => ?_, ?_⟩
  · obtain ⟨G', ⟨_, _, ⟨adj'⟩⟩, hG'⟩ := exists_isPushforward_toPathReplacement hR'
    have e₁ : hN.underlying ≫ marked (qcMonoidalPullback_proj g) =
        (ha.2.1.underlying ≫ marked (qcMonoidalPullback_proj (pathReplacement.proj g))) ≫
          kernelPullback (pathReplacement.incl g) := by
      rw [Category.assoc, kernelPullback, ← underlying_marked _ (qcMonoidalPullback_proj g) _ hS hl,
        ← Category.assoc, ← ha.2.1.underlying_comp hl]
    have e₂ := areNaturallyEquivalent_rightAdjoint_marked (isDeltaMonoidal_qc V)
      (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc _)
      (qcMonoidalPullback_proj (pathReplacement.proj g)) hw'
      (qcMonoidalPullback_proj (fibreProduct.toPathReplacement f g)) ⟨ha.1.1, hφa⟩ ha adj'
    rw [e₁]
    refine (e₂.comp_right _).trans ?_
    rw [Category.assoc]
    exact hG'.comp_left _
  · let r := toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)
    let L := cocontinuousPostcomposition.{u} (r := r) ha.2.1 hRc
    let c := cocontinuousPostcomposition.{u} (r := r) hl hlc
    have hL : L ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map R := rfl
    have hc : c ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map S := rfl
    have hLc : cocontinuousPostcomposition.{u} (r := r) hN hNc ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ (ihom _).map (R ≫ S) := rfl
    have hΨ : Ψ = Φ ≫ c :=
      (cancel_mono (Subcomplex.ι _)).1 (h.trans (Category.assoc _ _ _).symm)
    have e : (T ≫ L) ≫ c = T ≫ cocontinuousPostcomposition (r := r) hN hNc := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, Category.assoc, hc, hLc,
        reassoc_of% hL, Functor.map_comp]
    exact (congrArg₂ AreNaturallyEquivalent hΨ e.symm).mpr (key.comp_right c)

/-- **Integral transforms over perfect stacks.**  Let `Φ` be an integral transform and `Ψ` the
family of linear functors from sheaves on `X` to sheaves on `U` that it gives by restriction to
constant paths.  Then `Ψ` is the family of linear functors `F ↦ p^* F ⊗ K` followed by a linear
functor `N`, whose underlying functor is pushforward along `q`.  Here `p` and `q` are the
projections of the fibre product to `X` and `U`, and sheaves on the fibre product are a module over
sheaves on `V` by pullback along `p` and `f`. -/
theorem exists_comp_pushforward (hX : IsPerfectQC X) (hV : IsPerfectQC V) (hU : IsPerfectQC U)
    (hS : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})}
    (hΦ : IsKernelTransform f g Φ)
    {Ψ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f g : SSet.{u + 1})}
    (h : Ψ ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S) :
    ∃ (T : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
        (linearQC f (fibreProduct.fst f g ≫ f) : SSet.{u + 1}))
      (N : leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f g)))
          (qcMonoidalPullback (fibreProduct.fst f g ≫ f)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g))
      (hN : IsLinearFunctor (associativeMonoidal (qcProj V))
        (toAlgebra (associativeMonoidal (qcProj (fibreProduct f g)))
          (qcMonoidalPullback (fibreProduct.fst f g ≫ f)))
        (toAlgebra (associativeMonoidal (qcProj U)) (qcMonoidalPullback g)) N)
      (hNc : SSet.PreservesSmallColimits.{u} hN.underlying),
      IsIntegralTransform _ _ (qcMonoidalPullback f)
        (qcMonoidalPullback (fibreProduct.fst f g ≫ f))
        (qcMonoidalPullback (fibreProduct.fst f g)) (𝟙 _) (Category.id_comp _) T ∧
      (∀ R, IsPushforward (fibreProduct.snd f g) R →
        AreNaturallyEquivalent (hN.underlying ≫ marked (qcMonoidalPullback_proj g))
          (marked (qcMonoidalPullback_proj (fibreProduct.fst f g ≫ f)) ≫ R)) ∧
      AreNaturallyEquivalent Ψ (T ≫ cocontinuousPostcomposition hN hNc) :=
  exists_comp_pushforward_of_eq hX hV hU hS hΦ h
    ((qcMonoidalPullback_comp _ _).symm.trans
      (congrArg qcMonoidalPullback (fibreProduct.toPathReplacement_proj f g))) _

end FurtherNotions.KernelTransform
