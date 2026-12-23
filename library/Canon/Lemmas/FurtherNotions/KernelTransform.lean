import Canon.DerivedGeometry.IntegralTransforms
import Canon.InfinityCat.InducedModuleMap
import Canon.Lemmas.FurtherTheory.ExternalProduct.SheafPullback
import Canon.Lemmas.FurtherTheory.IntegralTransform.Formula
import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorFamily
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.LinearTransform.Inverse

/-!
# Integral transforms with values in the sheaves on the second factor

An integral transform for `f : X ⟶ V` and `g : U ⟶ V` has values in the linear functors from sheaves
on `X` to sheaves on the path replacement of `g`.  Restriction to constant paths identifies the
latter with sheaves on `U`, linearly over sheaves on `V`.  Under this identification the transform
is `K ↦ (F ↦ q_* (p^* F ⊗ K))`, with `p` and `q` the projections of the fibre product to `X` and
`U`.

## Main results

* `FurtherNotions.KernelTransform.exists_moduleMap_isEquivalence`: sheaves on the path replacement are
  sheaves on `U`, linearly over sheaves on `V`.
* `FurtherNotions.KernelTransform.exists_isEquivalence_linearQC`: the identification of linear functors.
* `FurtherNotions.KernelTransform.exists_isPushforward_toPathReplacement`: pushforward to `U` by way of
  the path replacement.
* `FurtherNotions.KernelTransform.areNaturallyEquivalent_of_induced`: the formula over `U`.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.leftModuleOfFunctor
  DerivedGeometry DerivedGeometry.Prestack IntegralKernel
open FurtherTheory.IntegralTransform (marked marked_ι underlyingFunctor underlyingFunctor_ι
  areNaturallyEquivalent_formula)
open FurtherTheory (isDeltaMonoidal_qc quasicategory_qc)

namespace FurtherNotions.KernelTransform

section Modules

variable {A B B' M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}
  {q' : B' ⟶ NDelta.{u} 1} {g : A ⟶ B} {g' : A ⟶ B'} {v : B ⟶ B'} {r : M ⟶ A}
  {S : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g'}

/-- A map of modules that a monoidal functor induces sends marked objects to their images. -/
theorem comp_source (hS : IsInducedModuleMap q q' g g' v S) :
    S ≫ source q' g' = source q g ≫ v := by
  have := congrArg (· ≫ arrowEnd B' 0) hS.2
  simp only [Category.assoc, map_arrowEnd, arrow] at this
  simpa only [source, selfTensored.source, Category.assoc] using this

/-- If a monoidal functor induces an equivalence of modules, then following colimit-preserving
linear functors by it is an equivalence. -/
theorem exists_isEquivalence_postcomposition (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hq' : IsDeltaMonoidal 1 q') (hg : IsMonoidalFunctor p q g) (hg' : IsMonoidalFunctor p q' g')
    (hv : IsMonoidalFunctor q q' v) (hM : IsCoCartesianFibration (r ≫ p))
    (hS : IsInducedModuleMap q q' g g' v S) (hSe : InfinityCat.IsEquivalence S) :
    ∃ c : (cocontinuousLinearFunctors.{w} p r (toAlgebra q g) : SSet.{u}) ⟶
        cocontinuousLinearFunctors.{w} p r (toAlgebra q' g'),
      InfinityCat.IsEquivalence c ∧ c ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom M).map S := by
  have hl := FurtherTheory.isLinearFunctor_moduleMap hp.isCoCartesianFibration
    hq.isCoCartesianFibration hq'.isCoCartesianFibration hg hg' hv hS.1 (comp_source hS)
  have h := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hq hg
  have h' := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hq' hg'
  have := quasicategory_nDelta_one.{u}
  have := h.isCoCartesianFibration.1
  have := h'.isCoCartesianFibration.1
  have hu : InfinityCat.IsEquivalence hl.underlying :=
    (hSe.isEquivalenceOver h.isCoCartesianFibration h'.isCoCartesianFibration
      (by rw [reassoc_of% hS.1])).isEquivalence_fibreMap _
  obtain ⟨_, _, -⟩ := id hu
  exact ⟨cocontinuousPostcomposition hl hu.preservesSmallColimits,
    hl.isEquivalence_cocontinuousPostcomposition h h' hu hM hu.preservesSmallColimits, rfl⟩

/-- Following a family of linear functors by an induced map of modules is following their values by
the monoidal functor. -/
theorem underlyingFunctor_marked {K : SSet.{u}} (hg : g ≫ q = p) (hg' : g' ≫ q' = p)
    (hv : v ≫ q' = q) (hS : IsInducedModuleMap q q' g g' v S)
    {Φ : K ⟶ cocontinuousLinearFunctors.{w} p r (toAlgebra q g)}
    {Ψ : K ⟶ cocontinuousLinearFunctors.{w} p r (toAlgebra q' g')}
    (h : Ψ ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom M).map S) :
    underlyingFunctor Ψ ≫ marked hg' =
      (underlyingFunctor Φ ≫ marked hg) ≫ fibreMap v hv (NDelta.corolla 1) := by
  have hk : fibreMap v hv (NDelta.corolla 1) ≫ (deltaUnderlying 1 q').ι =
      (deltaUnderlying 1 q).ι ≫ v := Subcomplex.lift_ι _ _
  have hu : MonoidalClosed.uncurry (Ψ ≫ Subcomplex.ι _) =
      MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ S := by
    rw [h, ← Category.assoc, MonoidalClosed.uncurry_natural_right]
  rw [← cancel_mono (deltaUnderlying 1 q').ι]
  simp only [Category.assoc, marked_ι, hk]
  rw [reassoc_of% (marked_ι hg), reassoc_of% (underlyingFunctor_ι Ψ),
    reassoc_of% (underlyingFunctor_ι Φ), hu, Category.assoc, comp_source hS]

end Modules

variable {k : Type u} [CommRing k] {X U V : Prestack k} {f : X ⟶ V} {g : U ⟶ V}

/-- Pullback of sheaves is monoidal. -/
theorem isMonoidalFunctor_pullback (a : X ⟶ U) : IsMonoidalFunctor
    (associativeMonoidal (qcProj U)) (associativeMonoidal (qcProj X)) (qcMonoidalPullback a) :=
  isMonoidalFunctor_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k) a

/-- **The path replacement has the sheaves of `U`.**  Restriction to constant paths induces an
equivalence from sheaves on the path replacement of `g : U ⟶ V` to sheaves on `U`, as modules over
sheaves on `V`. -/
theorem exists_moduleMap_isEquivalence (g : U ⟶ V) :
    ∃ S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g),
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S ∧
        InfinityCat.IsEquivalence S := by
  have h : qcMonoidalPullback (pathReplacement.proj g) ≫
      qcMonoidalPullback (pathReplacement.incl g) = qcMonoidalPullback g := by
    rw [← qcMonoidalPullback_comp, pathReplacement.incl_proj]
  obtain ⟨S, hS⟩ := FurtherTheory.exists_moduleMap (φ := 𝟙 _)
    (isMonoidalFunctor_pullback (pathReplacement.incl g)) (h.trans (Category.id_comp _).symm)
  rw [Category.comp_id] at hS
  exact ⟨S, hS, FurtherTheory.isEquivalence_moduleMap (isDeltaMonoidal_qc V) (isDeltaMonoidal_qc _)
    (isDeltaMonoidal_qc U) (isMonoidalFunctor_pullback _) (isMonoidalFunctor_pullback _)
    (FurtherTheory.isEquivalence_associativeFunctor_incl g) h hS.1 hS.2⟩

/-- **The path replacement changes no linear functors.**  Following linear functors by the
equivalence of modules that restriction to constant paths induces is an equivalence. -/
theorem exists_isEquivalence_linearQC (f : X ⟶ V) (g : U ⟶ V) :
    ∃ (S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g))
      (c : (linearQC f (pathReplacement.proj g) : SSet.{u + 1}) ⟶ linearQC f g),
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S ∧
        InfinityCat.IsEquivalence S ∧ InfinityCat.IsEquivalence c ∧
        c ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map S := by
  obtain ⟨S, hS, hSe⟩ := exists_moduleMap_isEquivalence g
  obtain ⟨c, hc, hcS⟩ := exists_isEquivalence_postcomposition.{u} (isDeltaMonoidal_qc V)
    (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc U) (isMonoidalFunctor_pullback _)
    (isMonoidalFunctor_pullback g) (isMonoidalFunctor_pullback _)
    ((isMonoidalFunctor_pullback f).isCoCartesianFibration_module
      (isDeltaMonoidal_qc V).isCoCartesianFibration (isDeltaMonoidal_qc X).isCoCartesianFibration)
    hS hSe
  exact ⟨S, c, hS, hSe, hc, hcS⟩

variable {S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
      (qcMonoidalPullback (pathReplacement.proj g)) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g)}

/-- Pushforward to `U` is pushforward to the path replacement, restricted to constant paths. -/
theorem exists_isPushforward_toPathReplacement
    {R : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1})}
    (hR : IsPushforward (fibreProduct.snd f g) R) :
    ∃ G, IsPushforward (fibreProduct.toPathReplacement f g) G ∧
      AreNaturallyEquivalent (G ≫ kernelPullback (pathReplacement.incl g)) R := by
  obtain ⟨hP, hU, ⟨adj⟩⟩ := hR
  have hQ := quasicategory_qc (pathReplacement g)
  let t : (⟨_, hQ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩ :=
    ObjectProperty.homMk (kernelPullback (fibreProduct.toPathReplacement f g))
  let i : (⟨_, hQ⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hU⟩ :=
    ObjectProperty.homMk (kernelPullback (pathReplacement.incl g))
  obtain ⟨G, ⟨adj'⟩, hG⟩ := exists_rightAdjoint_square t adj (ΦC := i) (ΦD := 𝟙 _)
    (FurtherTheory.isEquivalence_sheafPullback_incl g) (isEquivalence_of_isIso (𝟙 _))
    (FurtherTheory.sheafPullback_toPathReplacement f g)
  exact ⟨G.hom, ⟨hP, hQ, ⟨adj'⟩⟩, hG⟩

/-- **The formula over `U`.**  Let `Φ` be an integral transform and `Ψ` the family of linear
functors from sheaves on `X` to sheaves on `U` that it gives by restriction to constant paths.  Then
`Ψ` sends `K` to the functor `F ↦ q_* (p^* F ⊗ K)`, naturally in `F` and `K`, where `p` and `q` are
the projections of the fibre product to `X` and `U`. -/
theorem areNaturallyEquivalent_of_induced
    (hS : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f (pathReplacement.proj g) : SSet.{u + 1})}
    (hΦ : IsKernelTransform f g Φ)
    {Ψ : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (linearQC f g : SSet.{u + 1})}
    (h : Ψ ≫ Subcomplex.ι _ = Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S)
    {T : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⊗
        (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj (fibreProduct f g))) T)
    {R : (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1})}
    (hR : IsPushforward (fibreProduct.snd f g) R) :
    AreNaturallyEquivalent (underlyingFunctor Ψ ≫ marked (qcMonoidalPullback_proj g))
      ((marked (qcMonoidalPullback_proj f) ≫ kernelPullback (fibreProduct.fst f g)) ▷ _ ≫
        T ≫ R) := by
  obtain ⟨G, ⟨hP, hQ, ⟨adj⟩⟩, hG⟩ := exists_isPushforward_toPathReplacement hR
  have hU := hR.2.1
  rw [underlyingFunctor_marked (qcMonoidalPullback_proj _) _ (qcMonoidalPullback_proj _) hS h]
  have key := areNaturallyEquivalent_formula hΦ hT (marked_ι (qcMonoidalPullback_proj f))
    (marked_ι (qcMonoidalPullback_proj (pathReplacement.proj g))) adj
  have key' := hG.comp_left ((marked (qcMonoidalPullback_proj f) ≫
    kernelPullback (fibreProduct.fst f g)) ▷ _ ≫ T)
  rw [Category.assoc, Category.assoc] at key'
  refine (key.comp_right (kernelPullback (pathReplacement.incl g))).trans ?_
  rw [Category.assoc, Category.assoc]
  exact key'

end FurtherNotions.KernelTransform
