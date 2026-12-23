import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryFactorisation

/-!
# Integral transforms are determined over the points of the target

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes are perfect stacks, and let `g : X' ⟶ Y` be any map.  If the integral transforms for `f` and
the slices of `X'` under its points are equivalences, that for `f` and `g` is conservative.  It is
an equivalence if moreover functors linear over sheaves on `Y` have universal arrows to functors
linear over sheaves on `X`, and these pull back to universal arrows.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.isConservative_of_isKernelTransform`
* `FurtherTheorems.PerfectTransforms.isEquivalence_of_isUniversalArrow_pullback`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

/-- What follows an equivalence in a conservative functor is conservative. -/
theorem isConservative_of_isEquivalence_comp {A B L : SSet.{u}} [Quasicategory L] {T : A ⟶ B}
    (hT : InfinityCat.IsEquivalence T) {K : B ⟶ L} (h : IsConservative (T ≫ K)) :
    IsConservative K := by
  obtain ⟨_, _, S, -, h₂⟩ := hT
  intro x y e he
  have h₄ := h (e.map S)
    ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent (h₂.comp_right K) e).2 he)
  exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent h₂ e).1 (h₄.map T)

variable {k : Type u} [CommRing k] {X X' Y : Prestack k} {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  {g : X' ⟶ Y} (h : ∀ (x : X'.points _⦋0⦌) Φ,
    IsKernelTransform f (pointSlice.toBase X' x ≫ g) Φ → InfinityCat.IsEquivalence Φ)

include hf h

/-- **Integral transforms are conservative** if they are equivalences over the points of the
target. -/
theorem isConservative_of_isKernelTransform {Φ} (hΦ : IsKernelTransform f g Φ) :
    IsConservative Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  have := quasicategory_nDelta_one.{u + 1}
  have hi := fun U : Prestack k => (hδ U).isCoCartesianFibration.1
  have : ∀ U : Prestack k,
      Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) := fun U =>
    quasicategory_fibre _ _
  have := quasicategory_of_innerFibration (associativeMonoidal (qcProj (fibreProduct f g)))
  let j := (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g)))).ι
  intro c d e he
  have key : InfinityCat.IsInvertibleEdge (e.map j) := by
    refine isInvertibleEdge_of_forall_qcMonoidalPullback
      (fun x => fibreProduct.mapRight f (pointSlice.toBase X' x) rfl)
      (exists_mapRight_pointSlice f g) _ ?_ fun x => ?_
    · exact (congrArg (fun φ : (deltaUnderlying 1 (associativeMonoidal
        (qcProj (fibreProduct f g))) : SSet.{u + 1}) ⟶ _ => φ.app _ e.edge)
          (fibre_ι_comp _ (NDelta.corolla 1))).trans (SSet.const_app_edge _ _)
    · obtain ⟨Φ', hΦ'⟩ := exists_isKernelTransform hf (pointSlice.toBase X' x ≫ g)
      obtain ⟨S, hS, hΨ⟩ :=
        exists_commutesWithPostcomposition hf (pointSlice.toBase X' x) rfl hΦ hΦ'
      exact ((h x Φ' hΦ').isInvertibleEdge_of_map _
        (isInvertibleEdge_of_commutesWithPostcomposition (hδ Y) (hδ _) (hδ _)
          (hm (pathReplacement.proj g)) (hm _)
          (by rw [← qcMonoidalPullback_comp, fibreProduct.mapRight_proj])
          (preservesSmallColimits_qcMonoidalPullback_of_commRing _) hS hΨ e he)).map
            (deltaUnderlying 1 (associativeMonoidal (qcProj _))).ι
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e (isCoCartesianEdge_of_isInvertibleEdge
    (hi (fibreProduct f g)) (e.map j) ((isInvertibleEdge_iff_edge _).1 key))
  exact isInvertibleEdge_of_invStruct I

variable {s : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X))}
  (hs : s ≫ toAlgebra _ _ = toAlgebra _ _ ≫ qcMonoidalPullback f) (hsa : s ≫ arrow _ _ = arrow _ _)

include hs hsa

/-- **Integral transforms are equivalences** if they are so over the points of the target and
functors linear over the base have universal arrows to restrictions of scalars, which pull back to
such arrows. -/
theorem isEquivalence_of_isUniversalArrow_pullback
    (hua : ∀ {T : Prestack k} (t : T ⟶ X)
      {J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f)},
      IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J →
      ∀ F : (linearQC f (t ≫ f) : SSet.{u + 1}) _⦋0⦌, ∃ (N : _) (θ : Edge F (J.app _ N)),
        IsUniversalArrow J θ ∧ ∀ {T' : Prestack k} {t' : T' ⟶ X} (h : T' ⟶ T), h ≫ t = t' →
          ∀ {J' : (linearQC (𝟙 X) t' : SSet.{u + 1}) ⟶ linearQC f (t' ≫ f)},
          IsRestrictedFamily s (qcRestriction t' f) (𝟙 _) J' →
          ∀ {S}, IsInducedModuleMap _ _ (qcMonoidalPullback (t ≫ f))
            (qcMonoidalPullback (t' ≫ f)) (qcMonoidalPullback h) S →
          ∃ (F' : _) (N' : _) (θ' : Edge F' (J'.app _ N')),
            IsUniversalArrow J' θ' ∧ θ'.edge.1 = ((ihom _).map S).app _ θ.edge.1)
    {Φ} (hΦ : IsKernelTransform f g Φ) : InfinityCat.IsEquivalence Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  have hi := fun U : Prestack k => (hδ U).isCoCartesianFibration.1
  have hsq : ∀ {U : Prestack k} (e : U ⟶ Y), qcMonoidalPullback (pathReplacement.proj e) ≫
      qcMonoidalPullback (fibreProduct.toPathReplacement f e) =
        qcMonoidalPullback (fibreProduct.fst f e ≫ f) := fun e => by
    rw [← qcMonoidalPullback_comp, fibreProduct.toPathReplacement_proj]
  let v := pointSlice.toBase X'
  have hv : ∀ x, qcMonoidalPullback (fibreProduct.toPathReplacement f g) ≫
      qcMonoidalPullback (fibreProduct.mapRight f (v x) rfl) =
        qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) (v x) rfl) ≫
          qcMonoidalPullback (fibreProduct.toPathReplacement f (v x ≫ g)) := fun x => by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_mapRight]
  obtain ⟨J, hJ⟩ := exists_scalarRestriction hsa hs (fibreProduct.fst f g)
  obtain ⟨φ, hφ, hM, hN, R, a, ha, hφc, hR, key⟩ := exists_transform_factorisation hsa hf g hJ
  obtain ⟨T, hT, hΦT⟩ := key Φ hΦ
  obtain ⟨_, hB, -⟩ := id hT
  have : Quasicategory (linearQC f (pathReplacement.proj g) : SSet.{u + 1}) :=
    have := ((hm (pathReplacement.proj g)).isLeftTensored_module (hδ _)
      (hδ _)).isIsofibration.2.2.1
    quasicategory_cocontinuousLinearFunctors
  have hJc : IsConservative (J ≫ cocontinuousPostcomposition.{u} ha.2.1 hR) :=
    isConservative_of_isEquivalence_comp (L := linearQC f (pathReplacement.proj g)) hT
      ((isConservative_of_isKernelTransform hf h hΦ).of_areNaturallyEquivalent hΦT)
  refine (hT.comp (isEquivalence_of_local_values (hδ Y) (hδ _) (hδ _)
    (hm (pathReplacement.proj g)) (hm _) (hsq g) hφ ha hφc hR
    ((hm f).isLeftTensored_module (hδ Y) (hδ X)).isCoCartesianFibration hJc
    (qC' := fun x => associativeMonoidal (qcProj (pathReplacement (v x ≫ g))))
    (qE' := fun x => associativeMonoidal (qcProj (fibreProduct f (v x ≫ g))))
    (h' := fun x => qcMonoidalPullback_proj _)
    (fun x => qcMonoidalPullback_proj _) (fun x => qcMonoidalPullback_proj _) hv
    (fun x {c e} => isRightAdjointValue_mapRight hq f hf (v x) rfl)
    (isInvertibleEdge_of_forall_qcMonoidalPullback _ (exists_mapRight_pointSlice (𝟙 Y) g))
    fun x => ?_)).of_areNaturallyEquivalent hΦT.symm
  obtain ⟨b, θ, hθ, hloc⟩ := hua (fibreProduct.fst f g) hJ
    ((cocontinuousPostcomposition.{u} ha.1 hφc).app _ x)
  refine ⟨b, θ, hθ, fun i m => ?_⟩
  obtain ⟨J', hJ'⟩ := exists_scalarRestriction hsa hs (fibreProduct.fst f (v i ≫ g))
  obtain ⟨φ', hφ', hM', hN', R', a', ha', hφc', hR', key'⟩ :=
    exists_transform_factorisation hsa hf (v i ≫ g) hJ'
  obtain ⟨Φ', hΦ'⟩ := exists_isKernelTransform hf (v i ≫ g)
  obtain ⟨T', hT', hΦT'⟩ := key' Φ' hΦ'
  obtain ⟨_, _, -⟩ := id hT'
  obtain ⟨S, hS, -⟩ := IsInducedModuleMap.exists_of_monoidalFunctor
    (hδ Y).isCoCartesianFibration (hδ _).isCoCartesianFibration (hδ _).isCoCartesianFibration
    (hm (fibreProduct.fst f g ≫ f)) (hm (fibreProduct.mapRight f (v i) rfl))
    (g' := qcMonoidalPullback (fibreProduct.fst f (v i ≫ g) ≫ f))
    (by rw [← qcMonoidalPullback_comp, ← Category.assoc, fibreProduct.mapRight_fst])
  obtain ⟨F', N', θ', hθ', he⟩ :=
    hloc (fibreProduct.mapRight f (v i) rfl) (fibreProduct.mapRight_fst _ _) hJ' hS
  exact isRightAdjointValue_of_restricted (hδ Y) (hδ _) (hδ _) (hδ _)
    (hm (pathReplacement.proj g)) (hm (fibreProduct.toPathReplacement f (v i ≫ g)))
    (hm (fibreProduct.mapRight (𝟙 Y) (v i) rfl))
    (by rw [← qcMonoidalPullback_comp, fibreProduct.mapRight_proj]) (hsq (v i ≫ g)) (hv i)
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _) ⟨ha.1.1, hφ⟩ hS hφ' ha' hφc' hR'
    (hT'.of_comp_left ((h i Φ' hΦ').of_areNaturallyEquivalent hΦT')) rfl hθ' he m

end FurtherTheorems.PerfectTransforms
