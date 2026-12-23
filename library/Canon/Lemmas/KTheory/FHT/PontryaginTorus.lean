/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.DegreeRestrict
import Canon.Lemmas.KTheory.FHT.PontryaginUnique
import Canon.Lemmas.KTheory.FHT.TorusPart

/-!
# Pontryagin products are unique when restriction to the maximal torus is injective

The torus of a compact frame is a compact connected commutative group, and restriction to the
torus is a map of twistings along its inclusion.  So two Pontryagin products of the same classes
are equal as soon as the suspended map of the restriction of sections is injective.

## Main definitions

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.InjectiveInDegree`: injectivity of the pull-back
  on the suspended groups of sections of one degree.

## Main results

* `KTheory.ConjugationTwisting.IsTubeProduct.eq_of_suspendedRestrict`: uniqueness along a
  map from a twisting of a compact connected commutative group.
* `LieStrata.IsCompactFrame.connectedSpace_torusGroup`: the torus is connected.
* `LieStrata.IsCompactFrame.eq_of_isTubeProduct`: the uniqueness.
-/

open scoped IsMulCommutative
open Topology KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

section Map

variable {G X K' X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace X'] [MulAction K' X']
  [ContinuousSMul K' X'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K' P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K' X' H P'} {ψ : K' →* G}
  {f : X' → X} {F : P' → P}

/-- The pull-back of sections along a map of twistings is injective on the suspended groups of
degree `-d`. -/
def CompactOperatorBundle.IsBundleMapAlong.InjectiveInDegree (hb : IsBundleMapAlong ψ τ' τ f F)
    (hψ : Continuous ψ) (hf : IsProperMap f) (d : ℕ) : Prop :=
  Function.Injective (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf)
    (hb.continuous_pullback hf) (EuclideanSpace ℝ (Fin d)))

end Map

end KTheory

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d}
  {T Y Q : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [ConnectedSpace T] [MulAction T (Conjugation G)] [ContinuousSMul T (Conjugation G)]
  [MulAction T P] [MulAction T (MatrixConj G)] [ContinuousSMul T (MatrixConj G)]
  [MulAction T (ThomSpace G d)] [ContinuousSMul T (ThomSpace G d)]
  [TopologicalSpace Y] [T2Space Y] [MulAction T Y] [ContinuousSMul T Y] [TopologicalSpace Q]
  [MulAction T Q] {τ' : CompactOperatorBundle T Y H Q} {ψ : T →* G} {f : Y → Conjugation G}
  {F : Q → P} {a c y y' : τ.TwistedKDegree d}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Pontryagin products are unique** when the suspended map of the pull-back of sections along a
map of twistings from one of a compact connected commutative group is injective. -/
theorem IsTubeProduct.eq_of_suspendedRestrict (hψ : Continuous ψ)
    (hX : ∀ (k : T) (x : Conjugation G), k • x = ψ k • x)
    (hP : ∀ (k : T) (p : P), k • p = ψ k • p)
    (hM : ∀ (k : T) (A : MatrixConj G), k • A = ψ k • A)
    (hW : ∀ (k : T) (v : ThomSpace G d), k • v = ψ k • v)
    (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hfg : ∀ (k : T) y, f (k • y) = ψ k • f y)
    (hinj : hb.InjectiveInDegree hψ hf d)
    (hy : IsTubeProduct τ μ S a c y) (hy' : IsTubeProduct τ μ S a c y') : y = y' := by
  let f' : EquivariantMap T (Suspended T Y d) (Conjugation G) :=
    ⟨⟨fun z => f z.1, hf.continuous.comp continuous_fst⟩,
      fun k z => (hfg k z.1).trans (hX k (f z.1)).symm⟩
  have hs : IsRestrictionAlong ψ (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) f'
      (suspendedBase T G f d) :=
    ⟨isProperMap_suspendedBase hf d, fun k z => Prod.ext (hfg k z.1) rfl, fun _ => rfl⟩
  exact hy.eq_of_injective hψ hX hP hM hW hs
    (injective_restrictK0_of_suspendedRestrict hb hf hfg hψ hX hP hs hinj) hy'

end KTheory.ConjugationTwisting

namespace LieStrata.IsCompactFrame

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **The torus is connected.** -/
theorem connectedSpace_torusGroup : ConnectedSpace hF.torusGroup :=
  Subtype.connectedSpace (isConnected_range hF.continuous_torusElement)

omit [DecidableEq ι] in
/-- The inclusion of the torus is proper. -/
theorem isProperMap_torusPart_val :
    IsProperMap (Subtype.val : hF.torusPart → Conjugation G) :=
  hF.isClosed_torusPart.isClosedEmbedding_subtypeVal.isProperMap

variable [CompactSpace G] {d : ℕ} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {μ : MultiplicationIso τ}
  {S : ConjugationTwisting.SpinOrientation G d}

-- the twisted groups over the product spaces agree by unfolding long instance paths, and the
-- search for the actions passes through the instances of matrices
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 80000 in
omit [DecidableEq ι] in
/-- **Pontryagin products are unique** when the suspended restriction of sections to the torus is
injective. -/
theorem eq_of_isTubeProduct
    (hp : IsProperMap (Subtype.val : hF.torusPart → Conjugation G))
    (hinj : (hF.isBundleMapAlong_torus τ).InjectiveInDegree (continuous_subgroupSubtype _) hp d)
    {u v w w' : τ.TwistedKDegree d}
    (hw : ConjugationTwisting.IsTubeProduct τ μ S u v w)
    (hw' : ConjugationTwisting.IsTubeProduct τ μ S u v w') : w = w' := by
  have : IsMulCommutative hF.torusGroup :=
    .of_comm fun s t => Subtype.ext (hF.commute_of_mem_torusGroup s.2 t.2)
  have : ConnectedSpace hF.torusGroup := hF.connectedSpace_torusGroup
  have hM : ∀ (k : hF.torusGroup) (A : MatrixConj G), k • A = hF.torusGroup.subtype k • A :=
    fun _ _ => rfl
  have hW : ∀ (k : hF.torusGroup) (v : ThomSpace G d), k • v = hF.torusGroup.subtype k • v :=
    fun _ _ => rfl
  exact hw.eq_of_suspendedRestrict (T := hF.torusGroup) (continuous_subgroupSubtype _)
    (subgroup_smul_eq _) (subgroup_smul_eq _) hM hW (hF.isBundleMapAlong_torus τ) hp
    (fun _ _ => rfl) hinj hw'

end LieStrata.IsCompactFrame

end
