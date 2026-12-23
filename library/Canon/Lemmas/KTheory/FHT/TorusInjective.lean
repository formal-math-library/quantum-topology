/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelTranslations
import Canon.Lemmas.KTheory.FHT.PontryaginTorus
import Canon.Lemmas.KTheory.FHT.ThetaRestrict
import Canon.Lemmas.KTheory.FHT.TorusAlcove

/-!
# Injectivity of restriction to the torus in one degree, read on the whole base

The pull-back of sections on suspended groups is the pull-back of the groups of the whole bases.
So restriction of twisted classes to the torus is injective in a degree when the restriction of
the classes of the whole group to the torus is.  This holds when the twisted group is the cokernel
of the complex of the alcove: a class then restricts to the antisymmetrisation of a coordinate,
which dies on the torus only if the coordinate is a relation of the complex.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_suspendedK0EquivRestrict`: the comparison.
* `LieStrata.IsCompactFrame.injectiveInDegree_of_restrictTop`: the criterion on the torus.
* `LieStrata.IsFactorFrame.injective_restrictClass`: the injectivity from the complex of the alcove.
* `LieStrata.IsFactorFrame.injectiveInDegree_of_restrictClass`: as needed for unique products.
-/

open Topology
open scoped ZeroAtInfty Matrix.Norms.L2Operator
open ZeroAtInftyContinuousMap (mapValues continuous_mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] [T2Space X] [T2Space X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {φ : K →* G}
  {f : X' → X} {F : P' → P} (hb : IsBundleMapAlong φ τ' τ f F)

/-- **The pull-back of sections on suspended groups** is the pull-back of the groups of parts that
are the whole bases. -/
theorem IsBundleMapAlong.pullK_suspendedK0EquivRestrict (hφ : Continuous φ) (hf : IsProperMap f)
    {S : SubMulAction G X} (hS : (S : Set X) = Set.univ) {S' : SubMulAction K X'}
    (hS' : (S' : Set X') = Set.univ) (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ)
    (z : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    hb.pullK hφ h hp j (τ.suspendedK0EquivRestrict hS _ z) =
      τ'.suspendedK0EquivRestrict hS' _
        (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hφ hf) (hb.continuous_pullback hf)
          (EuclideanSpace ℝ (Fin j)) z) :=
  AlgAction.k0Map_k0Restrict_k0Map hφ
    (i := mapValues _ ((τ.isBundleMap_restrict S).pullback
      ((Homeomorph.setCongr hS).trans (Homeomorph.Set.univ X)).isProperMap)
        ((τ.isBundleMap_restrict S).continuous_pullback _))
    ((τ.isBundleMap_restrict S).isEquivariant_pullback _ |>.mapValues _)
    (i' := mapValues _ ((τ'.isBundleMap_restrict S').pullback
      ((Homeomorph.setCongr hS').trans (Homeomorph.Set.univ X')).isProperMap)
        ((τ'.isBundleMap_restrict S').continuous_pullback _))
    ((τ'.isBundleMap_restrict S').isEquivariant_pullback _ |>.mapValues _)
    (((hb.restrictParts h).isEquivariant_pullback hφ hp).mapValues _)
    ((hb.isEquivariant_pullback hφ hf).mapValues _)
    (fun _ => ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun _ => rfl) z

/-- The pull-back of sections is injective in a degree when the pull-back of the groups of the
whole bases is. -/
theorem IsBundleMapAlong.injectiveInDegree_of_pullK (hφ : Continuous φ) (hf : IsProperMap f)
    {S : SubMulAction G X} (hS : (S : Set X) = Set.univ) {S' : SubMulAction K X'}
    (hS' : (S' : Set X') = Set.univ) (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) {d : ℕ} (hinj : Function.Injective (hb.pullK hφ h hp d)) :
    hb.InjectiveInDegree hφ hf d := fun z z' e =>
  (τ.suspendedK0EquivRestrict hS _).injective <| hinj <|
    (hb.pullK_suspendedK0EquivRestrict hφ hf hS hS' h hp d z).trans <|
      (congrArg _ e).trans (hb.pullK_suspendedK0EquivRestrict hφ hf hS hS' h hp d z').symm

end KTheory.CompactOperatorBundle

namespace LieStrata.IsCompactFrame

open KTheory KTheory.CompactOperatorBundle

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)

include hF

-- the parts of the group and of the torus are compared by unfolding
set_option maxHeartbeats 800000 in
omit [DecidableEq ι] in
/-- **Restriction to the torus is injective in a degree** when the restriction of the classes of
the whole group to the torus is. -/
theorem injectiveInDegree_of_restrictTop {d : ℕ}
    (hinj : Function.Injective (hF.restrictTop τ d)) :
    (hF.isBundleMapAlong_torus τ).InjectiveInDegree (continuous_subgroupSubtype _)
      hF.isProperMap_torusPart_val d :=
  IsBundleMapAlong.injectiveInDegree_of_pullK (hF.isBundleMapAlong_torus τ) _ _
    (S := (⊤ : SubMulAction G (Conjugation G))) rfl
    (S' := (⊤ : SubMulAction hF.torusGroup hF.torusPart)) rfl _ _ hinj

end LieStrata.IsCompactFrame

namespace LieStrata.IsFactorFrame

open Function Set LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  [CompactSpace G] [LocallyCompactSpace (Conjugation G)] {K P P' : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

include h

-- the linter of section variables does not terminate on the terms of these groups
omit [LocallyCompactSpace (Conjugation G)] in
set_option linter.unusedSectionVars false in
/-- **Restriction to the torus is injective in a degree** when that of twisted classes is. -/
theorem injectiveInDegree_of_restrictClass (hinj : Injective (h.restrictClass τ d)) :
    (h.toIsCompactFrame.isBundleMapAlong_torus τ).InjectiveInDegree (continuous_subgroupSubtype _)
      h.toIsCompactFrame.isProperMap_torusPart_val d :=
  h.toIsCompactFrame.injectiveInDegree_of_restrictTop τ
    ((Injective.of_comp_iff' _ ((τ.twistedKDegreeEquiv d).trans
      (τ.suspendedK0EquivRestrict (S := ⊤) rfl (EuclideanSpace ℝ (Fin d)))).bijective).1 hinj)

variable {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)
  {e : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.toIsCompactFrame.alcovePart (h.cellSet ∅)) d}

include hb

-- the parts of the group and of the torus are compared by unfolding, and the linter of section
-- variables does not terminate on the terms of these groups
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 800000 in
/-- **Restriction of twisted classes to the torus is injective**: the twisted group is the
cokernel of the complex of the alcove by an isomorphism tied to the open alcove, translations act
with the signs of the Weyl groups, and what dies on the torus are the translations of a shifted
level. -/
theorem injective_restrictClass {k : J → ℕ} (hC : ∀ j, (C j).IsSimple)
    {p : τ.PartK (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul)
      (∑ j, Fintype.card (I j))) d →+ ((∀ j, I j → ℤ) →₀ ℤ)}
    (hcoord : h.IsTopCoordinate hb e p)
    (Θ : (((∀ j, I j → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) ≃+
      τ.TwistedKDegree d)
    (hΘ : h.IsTopMap τ d p (Θ.toAddMonoidHom.comp
      (relations (invariants C (shiftedLevelInt C k))).mkQ.toAddMonoidHom))
    (hsign : h.ActsWithSigns τ ((h.alcoveClass hb d).comp e))
    {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
    (hsame : ∀ j i i', 2 * ((C j).d i' : ℤ) * ℓ ⟨j, i⟩ ⟨j, i'⟩ =
      shiftedLevelInt C k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot)
    (hother : ∀ j j' i i', j ≠ j' → ℓ ⟨j, i⟩ ⟨j', i'⟩ = 0)
    (hkill : ∀ g, (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (h.alcoveClass hb d (e g)) = 0 →
      g ∈ translationRelations (Set.range fun x j i => ℓ x ⟨j, i⟩)) :
    Injective (h.restrictClass τ d) := by
  refine fun u u' huu => sub_eq_zero.1 ?_
  refine Exists.elim (Θ.surjective (u - u')) fun q hq => ?_
  refine Exists.elim (Submodule.Quotient.mk_surjective _ q) fun f hf => ?_
  have hu : u - u' = (Θ.toAddMonoidHom.comp
      (relations (invariants C (shiftedLevelInt C k))).mkQ.toAddMonoidHom) f :=
    hq.symm.trans (congrArg Θ hf.symm)
  have hz : h.restrictClass τ d (u - u') = 0 := (map_sub _ u u').trans (sub_eq_zero.2 huu)
  have h₁ := hkill _ ((h.restrictClass_eq_antisymmetrization hb e hsign hcoord hΘ f).symm.trans
    ((congrArg _ hu.symm).trans hz))
  have h₂ : (antisymmetrization C f).mapDomain Sigma.uncurry ∈
      translationRelations (Set.range ℓ) := by
    have h₃ := mapDomain_mem_translationRelations
      (AddMonoidHom.mk' (Sigma.uncurry : (∀ j, I j → ℤ) → (Σ j, I j) → ℤ) fun _ _ => rfl) h₁
    rwa [← Set.range_comp] at h₃
  have h₄ : Submodule.Quotient.mk f =
      (0 : ((∀ j, I j → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) :=
    (Submodule.Quotient.mk_eq_zero _).2
      (mem_relations_of_antisymmetrization_mem_levelTranslations hC hsame hother h₂)
  exact hu.trans ((congrArg Θ h₄).trans (map_zero Θ))

end LieStrata.IsFactorFrame

end
