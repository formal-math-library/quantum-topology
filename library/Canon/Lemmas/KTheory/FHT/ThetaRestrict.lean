/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveComplex
import Canon.Lemmas.KTheory.FHT.ThetaClass
import Canon.Lemmas.KTheory.FHT.ThetaTorus

/-!
# The classes of the quotient on the torus

The isomorphism of the quotient of the functions on the weights with the twisted group of a
compact form takes a function to the extension by zero of a class of the open stratum with this
coordinate on the cell of the open alcove.  Read on the maximal torus this is the extension by
zero from the open alcove of the class of the antisymmetrisation of the function.

## Main definitions

* `LieStrata.IsFactorFrame.restrictClass`: restriction of the twisted group to the torus.
* `LieStrata.IsFactorFrame.IsTopMap`, `LieStrata.IsFactorFrame.IsTopCoordinate`: the two
  properties that tie the isomorphism with the quotient to the cell of the open alcove.

## Main results

* `LieStrata.IsFactorFrame.stratum_card_eq`: the top stratum is the open stratum.
* `LieStrata.IsFactorFrame.restrictClass_eq_antisymmetrization`: the classes of the quotient.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)

include h

/-- **The top stratum** of the skeleta of the group is the open stratum. -/
theorem stratum_card_eq :
    (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul) (∑ j, Fintype.card (I j)) :
      Set (Conjugation G)) = h.openStratum := by
  ext x
  show x ∈ stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul) _ ↔
    h.toIsCompactFrame.classPoint x ∈ h.cellSet ∅
  rw [h.mem_stratum_iff h.toIsCompactFrame.classPoint_smul]
  refine and_congr_right fun hx => ?_
  have := h.faceDim_add_card hx
  constructor
  · intro hdim
    exact Finset.card_eq_zero.1 (by omega)
  · intro hw
    rw [hw, Finset.card_empty] at this
    omega

/-- The skeleton of the rank is the whole group. -/
theorem skeleton_card_eq_univ :
    (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul (∑ j, Fintype.card (I j)) :
      Set (Conjugation G)) = univ :=
  Set.eq_univ_of_forall fun x => ⟨h.toIsCompactFrame.classPoint_mem x, by
    simpa [Fintype.card_sigma] using h.toIsCompactFrame.faceDim_le_card _⟩

variable [CompactSpace G] [LocallyCompactSpace (Conjugation G)] {K P P' : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']

section Classes

variable (τ : CompactOperatorBundle G (Conjugation G) K P) (d : ℕ)

/-- **The restriction of the twisted group in one degree to the torus.** -/
def restrictClass :
    τ.TwistedKDegree d →+ (h.toIsCompactFrame.torusTwisting τ).PartK ⊤ d :=
  (h.toIsCompactFrame.restrictTop τ d).comp
    ((τ.twistedKDegreeEquiv d).trans (τ.suspendedK0EquivRestrict (S := ⊤) rfl
      (EuclideanSpace ℝ (Fin d)))).toAddMonoidHom

/-- A homomorphism to the twisted group takes the coordinate `p` of a class of the top stratum to
the extension by zero of that class. -/
def IsTopMap
    (p : τ.PartK (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul)
      (∑ j, Fintype.card (I j))) d →+ ((∀ j, I j → ℤ) →₀ ℤ))
    (Θ : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ.TwistedKDegree d) : Prop :=
  ∀ y, τ.suspendedK0EquivRestrict h.skeleton_card_eq_univ (EuclideanSpace ℝ (Fin d))
      (τ.twistedKDegreeEquiv d (Θ (p y))) =
    (h.alcoveTower h.toIsCompactFrame.classPoint_smul τ
      h.toIsCompactFrame.continuous_classPoint).inclusion (∑ j, Fintype.card (I j)) d y

end Classes

variable {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)
  {d : ℕ} (e : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.toIsCompactFrame.alcovePart (h.cellSet ∅)) d)

/-- The coordinate `p` of the classes of the top stratum takes every value and is read by `e` on
the restriction to the cell of the open alcove. -/
def IsTopCoordinate
    (p : τ.PartK (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul)
      (∑ j, Fintype.card (I j))) d →+ ((∀ j, I j → ℤ) →₀ ℤ)) : Prop :=
  Surjective p ∧ ∀ y, e (p y) = τ'.cellProj
    (h.alcoveSkeleton (f := fun q : WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove => (q.out : (Σ j, I j) → ℝ))
      h.toIsCompactFrame.alcoveCoord_smul)
    (h.alcoveCell (f := fun q : WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove => (q.out : (Σ j, I j) → ℝ))
      h.toIsCompactFrame.alcoveCoord_smul)
    (∑ j, Fintype.card (I j)) d ∅
    (h.strataRestrict h.toIsCompactFrame.classPoint_smul τ hb (continuous_subgroupSubtype _)
      h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isProperMap
      (f' := fun q : WithTrivialAction h.toIsCompactFrame.torusGroup
        h.toIsCompactFrame.alcoveSystem.alcove => (q.out : (Σ j, I j) → ℝ))
      h.toIsCompactFrame.alcoveCoord_smul h.toIsCompactFrame.classPoint_alcoveSlice
      (∑ j, Fintype.card (I j)) d y)

variable (hsign : h.ActsWithSigns τ ((h.alcoveClass hb d).comp e))

include hsign

-- the parts of the group and of the alcove are compared by unfolding, and the linter of section
-- variables takes minutes on the proof
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 800000 in
/-- **The classes of the quotient on the torus**: the class of a function is the extension by zero
of the class of its antisymmetrisation. -/
theorem restrictClass_eq_antisymmetrization
    {p : τ.PartK (stratum (h.alcoveSkeleton h.toIsCompactFrame.classPoint_smul)
      (∑ j, Fintype.card (I j))) d →+ ((∀ j, I j → ℤ) →₀ ℤ)}
    (hcoord : h.IsTopCoordinate hb e p) {Θ : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ.TwistedKDegree d}
    (hΘ : h.IsTopMap τ d p Θ) (f : (∀ j, I j → ℤ) →₀ ℤ) :
    h.restrictClass τ d (Θ f) =
      (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (h.alcoveClass hb d (e (antisymmetrization C f))) := by
  refine (hcoord.1 f).elim fun y hyf => ?_
  have hinv := h.toIsCompactFrame.classPoint_smul
  have hinv' := h.toIsCompactFrame.alcoveCoord_smul
  have hf' := h.toIsCompactFrame.continuous_alcoveCoord
  have hS := h.stratum_card_eq
  have hST : (stratum (h.alcoveSkeleton hinv) (∑ j, Fintype.card (I j)) : Set (Conjugation G)) ⊆
      (⊤ : SubMulAction G (Conjugation G)) := fun _ _ => trivial
  have ho : IsOpenEmbedding (Set.inclusion hST) :=
    IsOpenEmbedding.inclusion hST (by
      rw [hS]
      exact h.isOpen_openStratum.preimage continuous_subtype_val)
  have hcard : (∅ : Finset (Σ j, Option (I j))).card + ∑ j, Fintype.card (I j) =
      ∑ j, Fintype.card (I j) := by simp
  have hsub := h.cell_subset_stratum (f := fun q : WithTrivialAction h.toIsCompactFrame.torusGroup
    h.toIsCompactFrame.alcoveSystem.alcove => (q.out : (Σ j, I j) → ℝ)) hinv' (c := ∅) hcard
  have hp₀ : IsProperMap (Set.inclusion hsub) :=
    isProperMap_cell (fun _ hc => h.cell_subset_stratum hinv' hc)
      (fun hc hc' => h.isOpen_cell_stratum hinv' hf' hc hc')
      (fun _ _ hx => h.exists_cell_mem hinv' hx) (fun _ _ _ hne => h.disjoint_cell hinv' hne)
      (isCell_iff.2 fun _ => ⟨none, Finset.notMem_empty _⟩) hcard
  have hpre := IsBundleMapAlong.stratum_preimage
    (h.alcoveSkeleton_eq_preimage hinv (f' := fun q : WithTrivialAction
      h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove =>
      (q.out : (Σ j, I j) → ℝ)) hinv' h.toIsCompactFrame.classPoint_alcoveSlice)
    (∑ j, Fintype.card (I j))
  have hm : MapsTo h.toIsCompactFrame.alcoveSlice (h.toIsCompactFrame.alcovePart (h.cellSet ∅))
      (stratum (h.alcoveSkeleton hinv) (∑ j, Fintype.card (I j)) : Set (Conjugation G)) :=
    fun q hq => (Set.ext_iff.1 hpre q).1 (hsub hq)
  have hp : IsProperMap (hm.restrict _ _ _) :=
    ((isProperMap_preimage h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isProperMap
      hpre).comp hp₀ :)
  rw [← hyf]
  show h.toIsCompactFrame.restrictTop τ d (τ.suspendedK0EquivRestrict (S := ⊤) rfl
    (EuclideanSpace ℝ (Fin d)) (τ.twistedKDegreeEquiv d (Θ (p y)))) = _
  refine (congrArg (h.toIsCompactFrame.restrictTop τ d)
    (τ.suspendedK0EquivRestrict_eq_pushK (h.isClosed_skeleton_part hinv
      h.toIsCompactFrame.continuous_classPoint) (h.skeleton_part_mono hinv)
      h.skeleton_card_eq_univ rfl hST
      ho _ y
      (hΘ y))).trans ?_
  refine h.restrictTop_pushK_eq_antisymmetrization hb e hsign hS hST ho hm hp y (p y) ?_
  exact (cellProj_preimagePullK (h.alcoveCell (f := fun q : WithTrivialAction
      h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove =>
      (q.out : (Σ j, I j) → ℝ)) hinv') hb (continuous_subgroupSubtype _)
    h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isProperMap hpre ∅ hsub hp₀ hm hp d
    y).symm.trans (hcoord.2 y).symm

end LieStrata.IsFactorFrame
